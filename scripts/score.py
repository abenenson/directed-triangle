"""Propose stage inputs from integer records. All generated data is untrusted."""

from collections import defaultdict
from fractions import Fraction
from itertools import permutations
import json
from pathlib import Path
import sys

from factors import decode
from encoding import bit, edges


def local_words(term):
    _, k, _, size, _, ids, rows = term
    for label, value in zip(ids, rows[0]):
        if not value:
            continue
        arcs = edges(size, decode(label, size))
        words = set()
        for p in permutations(range(k, size)):
            order = tuple(range(k)) + p
            words.add(sum(1 << bit(order[i], order[j]) for i, j in arcs))
        for w in sorted(words):
            yield w, value


def witness(w, family, n):
    for j in range(n):
        mask = sum(1 << i for i in range(n) if i == j or w >> bit(i, j) & 1)
        if any(g & mask == g for g in family):
            return j
    raise ValueError("no witness")


def roots(g, n):
    return "[" + ", ".join(str(i) for i in range(n) if g >> i & 1) + "]"


def generators(family, n):
    return "[" + ", ".join(roots(g, n) for g in family) + "]"


def hex_page(entries, digits):
    raw = "".join(f"{value:0{digits}x}" for value in reversed(entries))
    return 'hexPage "\n' + "\n".join(raw[i:i+96] for i in range(0, len(raw), 96)) + '\n"'


def search(entries, fallback, pad=2):
    indent = " "*pad
    n = len(entries)
    if n == 1:
        key, value = entries[0]
        return f"{indent}if i = {key} then\n{indent}  {value}\n{indent}else {fallback}"
    mid = n//2
    lower = search(entries[:mid], fallback, pad+2)
    upper = search(entries[mid:], fallback, pad+2)
    return f"{indent}if i < {entries[mid][0]} then\n{lower}\n{indent}else\n{upper}"


def directory(name, ty, entries, fallback, chunk=40):
    entries = sorted(entries.items())
    parts = []
    for i in range(0, len(entries), chunk):
        tag = f"{name}Page{i//chunk}"
        data = entries[i:i+chunk]
        parts.append((data[0][0], tag))
        print(f"def {tag} (i : ℕ) : {ty} :=")
        print(search(data, fallback))
        print()

    def select(parts, pad):
        indent = " "*pad
        if len(parts) == 1:
            return indent + parts[0][1] + " i"
        m = len(parts)//2
        lower = select(parts[:m], pad+2)
        upper = select(parts[m:], pad+2)
        return f"{indent}if i < {parts[m][0]} then\n{lower}\n{indent}else\n{upper}"

    print(f"def {name} (i : ℕ) : {ty} :=")
    print(select(parts, 2))
    print()


def left4(w):
    return sum(((w >> (12+2*i)) & 3)*3**i for i in range(4))


def singles(stage):
    bias = 2**100
    degree = defaultdict(lambda: [bias]*81)
    cuts = defaultdict(list)
    for term in stage["terms"]:
        if term[0] == "d":
            for w, value in local_words(term):
                degree[w % 4096][left4(w)] += value
        elif term[0] == "i":
            for w, value in local_words(term):
                cuts[w].append((value, [(1 << term[2])-1]))
    for weight, w, family, p in stage["extra"]:
        if p is None:
            cuts[w].append((weight, family))
    pages = {w: hex_page(v, 26) for w, v in degree.items()}
    fallback = "Singles.bias * Lanes.ones 104 81"
    directory("degreeRow", "ℕ", pages, fallback)

    entries = {}
    for w, data in cuts.items():
        terms = [f"⟨{v}, {generators(f,5)}, {witness(w,f,5)}⟩" for v,f in data]
        entries[w] = "[\n    " + ",\n    ".join(terms) + "]"
    directory("localCuts", "List Cut", entries, "[]")
    print("""def degreeWeight (w : ℕ) :=
  (degreeRow (Census.root4 w) >>> (104 * Census.left4 w)) % 2^104

def singles : Singles := ⟨degreeWeight, localCuts⟩""")


def tangent(sig, n, o, r):
    family = [(1 << o)-1]
    q = Fraction(*r)*21000000
    if q.denominator != 1:
        raise ValueError("unscaled tangent")
    return f"⟨{generators(family,n)}, {witness(sig,family,n)}, 0, {int(q)}⟩"


def conditioned(stage):
    from factors import blocks
    one = []
    three, two, four = (defaultdict(list) for _ in range(3))
    for j,(term,sig,_,_) in enumerate(blocks(stage)):
        kind, k, o, _, r = term[:5]
        mat = f"⟨g{j}, g{j}_ok, rfl⟩"
        if kind == "C":
            two[sig].append(f"⟨{mat}, {tangent(sig,k,o,r)}⟩")
        elif kind in ("D","I"):
            if kind == "D":
                op = f".degree {o-1}"
            else:
                f = o if isinstance(o,list) else [(1 << o)-1]
                op = f".localRule {generators(f,k)} {witness(sig,f,k)}"
            (one if k == 1 else three[sig]).append(f"⟨{mat}, {op}⟩")
    for term in stage["terms"]:
        if term[0] == "c":
            for w,value in local_words(term):
                four[w].append(f"⟨{value}, {tangent(w,4,term[2],term[4])}⟩")
    for i,item in enumerate(one):
        print(f"def one{i} : ProductTest 1 := {item}")
    print()
    for name,ty,q in [("three","ProductTest 3",three),("two","SquareTangent",two),
                      ("four","Fixed",four)]:
        entries = {w:"[\n    " + ",\n    ".join(v)+"]" for w,v in q.items()}
        directory(name, "List ("+ty+")", entries, "[]")


def predictors(stage):
    inner = {}
    records = defaultdict(list)
    for weight, sig, outer, p in stage["extra"]:
        if p is None:
            continue
        if isinstance(p, list):
            gate = ".mean"
            terms = [(col, outer, r) for col, r in p]
        else:
            flag = p["flag"]
            gate = ".mean" if p.get("mean") else ".plain"
            if flag:
                gate = (".positive " if flag > 0 else ".negative ") + str(abs(flag)-1)
            terms = p["terms"]
        coeff = [0]*81
        indices = [0]*81
        for col, f, r in terms:
            if not r:
                continue
            w = sig + (col << 12)
            ix = left4(w)
            j = witness(w, f, 5)
            common = next((i for i in range(5) if all(m >> i & 1 for m in f)), None)
            if common is None:
                if "ratio" not in stage:
                    raise ValueError("regular inner test without a common root")
                # The density rule verifies bounds on every set. Its test
                # ignores this index, unlike the regular proof.
                common = 0
            desc = f"⟨{generators(f,5)}, {j}, {common}⟩"
            indices[ix] = inner.setdefault(desc,len(inner))
            coeff[ix] = 21*r
        desc = (f"⟨{weight}, {generators(outer,4)}, {gate},\n    " + hex_page(coeff,48) +
                ",\n    innerChoice (" + hex_page(indices,4) + ")⟩")
        records[sig].append(desc)
    assert len(inner) < 65536
    directory("innerSet", "Inner", {j:d for d,j in inner.items()}, "⟨[], 0, 0⟩")
    print("def innerChoice (page i : ℕ) := innerSet ((page >>> (16*i)) % 65536)\n")
    entries = {}
    for w, data in sorted(records.items()):
        names = []
        for j in range(0,len(data),10):
            name = f"row{w}group{j//10}"
            names.append(name)
            print(f"def {name} : List Predictor := [")
            print("    " + ",\n    ".join(data[j:j+10]) + "]\n")
        entries[w] = " ++\n    ".join(names)
    directory("predictors", "List Predictor", entries, "[]")


def emit(stage, name, section):
    module, writer = {"singles": ("Singles", singles),
                      "conditioned": ("SquareTangent", conditioned),
                      "predictors": ("PredictorMean", predictors)}[section]
    extra = f"public import DirectedTriangle.{name}Grams\n" if section == "conditioned" else ""
    scope = "" if section == "conditioned" else "open scoped Census\n"
    print(f"""module
public import DirectedTriangle.{module}
{extra}
/-! # Proposed {section} terms in the labelled coordinates -/

@[expose] public section
namespace DirectedTriangle.{name}
{scope}set_option Elab.async false
set_option maxHeartbeats 2000000
""")
    writer(stage)
    print(f"\nend DirectedTriangle.{name}")


if __name__ == "__main__":
    emit(json.loads(Path(sys.argv[1]).read_text())[int(sys.argv[2])], *sys.argv[3:])
