"""Expand integer square factors in the coordinate system of each block."""

import json
from itertools import combinations, permutations
from pathlib import Path
from encoding import bit


def decode(label, n):
    """Convert lexicographic pair order to the prefix order."""
    return sum(((label >> (2 * t)) & 3) << bit(i, j)
               for t, (i, j) in enumerate(combinations(range(n), 2)))


def coordinate(word, roots, size, order):
    """Order the free pairs so the last column occupies contiguous digits."""
    if size - roots == 1:
        pairs = [(i, roots) for i in range(roots)]
    elif size == 3:
        pairs = [(0, 2), (1, 2), (0, 1)]
    elif size == 4 and roots == 2:
        pairs = [(0, 3), (1, 3), (2, 3), (0, 2), (1, 2)]
    else:
        raise ValueError((roots, size))
    return sum(3**t * (((word >> bit(order[i], order[j])) & 1) +
                       2 * ((word >> bit(order[j], order[i])) & 1))
               for t, (i, j) in enumerate(pairs))


def expand(term):
    kind, roots, _, size, _, ids, rows = term
    n = 3**((size*(size-1) - roots*(roots-1))//2)
    sig = decode(ids[0], size) % (1 << (roots*(roots-1)))
    index = [0]*n
    for j, label in enumerate(ids):
        word = decode(label, size)
        if word % (1 << (roots*(roots-1))) != sig:
            raise ValueError("inconsistent roots")
        for tail in permutations(range(roots, size)):
            pos = coordinate(word, roots, size, tuple(range(roots))+tail)
            if index[pos] not in (0, j+1):
                raise ValueError("repeated coordinate")
            index[pos] = j+1
    for row in rows:
        if row[0] != 1 or any(abs(x) >= 2**48 for x in row):
            raise ValueError("factor out of range")
    return sig, n, [[row[k] if k else 0 for k in index] for row in rows]


def blocks(stage):
    for term in stage["terms"]:
        if term[0].isupper():
            yield term, *expand(term)


def emit(stage, prefix):
    yield "module"
    yield "public import DirectedTriangle.Proposal"
    yield ""
    yield "/-! # Proposed square factors in ternary coordinates -/"
    yield ""
    yield "@[expose] public section"
    yield f"namespace DirectedTriangle.{prefix}"
    yield "open scoped Gram"
    yield "set_option Elab.async false"
    yield "set_option maxHeartbeats 4000000"
    for j, (term, sig, n, rows) in enumerate(blocks(stage)):
        yield ""
        yield f"/-- {term[0]}, {term[1]} roots, root word {sig}. -/"
        yield f'def g{j} : Gram := gramData {n} "'
        for row in rows:
            raw = "".join(f"{x+2**48:013x}" for x in row)
            for start in range(0, len(raw), 91):
                yield raw[start:start+91]
        yield '"'
    yield ""
    yield f"end DirectedTriangle.{prefix}"


if __name__ == "__main__":
    import sys
    stages = json.loads(Path(sys.argv[1]).read_text())
    print("\n".join(emit(stages[int(sys.argv[2])], sys.argv[3])))
