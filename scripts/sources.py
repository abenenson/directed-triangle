"""Read-only consistency check for the untrusted proposal files.

Lean checks coverage, deletion maps and upper inequalities directly.
This script checks the JSON score expansions and reports record counts.
"""

import contextlib
import io
import json
from pathlib import Path

import factors
import score


ROOT = Path(__file__).resolve().parents[1]


def compare(name, generated):
    path = ROOT / "DirectedTriangle" / (name + ".lean")
    if path.read_bytes() != generated.encode():
        raise ValueError(f"input mismatch in {path.name}")


def check(stage, name):
    compare(name + "Factors", "\n".join(factors.emit(stage, name)) + "\n")
    for tag, suffix in [("conditioned", "Local"), ("singles", "Singles"),
                        ("predictors", "Predictors")]:
        text = io.StringIO()
        with contextlib.redirect_stdout(text):
            score.emit(stage, name, tag)
        compare(name + suffix, text.getvalue())
    squares = sum(len(t[-1]) for t in stage["terms"] if t[0].isupper())
    linear = sum(sum(map(bool, t[-1][0])) for t in stage["terms"] if t[0].islower())
    extra = sum(bool(row[0]) for row in stage["extra"])
    count = squares + linear + extra + bool(stage.get("weight"))
    print(f"{name} has {count} records including {squares} square rows")
    return count


def witness(stage):
    """Link the example's compact record number to its checked list position."""
    records = stage["extra"]
    positions = [j for j, (_, word, _, payload) in enumerate(records)
                 if word == 265 and payload is not None]
    if positions[61] != 796:
        raise ValueError("unexpected record order at word 265")
    weight, _, outer, payload = records[796]
    if (weight, outer, payload["mean"], payload["flag"]) != (
            1116824869735869710336, [3], 1, 0):
        raise ValueError("unexpected mean predictor")
    if [t for t in payload["terms"] if t[0] in (8, 10)] != [
            [8, [19], 123557], [10, [3], 81179]]:
        raise ValueError("unexpected sample predictions")
    print("Extra record 796 matches predictor 61 at word 265")
    positions = [j for j, (_, word, _, payload) in enumerate(records)
                 if word == 1344 and payload is not None]
    if positions[140] != 1101:
        raise ValueError("unexpected record order at word 1344")
    weight, _, outer, payload = records[1101]
    if (weight, outer, payload["mean"], payload["flag"]) != (
            465231223033889163975852032, [15], 1, 0):
        raise ValueError("unexpected gate or weight at record 1101")
    if [t for t in payload["terms"] if t[0] in (128, 85, 149)] != [[85, [15], 90215]]:
        raise ValueError("unexpected predictions on representative 6533")
    print("Extra record 1101 matches predictor 140 at word 1344")


def main():
    for key, names, expected in [("first", ["First"], 5224),
                                 ("second", ["Density", "Second"], 11038)]:
        stages = json.loads((ROOT / "data" / (key + ".json")).read_bytes())
        if len(stages) != len(names):
            raise ValueError("stage count")
        total = sum(check(s, name) for s, name in zip(stages, names))
        if total != expected:
            raise ValueError(f"record count {total} differs from {expected}")
        if key == "second":
            witness(stages[1])


if __name__ == "__main__":
    main()
