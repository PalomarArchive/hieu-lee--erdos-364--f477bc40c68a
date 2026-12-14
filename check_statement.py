"""Compare the two public predicates and spacing statement to the pinned source."""

from pathlib import Path
from urllib.request import urlopen

REVISION = "7b465cb0ddde5a4b2c23aad4f2c545ce8600ae14"
ROOT = Path(__file__).resolve().parent


def upstream(path):
    url = f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{REVISION}/{path}"
    with urlopen(url, timeout=30) as response:
        return response.read().decode()


def declaration(text, start, end):
    if text.count(start) != 1:
        raise ValueError(f"Expected one occurrence of {start!r}")
    body, found, _ = text.split(start)[1].partition(end)
    if not found:
        raise ValueError(f"Missing delimiter {end!r} after {start!r}")
    return body


def check():
    predicates = upstream("FormalConjecturesForMathlib/Data/Nat/Full.lean")
    problem = upstream("FormalConjectures/ErdosProblems/364.lean")
    for name in ["Challenge.lean", "Solution.lean"]:
        source = (ROOT / name).read_text()
        for origin, start, end in [
            (predicates, "def Full (", "\n"),
            (predicates, "abbrev Powerful :", "\n"),
            (problem, "theorem erdos_364.variants.strong :", " := by"),
        ]:
            actual = declaration(source, start, end).replace("(_h : c > 0)", "(h : c > 0)")
            if actual != declaration(origin, start, end):
                raise ValueError(f"{name} differs from {REVISION} at {start!r}")
        print(f"{name} matches the pinned predicates and spacing statement.")


if __name__ == "__main__":
    check()
