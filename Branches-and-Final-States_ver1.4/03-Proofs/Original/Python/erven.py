"""Audit C. Erven et al., Nature Photonics 8 (2014), 292–296.

Publisher supplement p. 7, Table IV and Fig. S5, DOI 10.1038/nphoton.2014.50.
Preprint arXiv:1309.1379v1 p. 11, Table IV and Fig. 8.

No network access. With no arguments use the checked group totals (stdlib).
With PDF path arguments also extract all 64 labelled cells with PyMuPDF.
No source counts are 'fixed'. See the cited article and supplement.
"""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import sqrt
from pathlib import Path
import sys


# Settings 0=R/L, 1=D/A. R,D have sign +1; L,A have sign -1.
# Input order 000,001,...,111. Each pair is (# product +1, # product -1).
TOTALS = ((277, 51), (119, 196), (117, 202), (40, 236),
          (130, 191), (48, 292), (48, 240), (153, 132))
ROW110 = dict(DDR=8, DDL=56, DAR=69, DAL=18, ADR=34, ADL=8, AAR=14, AAL=81)
FIG_E = (6890, -2444, -2665, -7101, -1900, -7176, -6552, 737)  # units 1e-4
FIG_SE = (400, 546, 540, 424, 538, 378, 444, 591)            # units 1e-4
SOURCES = {
    "221087a2dc3bf9f92691f2a5764870236f297a466dd46e1e798555de92651cac": 7,
    "c44fe47046d3d599e0e9c86dc49fef924dbff7da20cc11eeeb63e8305826e76f": 11,
}


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def aggregate(cells):
    # Derive both settings and signs using the labels, independently of column order.
    grouped = defaultdict(lambda: [0, 0])
    for label, count in cells.items():
        setting = int("".join("1" if c in "DA" else "0" for c in label), 2)
        minus = sum(c in "LA" for c in label) % 2
        grouped[setting][minus] += count
    return {k: tuple(v) for k, v in grouped.items()}


def extract(path):
    try:
        import pymupdf
    except ModuleNotFoundError:
        raise SystemExit("Optional PDF check requires PyMuPDF.") from None
    digest = sha256(path.read_bytes()).hexdigest()
    require(digest in SOURCES, f"Unrecognized PDF version (SHA-256 {digest}); check manually.")
    page_no = SOURCES[digest]
    with pymupdf.open(path) as doc:
        words = doc[page_no-1].get_text("words")
    labels = {"".join(t) for t in product("RLDA", repeat=3)}
    cells = {}
    for x, y, xmax, _, text, *_ in words:
        if text not in labels:
            continue
        # The count is directly below each three-letter label in both source PDFs.
        values = [int(s) for a, b, c, _, s, *_ in words
                  if s.isdigit() and 11 < b-y < 16 and abs(a+c-x-xmax) < 4]
        require(text not in cells and len(values) == 1, (text, values))
        cells[text] = values[0]
    require(set(cells) == labels, "incomplete count table")
    require(aggregate(cells) == dict(enumerate(TOTALS)), "different group totals")
    require(all(cells[k] == v for k, v in ROW110.items()), "different 110 row")
    tokens = {w[4].replace("−", "-") for w in words}
    require({"-0.6552", "2.7720", "0.7746"} <= tokens, "check caption and footer")
    print(f"{path.name}, p. {page_no}: SHA-256 checked, 64 labelled cells read")
    return cells


def main(paths):
    if len(paths) > 1:
        require(len(paths) == 2 and {sha256(Path(p).read_bytes()).hexdigest() for p in paths} == set(SOURCES),
                "Supply both distinct, recognized editions (supplement and preprint)")
    tables = [extract(Path(path)) for path in paths]
    if len(tables) >= 2:
        require(all(t == tables[0] for t in tables[1:]), "cell values differ across PDFs")
        print("All supplied PDFs agree on every labelled cell")
    require(aggregate(ROW110) == {6: TOTALS[6]}, "110 aggregation")
    sample = sum(sum(pair) for pair in TOTALS)
    used = sum(sum(TOTALS[x]) for x in (0, 3, 5, 6))
    require((sample, used) == (2472, 1232), "reported sample sizes")
    print(f"Total coincidences {sample}, even settings {used}")
    e = [F(p-n, p+n) for p, n in TOTALS]
    # First-order propagation of independent Poisson counting errors.
    var = [(1-t*t)/sum(pair) for pair, t in zip(TOTALS, e)]
    print("set   N+  N-   E(table) E(figure) SE(model) SE(figure)")
    for x, (p, n) in enumerate(TOTALS):
        print(f"{x:03b} {p:4} {n:3}  {float(e[x]): .6f}   {FIG_E[x]/10000: .4f}"
              f"  {sqrt(var[x]):.6f}     {FIG_SE[x]/10000:.4f}")
    require([i for i in range(8) if round(e[i]*10000) != FIG_E[i]] == [6],
            "central values should differ only for 110")
    require([i for i in range(8) if round(sqrt(var[i])*10000) != FIG_SE[i]] == [4, 6],
            "Poisson SE cross-check")
    for label, group, reported in (("M", (0, 3, 5, 6), 27720),
                                   ("M-prime", (7, 1, 2, 4), 7746)):
        i, *rest = group
        val = abs(e[i]-sum(e[j] for j in rest))
        fig = abs(FIG_E[i]-sum(FIG_E[j] for j in rest))
        # Sum of four printed correlations can differ from the footer by rounding.
        require(abs(fig-reported) <= 2, "caption sum vs. footer")
        require((round(val*10000) == reported) == (label == "M-prime"), label)
        print(f"{label}: table {float(val):.8f}, model SE {sqrt(sum(var[j] for j in group)):.6f},"
              f" rounded figure sum {fig/10000:.4f}, reported {reported/10000:.4f}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--pylib", type=Path, help="Optional local PyMuPDF library directory")
    parser.add_argument("pdf", nargs="*", type=Path, help="Publisher supplement or arXiv PDF")
    options = parser.parse_args()
    if options.pylib is not None:
        sys.path.insert(0, str(options.pylib.resolve(strict=True)))
    main(options.pdf)
