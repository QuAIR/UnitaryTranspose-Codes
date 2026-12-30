"""Check every finite reset construction in the figure, using only integers.

Run with Python 3. The optional --csv flag prints the figure's two columns.
The construction is specified by the neighbouring file chains.csv.
"""
import csv
import sys
from collections import defaultdict
from pathlib import Path


def require(ok, details):
    if not ok:
        raise ValueError(details)


def read_chains(path):
    data = defaultdict(dict)
    with path.open(encoding="ascii", newline="") as f:
        rows = csv.reader(f)
        require(next(rows) == "d,joins,row,knot,coefficient".split(","), "header")
        for line in rows:
            d, joins, j, i, value = map(int, line)
            require(1 <= j <= joins//2 and 1 <= i <= d and value > 0, line)
            row = data[d, joins].setdefault(j, {})
            require(i not in row, ("repeated knot", line))
            row[i] = value
    for (d, joins), half in sorted(data.items()):
        def reflect(row):
            return {d+1-i: value for i, value in row.items()}
        chain = [{1: 1}] + [half[j] for j in range(1, joins//2+1)]
        if joins % 2 == 0:
            require(chain[-1] == reflect(chain[-1]), ("middle row", d))
        chain.extend([reflect(row) for row in chain[(joins-1)//2::-1]])
        require(len(chain) == joins+1 and chain[-1] == {d: 1}, ("endpoints", d))
        yield d, chain


def cuts(d, row):
    """Return (exit prefix, entrance prefix) pairs at all cuts z.

    These are the mass below z on the two edges of the SAME array.
    The squared norm Z and prefix moments L use integer arithmetic.
    """
    D = d+1
    s = sum((D-i)*v for i, v in row.items())
    L = Z = 0
    prefix = []
    for z in range(1, D):
        # Before updating, s is the height from knots i >= z.
        # Integral up to t_(z-1): Z + 2 L s + s^2 t_(z-1).
        b = D-z+1
        m = (Z+2*L*s)*b + s*s*(z-1)
        c = z*Z - (D-z)*L*L
        prefix.append((c, z, m, b))
        n = row.get(z, 0)
        Z += (D-z)*n*(2*L+z*n)
        L += z*n
        s -= (D-z)*n
    require(Z > 0 and s == 0, "normalization")
    for c, z, m, b in prefix:
        require(0 <= c <= z*Z and 0 <= m <= b*Z, ("mass", d, z))
        yield (c, z*Z), (m, b*Z)


def verify(d, chain):
    pairs = [list(cuts(d, row)) for row in chain]
    for j, (prev, nxt) in enumerate(zip(pairs, pairs[1:])):
        for z, ((left, _), (_, right)) in enumerate(zip(prev, nxt), 1):
            a, b = left
            c, e = right
            require(a*e <= b*c, ("join", d, j, z))
            # Independently compare the reflected exit to the direct integral.
            g, h = (1, 1) if z == 1 else pairs[-2-j][d+1-z][0]
            require(c*h + g*e == e*h, ("reflection", d, j, z))
    return d*(len(chain)-1)+1


def main():
    chains = list(read_chains(Path(__file__).with_name("chains.csv")))
    require([d for d, _ in chains] == [2**k for k in range(1, 14)], "dimensions")
    budgets = [(d, verify(d, chain)) for d, chain in chains]
    if sys.argv[1:] == ["--csv"]:
        print("d,q")
        for d, q in budgets:
            print(f"{d},{q}")
    else:
        print(f"{len(chains)} chains verified, {sum(q-1 for d,q in budgets)} cuts.")
        for d, q in budgets:
            print(f"d = {d:4}, queries = {q:5}, joins = {(q-1)//d}")


if __name__ == "__main__":
    main()
