"""Hardest box counts in PlaceIt, in exact rational arithmetic.

Usage:  python hardest_boxes.py [N]      (default N = 100, about half a minute)

Evaluates the recursion of docs/problem.md,

    b * V(n, b) = sum over a + d = n - 1 of  max_j V(a, j) * V(d, b - 1 - j),

with V(n, 0) = 1, and P(n, b) = V(n, b) / C(n, b).  For every n <= N it prints
the box counts b that minimise P(n, b), the minimum and the ratio b / n.
Only the Python standard library is used.
"""
import sys
from fractions import Fraction
from math import comb


def table(N):
    """V[n][b] for 0 <= b <= n <= N, as exact fractions."""
    V = [[Fraction(0)] * (N + 1) for _ in range(N + 1)]
    for n in range(N + 1):
        V[n][0] = Fraction(1)
    for n in range(1, N + 1):
        for b in range(1, n + 1):
            total = Fraction(0)
            for a in range(n):
                d = n - 1 - a
                best = Fraction(0)
                # j boxes to the left of the first number, b - 1 - j to the right
                for j in range(max(0, b - 1 - d), min(a, b - 1) + 1):
                    v = V[a][j] * V[d][b - 1 - j]
                    if v > best:
                        best = v
                total += best
            V[n][b] = total / b
    return V


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 100
    V = table(N)
    print("  n  hardest b   b/n      min P")
    for n in range(1, N + 1):
        row = [V[n][b] / comb(n, b) for b in range(1, n + 1)]
        low = min(row)
        hardest = [b for b in range(1, n + 1) if row[b - 1] == low]
        ratio = hardest[0] / n
        print(f"{n:3d}  {str(hardest):10s} {ratio:.4f}   {float(low):.6g}")


if __name__ == "__main__":
    main()
