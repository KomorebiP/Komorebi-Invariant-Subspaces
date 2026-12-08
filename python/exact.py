"""Small exact-arithmetic kernel for the finite companion.

Matrices act on column vectors; all matrix entries are fractions.  No numerical
rank threshold, floating-point norm, external algebra package, or random input
is used.  Radical is used only for the square-root weights at the p=1 endpoint.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt


def require(condition: bool, message: str) -> None:
    """A check that remains active under python -O."""
    if not condition:
        raise AssertionError(message)


@dataclass(frozen=True)
class Matrix:
    rows: tuple[tuple[F, ...], ...]

    @classmethod
    def make(cls, rows):
        rows = tuple(tuple(F(x) for x in row) for row in rows)
        if not rows or not rows[0] or any(len(r) != len(rows[0]) for r in rows):
            raise ValueError("A nonempty rectangular matrix is required")
        return cls(rows)

    @property
    def n(self):
        return len(self.rows)

    @property
    def m(self):
        return len(self.rows[0])

    def __add__(self, other):
        require((self.n, self.m) == (other.n, other.m), "matrix addition shape")
        return Matrix.make([[a + b for a, b in zip(x, y)]
                            for x, y in zip(self.rows, other.rows)])

    def __sub__(self, other):
        return self + other.scale(-1)

    def scale(self, scalar):
        scalar = F(scalar)
        return Matrix.make([[scalar * x for x in row] for row in self.rows])

    def __matmul__(self, other):
        require(self.m == other.n, "matrix multiplication shape")
        # Zero-skipping multiplication is exact, and is important for the grids.
        b_rows = [[(j, x) for j, x in enumerate(row) if x] for row in other.rows]
        result = [[F(0) for _ in range(other.m)] for _ in range(self.n)]
        for i, row in enumerate(self.rows):
            out = result[i]
            for k, a in enumerate(row):
                if a:
                    for j, b in b_rows[k]:
                        out[j] += a * b
        return Matrix.make(result)

    def apply(self, vector):
        require(len(vector) == self.m, "matrix-vector shape")
        return tuple(sum((a * b for a, b in zip(row, vector)), F(0))
                     for row in self.rows)

    def power(self, exponent):
        if self.n != self.m or exponent < 0:
            raise ValueError("Nonnegative powers of square matrices only")
        result, base = eye(self.n), self
        while exponent:
            if exponent & 1:
                result = result @ base
            exponent //= 2
            if exponent:
                base = base @ base
        return result

    def inverse(self):
        if self.n != self.m:
            raise ValueError("Square matrix required")
        n = self.n
        a = [list(row) + list(eye(n).rows[i]) for i, row in enumerate(self.rows)]
        for col in range(n):
            pivot = next((r for r in range(col, n) if a[r][col]), None)
            if pivot is None:
                raise ValueError("Singular matrix")
            a[col], a[pivot] = a[pivot], a[col]
            divisor = a[col][col]
            a[col] = [v / divisor for v in a[col]]
            active = [(j, v) for j, v in enumerate(a[col]) if v]
            for r in range(n):
                factor = a[r][col]
                if r != col and factor:
                    for j, value in active:
                        a[r][j] -= factor * value
        return Matrix.make([row[n:] for row in a])

    def rank(self):
        a = [list(row) for row in self.rows]
        row = 0
        for col in range(self.m):
            pivot = next((r for r in range(row, self.n) if a[r][col]), None)
            if pivot is None:
                continue
            a[row], a[pivot] = a[pivot], a[row]
            value = a[row][col]
            a[row] = [x / value for x in a[row]]
            for r in range(row + 1, self.n):
                factor = a[r][col]
                if factor:
                    a[r] = [x - factor * y for x, y in zip(a[r], a[row])]
            row += 1
            if row == self.n:
                break
        return row

    def norm_one(self, weights=None):
        """Induced l^1(w) norm: max_j sum_i w_i |a_ij| / w_j."""
        if weights is None:
            weights = [F(1)] * self.n
        require(self.n == self.m == len(weights), "weighted norm shape")
        require(all(w > 0 for w in weights), "positive weights required")
        return max(sum((weights[i] * abs(self.rows[i][j])
                        for i in range(self.n)), F(0)) / weights[j]
                   for j in range(self.m))

    def norm_inf(self):
        return max(sum(map(abs, row), F(0)) for row in self.rows)

    def norm_star(self):
        return max(self.norm_one(), self.norm_inf())

    def is_zero(self):
        return not any(x for row in self.rows for x in row)


def zeros(n, m=None):
    return Matrix.make([[0] * (n if m is None else m) for _ in range(n)])


def eye(n):
    return Matrix.make([[int(i == j) for j in range(n)] for i in range(n)])


def from_columns(columns):
    return Matrix.make(zip(*columns))


def basis(n, j):
    return tuple(F(i == j) for i in range(n))


def diagonal(entries):
    return Matrix.make([[v if i == j else 0 for j in range(len(entries))]
                        for i, v in enumerate(entries)])


def block_diagonal(blocks):
    total = sum(b.n for b in blocks)
    require(all(b.n == b.m for b in blocks), "square diagonal blocks")
    out = [[F(0)] * total for _ in range(total)]
    offset = 0
    for block in blocks:
        for i, row in enumerate(block.rows):
            out[offset + i][offset:offset + block.m] = row
        offset += block.n
    return Matrix.make(out)


def jordan(n, weight=F(1, 2)):
    return Matrix.make([[weight if i == j + 1 else 0 for j in range(n)]
                        for i in range(n)])


def poly_eval(matrix, coefficients):
    result = zeros(matrix.n)
    identity = eye(matrix.n)
    for coefficient in reversed(coefficients):
        result = result @ matrix + identity.scale(coefficient)
    return result


def poly_mul(a, b, truncate=None):
    size = len(a) + len(b) - 1
    if truncate is not None:
        size = min(size, truncate)
    result = [F(0)] * size
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            if i + j < size:
                result[i + j] += x * y
    return result


def weighted_power(vector, weights, p):
    return sum((F(w) * abs(x) ** p for x, w in zip(vector, weights)), F(0))


@lru_cache(maxsize=None)
def square_free(n):
    """Return a,b with sqrt(n) = a sqrt(b), b square-free."""
    if n < 0:
        raise ValueError("Real nonnegative radicands only")
    if n == 0:
        return 0, 1
    a, b, divisor = 1, 1, 2
    while divisor * divisor <= n:
        count = 0
        while n % divisor == 0:
            n //= divisor
            count += 1
        a *= divisor ** (count // 2)
        if count % 2:
            b *= divisor
        divisor += 1
    return a, b * n


@dataclass(frozen=True)
class Radical:
    """Exact finite rational linear combinations of square roots of integers."""
    terms: tuple[tuple[int, F], ...]

    @classmethod
    def make(cls, terms):
        result = {}
        for radicand, coefficient in terms:
            a, b = square_free(radicand)
            result[b] = result.get(b, F(0)) + F(coefficient) * a
        return cls(tuple(sorted((b, c) for b, c in result.items() if c)))

    @classmethod
    def rational(cls, value):
        return cls.make([(1, F(value))])

    @classmethod
    def sqrt(cls, value):
        value = F(value)
        return cls.make([(value.numerator * value.denominator,
                          F(1, value.denominator))])

    def __add__(self, other):
        if not isinstance(other, Radical):
            other = Radical.rational(other)
        return Radical.make(self.terms + other.terms)

    __radd__ = __add__

    def scale(self, scalar):
        return Radical.make([(b, c * scalar) for b, c in self.terms])

    def __sub__(self, other):
        if not isinstance(other, Radical):
            other = Radical.rational(other)
        return self + other.scale(-1)

    def __mul__(self, other):
        if not isinstance(other, Radical):
            return self.scale(F(other))
        return Radical.make([(b * d, c * e)
                             for b, c in self.terms for d, e in other.terms])

    __rmul__ = __mul__

    def bounds(self, bits=96):
        """Certified rational enclosing interval, using only integer isqrt."""
        denominator = 1 << bits
        lo = hi = F(0)
        for b, coefficient in self.terms:
            scaled = b * denominator * denominator
            root = isqrt(scaled)
            low = F(root, denominator)
            high = low if root * root == scaled else F(root + 1, denominator)
            if coefficient >= 0:
                lo += coefficient * low
                hi += coefficient * high
            else:
                lo += coefficient * high
                hi += coefficient * low
        return lo, hi

    def nonnegative(self):
        return not self.terms or self.bounds()[0] >= 0
