"""Small, hand-computable checks of the arithmetic used by the companion."""

import unittest
from fractions import Fraction as F

from exact import (Matrix, Radical, eye, from_columns, jordan, poly_eval,
                   poly_mul, require, square_free, zeros)
from checks import cancellation_data


class ExactArithmeticTests(unittest.TestCase):
    def test_known_inverse_requires_pivot_swap(self):
        matrix = Matrix.make([[0, 2], [3, 4]])
        expected = Matrix.make([[F(-2, 3), F(1, 3)], [F(1, 2), 0]])
        self.assertEqual(matrix.inverse(), expected)
        self.assertEqual(matrix @ expected, eye(2))

    def test_singular_inverse_and_exact_rank(self):
        matrix = Matrix.make([[1, 2, 3], [2, 4, 6], [0, 1, 1]])
        self.assertEqual(matrix.rank(), 2)
        with self.assertRaises(ValueError):
            matrix.inverse()

    def test_noncommuting_multiplication(self):
        a = Matrix.make([[0, 1], [0, 0]])
        b = Matrix.make([[0, 0], [1, 0]])
        self.assertEqual(a @ b, Matrix.make([[1, 0], [0, 0]]))
        self.assertEqual(b @ a, Matrix.make([[0, 0], [0, 1]]))

    def test_power_and_polynomial_hand_case(self):
        a = jordan(3)
        self.assertEqual(a.power(2), Matrix.make([[0, 0, 0], [0, 0, 0], [F(1, 4), 0, 0]]))
        self.assertEqual(a.power(3), zeros(3))
        self.assertEqual(poly_eval(a, [1, -2, 3]),
                         Matrix.make([[1, 0, 0], [-1, 1, 0], [F(3, 4), -1, 1]]))

    def test_weighted_endpoint_orientation(self):
        a = Matrix.make([[1, -2], [3, 0]])
        self.assertEqual(a.norm_inf(), 3)
        self.assertEqual(a.norm_one([F(1), F(2)]), 7)
        self.assertEqual(from_columns([(1, 3), (-2, 0)]), a)

    def test_truncated_cancellation(self):
        self.assertEqual(poly_mul([1, 0, -1], [1, 0, 1], truncate=4), [1, 0, 0, 0])
        self.assertEqual(cancellation_data(4, F(1, 3)), [(2, 9, F(-1, 9))])

    def test_exact_radicals_and_certified_enclosures(self):
        self.assertEqual(square_free(72), (6, 2))
        root_two = Radical.sqrt(2)
        self.assertEqual(root_two * root_two, Radical.rational(2))
        self.assertEqual(Radical.sqrt(F(2, 3)) * Radical.sqrt(F(3, 2)), Radical.rational(1))
        lo, hi = root_two.bounds(bits=20)
        self.assertLessEqual(lo * lo, 2)
        self.assertGreaterEqual(hi * hi, 2)
        self.assertLessEqual(hi - lo, F(1, 2 ** 20))
        self.assertTrue((Radical.rational(F(3, 2)) - root_two).nonnegative())

    def test_checks_are_not_python_assert_statements(self):
        with self.assertRaisesRegex(AssertionError, "negative benchmark"):
            require(False, "negative benchmark")


if __name__ == "__main__":
    unittest.main(verbosity=2)
