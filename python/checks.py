"""Finite assertions reconstructed from the manuscript's definitions.

Every loop has an explicit finite domain.  A returned record is evidence about
that domain, not a proof of an existence theorem or an infinite limiting step.
"""

from fractions import Fraction as F
from itertools import product

from exact import (Matrix, Radical, basis, block_diagonal, diagonal, eye,
                   from_columns, jordan, poly_eval, poly_mul, require,
                   weighted_power, zeros)


def record(name, cases, assertion, **details):
    return {"name": name, "status": "passed", "cases": cases,
            "assertion_tested": assertion, **details}


def endpoint_checks():
    """Exhaust all 2x2 matrices in {-1,0,1}, with stated weights/vectors."""
    weights_list = [(F(1), F(1)), (F(1, 3), F(5, 2)), (F(4), F(1, 7))]
    vectors = list(product(map(F, [-2, -1, 0, 1, 2]), repeat=2))
    exponents = [1, 2, 3, 4, 6]
    count = 0
    for entries in product([-1, 0, 1], repeat=4):
        matrix = Matrix.make([entries[:2], entries[2:]])
        row_bound = matrix.norm_inf()
        # Endpoint attainment independently checks the endpoint norm formulas.
        for row in matrix.rows:
            signs = tuple(F(1 if x >= 0 else -1) for x in row)
            require(max(map(abs, matrix.apply(signs))) <= row_bound,
                    "infinity endpoint witness exceeds the row bound")
        row = max(matrix.rows, key=lambda r: sum(map(abs, r)))
        signs = tuple(F(1 if x >= 0 else -1) for x in row)
        require(max(map(abs, matrix.apply(signs))) == row_bound,
                "infinity endpoint bound is not attained")
        for weights in weights_list:
            column_bound = matrix.norm_one(weights)
            attained = max(weighted_power(matrix.apply(basis(2, j)), weights, 1)
                           / weights[j] for j in range(2))
            require(attained == column_bound, "weighted l1 endpoint attainment")
            for vector in vectors:
                image = matrix.apply(vector)
                for p in exponents:
                    left = weighted_power(image, weights, p)
                    right = (row_bound ** (p - 1) * column_bound
                             * weighted_power(vector, weights, p))
                    require(left <= right, "weighted row-column inequality")
                    count += 1
    require(count == 81 * 3 * 25 * 5, "endpoint iterator coverage")
    return record("weighted_matrix_endpoints", count,
                  "sum w_i |(Ax)_i|^p <= R^(p-1) C sum w_i |x_i|^p",
                  matrices=81, weight_vectors=3, input_vectors=25,
                  integer_exponents=exponents,
                  population="exhaustive only in the finite Cartesian products listed",
                  sharp_endpoint_formulas_checked=True)


def cancellation_data(d, tau):
    """The manuscript's coefficient cancellation, truncated modulo z^d."""
    coefficients = ([F(1), F(0), F(-1)] + [F(0)] * d)[:d]
    steps = []
    for k in range(1, d):
        coefficient = coefficients[k]
        if not coefficient:
            continue
        ratio = abs(coefficient) / tau ** k
        multiplicity = max(1, -(-ratio.numerator // ratio.denominator))
        value = coefficient / multiplicity
        factor = [F(1)] + [F(0)] * (k - 1) + [-value]
        for _ in range(multiplicity):
            coefficients = poly_mul(coefficients, factor, truncate=d)
            coefficients += [F(0)] * (d - len(coefficients))
        require(abs(value) <= tau ** k, "small multiplier radius")
        steps.append((k, multiplicity, value))
    require(coefficients == [F(1)] + [F(0)] * (d - 1),
            "coefficient cancellation modulo z^d")
    return steps


def signed_grid(d, tau=F(1, 3)):
    """Real signed endpoint grid, with exact conjugate-pair blocks.

    The explicit finite domain d <= 4 means all new factors have degree two
    and negative cancellation coefficient.  Their squared imaginary parts
    are rational; no irrational root is rounded or silently discarded.
    """
    if d not in (1, 2, 3, 4):
        raise ValueError("This exact fixture is specified only for d=1,2,3,4")
    steps = cancellation_data(d, tau)
    pairs = []
    for k, multiplicity, value in steps:
        require(k == 2 and value < 0, "fixture requires imaginary degree-two roots")
        pairs.extend([-value] * multiplicity)
    slots = max(2 + 2 * len(pairs), 3 * d)
    a = jordan(d)
    x = block_diagonal([a] * slots)
    n = d * slots
    y_rows = [[F(0)] * n for _ in range(n)]

    def add_block(row_slot, column_slot, block):
        for i, row in enumerate(block.rows):
            for j, value in enumerate(row):
                y_rows[row_slot * d + i][column_slot * d + j] += value

    add_block(0, 0, a.scale(-1))
    add_block(slots - 1, slots - 1, a)
    for j in range(slots - 1):
        add_block(j + 1, j, eye(d).scale(tau))
    for index, imaginary_square in enumerate(pairs):
        first = 1 + 2 * index
        add_block(first, first + 1, a.power(2).scale(-imaginary_square / tau))
    y = Matrix.make(y_rows)
    # Reconstruct the determinant factors from the actual real blocks.
    polynomial = [F(1), F(0), F(-1)]
    for imaginary_square in pairs:
        polynomial = poly_mul(polynomial, [F(1), F(0), imaginary_square], truncate=d)
    polynomial = (polynomial + [F(0)] * d)[:d]
    require(polynomial == [F(1)] + [F(0)] * (d - 1),
            "real two-slot determinant factors cancel")
    return make_successor(a, x, y, slots, tau), len(pairs)


def make_successor(a, x, y, slots, tau):
    d, n = a.n, x.n
    columns = []
    yv = basis(n, 0)
    for j in range(slots):
        xv = yv
        for i in range(d):
            columns.append(xv)
            require(all(value == 0 for value in xv[(j + 1) * d:]),
                    "grid triangular support")
            expected = tuple(tau ** j * value
                             for value in a.power(i).apply(basis(d, 0)))
            require(xv[j * d:(j + 1) * d] == expected,
                    "grid diagonal block is tau^j A^i e")
            xv = x.apply(xv)
        yv = y.apply(yv)
    grid = from_columns(columns)
    inverse = grid.inverse()
    require(grid @ inverse == eye(n) and inverse @ grid == eye(n),
            "grid inverse, both multiplication orders")
    wrap_rows = [[F(0)] * n for _ in range(n)]
    for j in range(slots - 1):
        wrap_rows[d * (j + 1)][d * j + d - 1] = 1
    wrap = grid @ Matrix.make(wrap_rows) @ inverse
    # Small enough for contraction and the displayed zero-middle movement check.
    conjugation_cost = F(4) ** (d - 1)
    desired_move = min(tau / 2, F(1, 1000) / conjugation_cost)
    epsilon = desired_move / max(F(1), wrap.norm_star())
    successor = x + wrap.scale(epsilon)
    chain_rows = [[F(0)] * n for _ in range(n)]
    for i in range(n - 1):
        chain_rows[i + 1][i] = epsilon if i % d == d - 1 else F(1)
    chain = Matrix.make(chain_rows)
    require(successor @ grid == grid @ chain, "single weighted Jordan chain")
    return {"a": a, "x": x, "y": y, "s": successor, "grid": grid,
            "inverse": inverse, "epsilon": epsilon, "slots": slots,
            "tau": tau, "chain": chain}


def signed_successor_checks():
    details = []
    for d in (1, 2, 3, 4):
        grid, pairs = signed_grid(d)
        a, x, y, s = (grid[k] for k in ("a", "x", "y", "s"))
        slots, epsilon, tau = (grid[k] for k in ("slots", "epsilon", "tau"))
        n = d * slots
        require(x @ y == y @ x, "X and Y commute")
        require(y.power(slots).is_zero(), "Y^D = 0")
        require(s.power(d) == y.scale(epsilon), "S^d = epsilon Y")
        require(s.power(n).is_zero(), "S^(dD) = 0")
        require(not s.power(n - 1).is_zero(), "nilpotence order is exactly dD")
        require(s.norm_star() < 1, "successor is an endpoint contraction")
        power = s.power(d * d)
        require(all(not value for row in power.rows[:d] for value in row),
                "first slot vanishes on ran S^(d^2)")
        require(all(not value for row in power.rows for value in row[-d:]),
                "last slot lies in ker S^(d^2)")
        # In the verified weighted-chain coordinates, ran S^k is the span of
        # coordinates k,...,n-1.  Test each actual last-slot basis vector.
        for j in range(n - d, n):
            coordinates = grid["inverse"].apply(basis(n, j))
            require(not any(coordinates[:n - d * d]),
                    "last slot lies in ran S^(N-d^2)")
            require(not any(coordinates[:2 * d * d]),
                    "last slot lies in ran S^(2d^2)")
        target_minus = block_diagonal([a.power(2)] + [zeros(d)] * (slots - 1))
        target_plus = block_diagonal([zeros(d)] * (slots - 1) + [a.power(2)])
        z = block_diagonal([a.scale(-1)] + [zeros(d)] * (slots - 2) + [a])
        require((z.power(2) - x @ z).scale(F(1, 2)) == target_minus,
                "negative endpoint selector has the correct sign")
        require((z.power(2) + x @ z).scale(F(1, 2)) == target_plus,
                "positive endpoint selector has the correct sign")
        split_minus = (y.power(2) - s @ y).scale(F(1, 2))
        split_plus = (y.power(2) + s @ y).scale(F(1, 2))
        error_y = (y - z).norm_star()
        movement = (s - x).norm_star()
        require(error_y <= 3 * tau, "dimension-independent Y-Z endpoint bound")
        split_bound = ((y.norm_star() + z.norm_star() + x.norm_star()) * error_y
                       + movement * y.norm_star()) / 2
        require((split_minus - target_minus).norm_star() <= split_bound,
                "negative endpoint polynomial error budget")
        require((split_plus - target_plus).norm_star() <= split_bound,
                "positive endpoint polynomial error budget")
        # Two independent nonzero old ideal elements when the ideal exists.
        if d > 2:
            rm = [F(1), F(-1, 2)][:d - 2]
            rp = [F(-1, 3), F(2, 5)][:d - 2]
            lifted = poly_eval(s, rm) @ split_minus + poly_eval(s, rp) @ split_plus
            old_minus = a.power(2) @ poly_eval(a, rm)
            old_plus = a.power(2) @ poly_eval(a, rp)
            target = block_diagonal([old_minus] + [zeros(d)] * (slots - 2) + [old_plus])
            bound = sum(sum(map(abs, r), F(0)) * split_bound
                        + sum((j * abs(c) for j, c in enumerate(r)), F(0))
                        * movement * a.power(2).norm_star() for r in (rm, rp))
            require((lifted - target).norm_star() <= bound,
                    "linear two-endpoint lift error budget")
            # Check the polynomial representation directly, not just commutation.
            polynomials = []
            for sign, r in ((-1, rm), (1, rp)):
                selector = [F(0)] * (2 * d + 1)
                selector[2 * d] += F(1, 2) / epsilon ** 2
                selector[d + 1] += F(sign, 2) / epsilon
                polynomials.append(poly_mul(r, selector))
            length = max(map(len, polynomials))
            polynomial = [sum((p[j] if j < len(p) else F(0)
                               for p in polynomials), F(0)) for j in range(length)]
            require(polynomial[:2] == [0, 0], "lift has order at least two")
            require(poly_eval(s, polynomial) == lifted, "endpoint lift is a polynomial in S")
        else:
            require(a.power(2).is_zero(), "small-dimension old ideal is zero")
        # Zero-reference middle: a similarity acting only in the middle slots.
        scale = F(1, 4)
        local = diagonal([scale ** i for i in range(d)])
        require(local @ a @ local.inverse() == a.scale(scale), "Jordan rescaling")
        transform = block_diagonal([eye(d)] + [local] * (slots - 2) + [eye(d)])
        transform_inverse = transform.inverse()
        transported = transform @ s @ transform_inverse
        reference = block_diagonal([a] + [zeros(d)] * (slots - 2) + [a])
        cost = transform.norm_star() * transform_inverse.norm_star()
        require(cost == F(4) ** (d - 1), "condition number independent of slot count")
        require((transported - reference).norm_star() <= scale * a.norm_star() + cost * movement,
                "zero-middle movement bound")
        require(transform @ target_minus @ transform_inverse == target_minus,
                "rescaling preserves negative endpoint target")
        require(transform @ target_plus @ transform_inverse == target_plus,
                "rescaling preserves positive endpoint target")
        details.append({"old_dimension": d, "slots": slots, "dimension": n,
                        "conjugate_pairs": pairs, "tau": str(tau),
                        "epsilon": str(epsilon), "Y_minus_Z_norm_star": str(error_y),
                        "S_minus_X_norm_star": str(movement),
                        "endpoint_selector_error_bound": str(split_bound),
                        "similarity_condition_number": str(cost)})
    return record("signed_successor", 4,
                  "Real conjugate-pair grids satisfy the listed exact nilpotence, chain, endpoint, and range identities",
                  specimens=details,
                  limitation="Only d=1,2,3,4 at tau=1/3; no arbitrary-tolerance or arbitrary-dimension conclusion is computed")


def chart_checks():
    g = Matrix.make([[1, F(1, 3)], [0, 2]])
    b = Matrix.make([[F(1, 2), F(-1, 7)], [F(2, 5), 0]])
    alpha, omega = F(2, 7), F(3, 5)
    count = 0
    for middle in (1, 3, 7):
        d, n = 2, 4 + middle
        rows = [[F(0)] * n for _ in range(n)]
        # Slot order (u,c,v), actual order (v, omega G(u-v), c).
        for i in range(d):
            rows[i][d + middle + i] = 1
            for j in range(d):
                rows[d + i][j] = omega * g.rows[i][j]
                rows[d + i][d + middle + j] = -omega * g.rows[i][j]
        for i in range(middle):
            rows[2 * d + i][d + i] = 1
        chart = Matrix.make(rows)
        slot_action = block_diagonal([b, zeros(middle), b])
        actual_action = block_diagonal([b, g @ b @ g.inverse(), zeros(middle)])
        require(chart @ slot_action @ chart.inverse() == actual_action,
                "actual-coordinate reference blocks")
        for y in product(map(F, [-1, 0, 1]), repeat=d):
            embedded = tuple(y) + (F(0),) * middle + tuple(y)
            actual = chart.apply(embedded)
            require(actual == tuple(y) + (F(0),) * (d + middle),
                    "embedding adds zero actual coordinates")
            for p in (1, 2, 3, 4):
                ordinary = weighted_power(actual, [1] * n, p)
                require(ordinary == weighted_power(y, [1] * d, p), "ordinary embedding isometry")
                gy = g.apply(y)
                auxiliary = alpha * weighted_power(gy, [1] * d, p) + (1 - alpha) * weighted_power(gy, [1] * d, p)
                require(auxiliary == weighted_power(gy, [1] * d, p), "auxiliary embedding isometry")
                count += 1
        q = [F(0), F(2), F(-3, 5), F(1, 7)]
        require(poly_eval(slot_action, q) == block_diagonal([poly_eval(b, q), zeros(middle), poly_eval(b, q)]),
                "zero-constant polynomial reference identity")
        bad_q = [F(1)] + q[1:]
        require(poly_eval(slot_action, bad_q) != block_diagonal([poly_eval(b, bad_q), zeros(middle), poly_eval(b, bad_q)]),
                "nonzero constant regression must detect the middle identity")
    require(count == 3 * 9 * 4, "chart iterator coverage")
    return record("atomic_coordinate_charts", count,
                  "The actual chart, two embedding isometries, diagonal reference, and zero-constant polynomial identity hold",
                  old_dimension=2, middle_dimensions=[1, 3, 7], integer_exponents=[1, 2, 3, 4])


def weight_checks():
    rational_groups = 0
    for n in range(65):
        nu, lambdas = F(1), []
        for m in range(n, 2 * n + 1):
            require(nu == F(n + 1, m + 1), "rational product weight")
            alpha = F(1, m + 2)
            lambdas.append(2 * nu * alpha)
            nu *= 1 - alpha
        require(nu == F(1, 2), "group survival is exactly one half")
        require(sum(lambdas) == 1, "group weights sum to one")
        maximum = F(2, n + 2)
        require(max(lambdas) == maximum, "exact maximal group weight")
        for p in (1, 2, 3, 4, 6):
            require(sum(x ** p for x in lambdas) <= maximum ** (p - 1),
                    "lambda l^p power bound")
        rational_groups += 1
    radical_groups = 0
    one = Radical.rational(1)
    kappa = one - Radical.sqrt(F(1, 2))
    kappa_inverse = Radical.rational(2) + Radical.sqrt(2)
    require(kappa * kappa_inverse == one, "endpoint kappa inverse")
    for n in range(17):
        nu, sum_lambda, sum_weighted = one, Radical.rational(0), Radical.rational(0)
        for m in range(n, 2 * n + 1):
            alpha = one - Radical.sqrt(F(m + 1, m + 2))
            omega = Radical.sqrt(F(1, m + 2))
            lam = nu * alpha * kappa_inverse
            require(nu == Radical.sqrt(F(n + 1, m + 1)), "p=1 product weight")
            require(lam.nonnegative(), "p=1 group weight positivity")
            ratio = alpha * Radical.sqrt(m + 2)
            require(ratio * (Radical.sqrt(m + 2) + Radical.sqrt(m + 1)) == one,
                    "rationalized alpha/omega identity")
            require((Radical.sqrt(F(1, n + 1)) - ratio).nonnegative(),
                    "finite alpha/omega upper bound")
            sum_lambda += lam
            sum_weighted += omega * lam
            nu = nu * (one - alpha)
        require(nu == Radical.sqrt(F(1, 2)), "p=1 group survival")
        require(sum_lambda == one, "p=1 group weights sum exactly to one")
        require((Radical.sqrt(F(1, n + 2)) - sum_weighted).nonnegative(),
                "p=1 weighted group norm bound")
        radical_groups += 1
    return record("finite_group_weights", rational_groups + radical_groups,
                  "Finite products, normalizations, maximal weights and stated endpoint bounds hold",
                  rational_group_N=[0, 64], p1_group_N=[0, 16],
                  integer_exponents=[1, 2, 3, 4, 6],
                  p1_arithmetic="exact radical sums; inequalities certified by rational enclosing intervals from integer square roots")


def disjointness_checks():
    """Reconstruct readings on a finite binary tree, including middle mass."""
    count = 0

    def tree(depth, label, p):
        if depth == 0:
            scalar = F((label % 7) - 3, 3)
            power = abs(scalar) ** p
            return power, power, {}
        m = depth - 1
        alpha = F(1, m + 2)
        up, up_last, up_read = tree(m, 2 * label + 1, p)
        vp, vp_last, vp_read = tree(m, 2 * label + 2, p)
        middle = abs(F(label % 5 - 2, 4)) ** p
        norm_power = alpha * up + (1 - alpha) * vp + middle
        readings = {j: alpha * up_read[j] + (1 - alpha) * vp_read[j]
                    for j in range(m)}
        readings[m] = up_last
        return norm_power, vp_last, readings

    for depth in range(1, 7):
        for p in (1, 2, 3, 4):
            for label in range(5):
                norm_power, last_power, readings = tree(depth, label, p)
                nu = F(1)
                left = F(0)
                for j in range(depth):
                    alpha = F(1, j + 2)
                    left += nu * alpha * readings[j]
                    nu *= 1 - alpha
                left += nu * last_power
                require(left <= norm_power, "disjoint reading power estimate")
                count += 1
    require(count == 6 * 4 * 5, "disjointness iterator coverage")
    return record("finite_disjoint_readings", count,
                  "The recursively propagated readings satisfy the weighted disjointness inequality",
                  group_start_N=0, depths=[1, 6], integer_exponents=[1, 2, 3, 4],
                  leaf_patterns=5, middle_mass="nonzero deterministic values included")


def perturbation_checks():
    pairs = [
        (Matrix.make([[0, F(1, 2)], [0, 0]]), Matrix.make([[F(1, 5), 0], [F(1, 3), 0]])),
        (Matrix.make([[F(1, 4), F(-1, 3)], [F(1, 5), F(1, 7)]]),
         Matrix.make([[F(-1, 6), F(1, 4)], [F(1, 3), 0]])),
        (jordan(3), jordan(3) + eye(3).scale(F(1, 20))),
    ]
    require(any(a @ b != b @ a for a, b in pairs), "noncommuting perturbation fixture")
    count = 0
    for a, b in pairs:
        require(a.norm_star() <= 1 and b.norm_star() <= 1, "contraction hypotheses")
        movement = (a - b).norm_star()
        for k in range(13):
            difference = a.power(k) - b.power(k)
            telescoping = zeros(a.n)
            for i in range(k):
                telescoping += a.power(k - 1 - i) @ (a - b) @ b.power(i)
            require(difference == telescoping, "noncommutative power telescoping identity")
            require(difference.norm_star() <= k * movement, "power perturbation budget")
            count += 1
        for degree in range(9):
            q = [F((-1) ** j * (j + 1), j + 2) for j in range(degree + 1)]
            coefficient_budget = sum((j * abs(c) for j, c in enumerate(q)), F(0))
            error = (poly_eval(a, q) - poly_eval(b, q)).norm_star()
            require(error <= coefficient_budget * movement, "polynomial coefficient budget")
            count += 1
    nilpotent, perturbed = pairs[-1]
    require(nilpotent.power(3).is_zero(), "nilpotent reference benchmark")
    require(perturbed.power(3).norm_star() <= 3 * (nilpotent - perturbed).norm_star(),
            "nilpotence-order perturbation consequence")
    budgets, deltas = [], []
    for n in range(12):
        dimension, coefficient = n + 1, (n + 1) ** 2
        budget = min(F(1, 2 ** (n + 2) * coefficient),
                     F(1, 2 ** ((n + 1) * dimension) * dimension))
        budgets.append(budget)
        deltas.append(F(1, 2 ** (n + 2)) * min([F(1)] + budgets))
    for n, budget in enumerate(budgets):
        # Future min-budgets can only decrease.  Thus, without calculating any
        # later stage, this rational geometric envelope bounds the omitted tail.
        remainder_envelope = budget * F(1, 2 ** (len(deltas) + 1))
        require(sum(deltas[n:]) + remainder_envelope <= budget,
                "scheduled finite sum plus omitted geometric-tail envelope")
    return record("polynomial_perturbation_budgets", count + 12,
                  "Exact noncommutative telescoping and coefficient bounds hold; finite budgets admit the stated geometric envelope",
                  matrix_pairs=3, powers=[0, 12], polynomial_degrees=[0, 8],
                  schedule_stages=12,
                  schedule_dimensions="d_n=n+1 is a budget fixture, not a constructed atomic tower")


def obstruction_checks():
    # A smallest cone-reaching nilpotent.  Sx=(x0+x1)(1,-1)/2.
    s = Matrix.make([[F(1, 2), F(1, 2)], [F(-1, 2), F(-1, 2)]])
    require(s.power(2).is_zero() and not s.is_zero(), "2x2 obstruction nilpotent")
    target = diagonal([1, 0])
    cone_values = [F(j, 4) for j in range(-2, 3)]
    for tail, dual_tail in product(cone_values, repeat=2):
        image = s.apply((F(1), tail))
        require(image[0] + dual_tail * image[1] != 0, "finite cone pair separation")
    isolated_cases = 0
    for a, b in product([F(j, 4) for j in range(-8, 9)], repeat=2):
        commutant = eye(2).scale(a) + s.scale(b)
        require(commutant @ s == s @ commutant, "tested operators commute with S")
        entry_lower_bound = max(abs(value) for row in (commutant - target).rows for value in row)
        # Every matrix entry is bounded by the induced l3 norm, so this is a
        # valid lower bound without evaluating an irrational l3 operator norm.
        require(entry_lower_bound > F(1, 9), "isolated target cannot meet the cone threshold")
        isolated_cases += 1
    # Exactly three copies, d=3, k=2: demonstrate the next ideal obstruction.
    a, d, k, slots, tau = jordan(3), 3, 2, 3, F(1, 3)
    x = block_diagonal([a] * slots)
    y = block_diagonal([a.power(k), a.power(k).scale(-2), a.power(k)])
    rows = [list(row) for row in y.rows]
    for slot in range(2):
        for i in range(d):
            rows[(slot + 1) * d + i][slot * d + i] += tau
    y = Matrix.make(rows)
    grid = make_successor(a, x, y, slots, tau)
    s, n = grid["s"], d * slots
    require(s.power(d) == y.scale(grid["epsilon"]), "three-copy grid identity")
    require(y.power(3).is_zero() and s.power(n).is_zero(), "three-copy nilpotence")
    projection_power = s.power(2 * d - k)
    require(not any(value for row in projection_power.rows[:d] for value in row),
            "three-copy first-slot range flag")
    for j in range(n - d, n):
        require(not any(grid["inverse"].apply(basis(n, j))[:d + k]),
                "three-copy last slot lies in ran S^(d+k)")
    next_degree = (3 * d + 2) // 2
    for exponent in range(next_degree, n):
        power = s.power(exponent)
        require(not any(value for row in power.rows for value in row[-d:]),
                "next admissible ideal kills the last slot")
    paired = block_diagonal([a.power(k), zeros(d), a.power(k)])
    require(paired.apply(basis(n, n - d))[-1] == F(1, 4),
            "paired nonzero target survives on that last slot")
    # Finite mass representation of the tail-vs-margin obstruction.  The
    # p=3 and dual p=3/2 norms have powers equal to the same rational masses;
    # their norm product is exactly the tail mass, without cube-root rounding.
    horizon = 40
    margins = [F(1, j + 8) for j in range(horizon + 2)]
    masses = [4 * (margins[j] - margins[j + 1]) for j in range(horizon + 1)]
    masses.append(4 * margins[-1])
    origin_mass = 1 - sum(masses)
    require(origin_mass > 0 and all(w > 0 for w in masses), "unit-vector mass admissibility")
    require(origin_mass + sum(masses) == 1, "both represented vectors are unit vectors")
    for n in range(horizon + 1):
        require(sum(masses[n:]) == 4 * margins[n], "tail mass telescoping")
        require(sum(masses[n:]) > margins[n], "tail convergence gives no prescribed relative margin")
    return record("obstruction_regressions", 25 + isolated_cases + 1 + horizon + 1,
                  "Admissible finite cone, three-copy ideal, and tail-mass examples exhibit the stated obstructions",
                  cone_pairs=25, sampled_commutant_operators=isolated_cases,
                  three_copy={"d": 3, "k": 2, "next_degree": next_degree, "dimension": 9},
                  tail_stages=[0, horizon],
                  non_claim="No actual cancellation for all polynomials is asserted; the revised weighted recurrence is not refuted")


def positive_companion_checks():
    """Lemma step: the positive companion, in its actual interleaved order."""
    specimens = []
    for d in (1, 2, 3):
        m = max(2, d)
        n = d + 1 + m * d
        old_weights = [F(i + 2, 2) for i in range(d)]
        t = Matrix.make([[F(1, 8) if i == j + 1 else
                          F(1, 16) if i > j + 1 else F(0)
                          for j in range(d)] for i in range(d)])
        weights = [w / 2 for w in old_weights] + [F(7, 5)]
        weights += [old_weights[i] / 2 if copy == 0 else F((i + 2) * (copy + 1), 11)
                    for i in range(d) for copy in range(m)]
        minus = list(range(d))
        guard = d
        plus = [d + 1 + i * m for i in range(d)]
        require(guard not in minus + plus and min(plus) == max(minus) + 2,
                "one guard coordinate separates the marked copies")
        require(all(weights[minus[i]] == weights[plus[i]] == old_weights[i] / 2
                    for i in range(d)), "marked copies have exactly half old weights")

        def norm(matrix, w=weights):
            return max(matrix.norm_inf(), matrix.norm_one(w))

        def endpoint_pair(left, right):
            rows = [[F(0)] * n for _ in range(n)]
            for indices, block in ((minus, left), (plus, right)):
                for i in range(d):
                    for j in range(d):
                        rows[indices[i]][indices[j]] = block.rows[i][j]
            return Matrix.make(rows)

        def companion(eta):
            rows = [[F(0)] * (m * d) for _ in range(m * d)]
            z_rows = [[F(0)] * (m * d) for _ in range(m * d)]
            # Index i*m+c means old index i first, copy c second.
            for i in range(d):
                for j in range(d):
                    rows[i * m][j * m] += t.rows[i][j]
                    rows[i * m][j * m + m - 1] += eta * t.rows[i][j]
                    for copy in range(m):
                        z_rows[i * m + copy][j * m + copy] = t.rows[i][j]
                for copy in range(m - 1):
                    rows[i * m + copy + 1][i * m + copy] = eta
            return Matrix.make(rows), Matrix.make(z_rows)

        reference = endpoint_pair(t, t)
        shift = jordan(n, F(1))
        b_one, _ = companion(F(1))
        u_one = block_diagonal([t, zeros(1), b_one])
        constant = norm(u_one - reference) + norm(shift)
        eta = F(1, 10000) / max(F(1), constant)
        b, z = companion(eta)
        u = block_diagonal([t, zeros(1), b])
        y = block_diagonal([zeros(d), zeros(1), z])
        require(all(value == 0 for i, row in enumerate(u.rows)
                    for j, value in enumerate(row) if i <= j),
                "positive companion is strictly lower triangular in the specified order")
        require(all(value >= 0 for row in u.rows for value in row), "positive companion entries")
        require(b @ z == z @ b, "positive companion commutes with repeated old action")
        require(b.power(m) == z @ (b.power(m - 1) + eye(m * d).scale(eta ** m)),
                "B_eta^m = Z (B_eta^(m-1) + eta^m I)")
        require(b.power(m * d).is_zero(), "positive companion nilpotence")
        h = [F(0)] * (m + (m * d - 1) * (m - 1) + 1)
        for r in range(m * d):
            h[m + r * (m - 1)] += (-1) ** r * eta ** (-m * (r + 1))
        require(h[:2] == [0, 0], "positive selector polynomial begins at order two")
        require(poly_eval(b, h) == z, "h_eta(B_eta) = Z")
        require(poly_eval(t, h).is_zero(), "h_eta(t) = 0, including d=1")
        require(poly_eval(u, h) == y, "h_eta(U_eta) = Y")
        factor = b.power(m - 1) + eye(m * d).scale(eta ** m)
        inverse_sum = zeros(m * d)
        ratio = b.power(m - 1).scale(-eta ** (-m))
        term = eye(m * d)
        for _ in range(m * d):
            inverse_sum += term.scale(eta ** (-m))
            term = term @ ratio
        require(factor @ inverse_sum == eye(m * d), "finite geometric inverse")
        # All powers >= n vanish for both U and S.  This permits the sharper
        # finite coefficient budget below without changing h_eta(S).
        coefficient_budget = sum((j * abs(c) for j, c in enumerate(h[:n])), F(0))
        require(norm(u) < 1, "positive reference contraction before perturbation")
        kappa = min(eta, (1 - norm(u)) / (2 * norm(shift)),
                    eta / (2 * max(F(1), coefficient_budget) * norm(shift)))
        s = u + shift.scale(kappa)
        require(0 < kappa <= eta, "positive subdiagonal perturbation size")
        require(all(s.rows[i + 1][i] > 0 for i in range(n - 1)),
                "every first-subdiagonal entry is strictly positive")
        require(all(value >= 0 for row in s.rows for value in row), "successor positivity")
        require(all(value == 0 for i, row in enumerate(s.rows)
                    for j, value in enumerate(row) if i <= j), "successor strict triangularity")
        require(norm(s) < 1, "positive weighted endpoint contraction")
        require(s.power(n).is_zero(), "positive successor nilpotence")
        powers = [basis(n, 0)]
        for _ in range(n - 1):
            powers.append(s.apply(powers[-1]))
        require(from_columns(powers).rank() == n, "positive successor has a full cyclic chain")
        subdiagonal_product = F(1)
        for i in range(n - 1):
            subdiagonal_product *= s.rows[i + 1][i]
        require(powers[-1][-1] == subdiagonal_product > 0,
                "last cyclic-chain entry equals the positive subdiagonal product")
        require(norm(s - reference) <= constant * eta, "positive successor movement bound")
        h_s = poly_eval(s, h)
        require(norm(h_s - y) <= eta, "positive selector perturbation budget")
        w_plus = s @ h_s
        w_minus = s.power(2) - w_plus
        target_minus, target_plus = endpoint_pair(t.power(2), zeros(d)), endpoint_pair(zeros(d), t.power(2))
        require(reference @ y == target_plus and reference.power(2) - reference @ y == target_minus,
                "marked endpoint selector identities")
        bound_plus = (1 + constant * norm(y)) * eta
        bound_minus = (2 * constant + 1 + constant * norm(y)) * eta
        require(norm(w_plus - target_plus) <= bound_plus, "positive endpoint approximation")
        require(norm(w_minus - target_minus) <= bound_minus, "negative endpoint approximation")
        old_norm = max(t.norm_inf(), t.norm_one(old_weights))
        require(norm(reference) == old_norm, "half-weight repeated reference is isometric")
        # For each possible first nonzero position in the minus block, verify
        # the order-two powers span the entire later coordinate subspace.
        for first in minus:
            vector = basis(n, first)
            reach_columns = []
            for exponent in range(1, n - first):
                vector = s.apply(vector)
                require(next(i for i, value in enumerate(vector) if value) == first + exponent,
                        "first nonzero coordinate advances by one")
                if exponent >= 2:
                    reach_columns.append(vector)
            require(from_columns(reach_columns).rank() == n - first - 2,
                    "order-two reach spans the later coordinate subspace")
            require(min(plus) >= first + 2, "guard makes every plus coordinate reachable")
        split_examples = 0
        if d == 3:
            t2_norm = max(t.power(2).norm_inf(), t.power(2).norm_one(old_weights))
            for scalar in (F(1), 1 / t2_norm):
                left, right = t.power(2).scale(scalar), t.power(2).scale(-scalar)
                desired = endpoint_pair(left, right)
                raw = (w_minus - w_plus).scale(scalar)
                error_bound = scalar * (bound_minus + bound_plus)
                require(norm(raw - desired) <= error_bound, "independent signed actions from a positive successor")
                normalized = raw.scale(1 / max(F(1), norm(raw)))
                require(norm(normalized) <= 1, "normalized positive-step polynomial action")
                require(norm(normalized - desired) <= 2 * error_bound,
                        "normalization doubles at most the finite splitting error")
                split_examples += 1
        specimens.append({"old_dimension": d, "m": m, "dimension": n,
                          "minus_indices_zero_based": minus, "guard_index_zero_based": guard,
                          "plus_indices_zero_based": plus, "old_weights": list(map(str, old_weights)),
                          "new_weights": list(map(str, weights)), "eta": str(eta), "kappa": str(kappa),
                          "h_eta_degree": len(h) - 1, "selector_error_upper_bound": str(eta),
                          "independent_endpoint_examples": split_examples})
    return record("positive_companion", 3,
                  "The positive companion identities, weighted contraction, cyclicity, guard ordering, order-two reach and endpoint budgets hold",
                  specimens=specimens,
                  limitation="Three rational finite specimens only; this does not compute the compact minimum margin or prove an infinite tower")


CHECKS = [endpoint_checks, chart_checks, weight_checks, disjointness_checks,
          perturbation_checks, obstruction_checks, signed_successor_checks,
          positive_companion_checks]
