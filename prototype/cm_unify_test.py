#!/usr/bin/env python3
"""
Unified CM 2D Single-Sum Collapse Verification:
  Part A: Unified algebraic verification over QuadOrder(t, n) (w^2 - t*w + n = 0)
          for ALL 9 Heegner discriminants D in {-3,-4,-7,-8,-11,-19,-43,-67,-163}
          AND small class-number h(D) in {2, 3} discriminants D in {-15,-20,-23,-24}.
  Part B: Projective CRT + rational reconstruction (zero 2^k sign ambiguity!).
  Part C: Real finite-field elliptic curve E/F_p 1D single-sum elliptic net
          verification for D = -3, -4, -7, -8, -11, -19 (h=1) AND
          D = -15, -20 (h=2, NON-PRINCIPAL prime order l!).
"""
import math
import sys

sys.path.insert(0, "/Users/jacobsussman/misc/checkcryptotroll/ec-dlog-lhalf2-lean/prototype")
from ec_net_fp import EC, EllipticNet, bezout_recover


# =============================================================================
# 1. Unified Imaginary Quadratic Order O_{t,n} = Z[w] / (w^2 - t*w + n)
# =============================================================================
class QuadOrder:
    """Unified ring O_{t,n} = Z[w] with w^2 - t*w + n = 0, disc D = t^2 - 4n < 0."""

    def __init__(self, t: int, n: int):
        self.t = t
        self.n = n
        self.D = t * t - 4 * n
        assert self.D < 0, f"Must be imaginary quadratic: D={self.D}"

    def add(self, z, w):
        return (z[0] + w[0], z[1] + w[1])

    def neg(self, z):
        return (-z[0], -z[1])

    def mul(self, z, w):
        a1, b1 = z
        a2, b2 = w
        return (a1 * a2 - self.n * b1 * b2, a1 * b2 + b1 * a2 + self.t * b1 * b2)

    def conj(self, z):
        return (z[0] + self.t * z[1], -z[1])

    def norm(self, z):
        a, b = z
        return a * a + self.t * a * b + self.n * b * b

    def eval_mod(self, z, lam, mod):
        return (z[0] + z[1] * lam) % mod

    def units(self):
        D_abs = -self.D
        res = []
        b_max = math.isqrt(4 // D_abs) + 1
        for b in range(-b_max, b_max + 1):
            rem = 4 - D_abs * b * b
            if rem < 0:
                continue
            s = math.isqrt(rem)
            if s * s != rem:
                continue
            for sv in ({s, -s}):
                if (sv - self.t * b) % 2 == 0:
                    a = (sv - self.t * b) // 2
                    if self.norm((a, b)) == 1:
                        res.append((a, b))
        return sorted(set(res))

    def inv_pair(self, u, v):
        return (self.norm(u) - self.norm(v), self.mul(u, self.conj(v)))

    def herm_mul_check(self, u, v, L):
        """Verify M(u,v)^dagger * M(u,v) = M(u,v) * M(u,v)^dagger = L * I_2."""
        ub, vb = self.conj(u), self.conj(v)
        M = [[u, v], [self.neg(vb), ub]]
        Md = [[ub, self.neg(v)], [vb, u]]
        for A, B in ((Md, M), (M, Md)):
            for i in range(2):
                for j in range(2):
                    s = self.add(self.mul(A[i][0], B[0][j]), self.mul(A[i][1], B[1][j]))
                    expected = (L, 0) if i == j else (0, 0)
                    assert s == expected, f"Hermitian check failed: {s} != {expected}"


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    return all(n % d != 0 for d in range(2, math.isqrt(n) + 1))


def find_split_prime(O: QuadOrder, start: int = 100):
    for l in range(start, 10000):
        if not is_prime(l) or O.D % l == 0:
            continue
        for lam in range(l):
            if (lam * lam - O.t * lam + O.n) % l == 0:
                return l, lam
    raise RuntimeError("No split prime found")


def enumerate_by_norm(O: QuadOrder, max_N: int):
    D_abs = -O.D
    by_norm = {}
    b_max = math.isqrt(4 * max_N // D_abs) + 1
    for b in range(-b_max, b_max + 1):
        rem = 4 * max_N - D_abs * b * b
        if rem < 0:
            continue
        s_max = math.isqrt(rem)
        for s in range(-s_max, s_max + 1):
            if (s - O.t * b) % 2 != 0:
                continue
            a = (s - O.t * b) // 2
            N = O.norm((a, b))
            if 0 < N < max_N:
                by_norm.setdefault(N, []).append((a, b))
    return by_norm


# =============================================================================
# 2. Part A: Algebraic Verification Across ALL 9 Heegner + h(D)=2,3 Orders
# =============================================================================
def run_part_a():
    print("=" * 78)
    print("PART A: UNIFIED ALGEBRAIC VERIFICATION OVER QuadOrder(t, n)")
    print("=" * 78)
    heegner = [
        (-3, 1, 1, 6), (-4, 0, 1, 4), (-7, 1, 2, 2), (-8, 0, 2, 2),
        (-11, 1, 3, 2), (-19, 1, 5, 2), (-43, 1, 11, 2), (-67, 1, 17, 2),
        (-163, 1, 41, 2),
    ]
    print("\n--- All 9 Heegner Class-Number-1 Discriminants ---")
    for D, t, n, expected_w in heegner:
        O = QuadOrder(t, n)
        assert O.D == D
        units = O.units()
        assert len(units) == expected_w, f"Expected {expected_w} units for D={D}, got {len(units)}"
        l, lam = find_split_prime(O, start=250)
        lam_b = (t - lam) % l
        by_norm = enumerate_by_norm(O, l)
        verified_xs = set()
        checked_sample = False
        for nu, us in by_norm.items():
            nv = l - nu
            if nv not in by_norm:
                continue
            for u in us:
                u1 = O.eval_mod(u, lam, l)
                u2 = O.eval_mod(u, lam_b, l)
                for v in by_norm[nv]:
                    v1 = O.eval_mod(v, lam, l)
                    v2 = O.eval_mod(v, lam_b, l)
                    if v1 != 0 and u2 != 0:
                        x1 = (-u1 * pow(v1, -1, l)) % l
                        x2 = (v2 * pow(u2, -1, l)) % l
                        if x1 == x2 and x1 != 0:
                            verified_xs.add(x1)
                            if not checked_sample:
                                # Full algebraic identity check:
                                O.herm_mul_check(u, v, l)
                                A, B = O.inv_pair(u, v)
                                assert A * A + 4 * O.norm(B) == l * l
                                # Unit invariance for ALL units in O_D^*
                                for z in units:
                                    assert O.inv_pair(O.mul(z, u), O.mul(z, v)) == (A, B)
                                # Row swap joint negation
                                A2, B2 = O.inv_pair(O.neg(O.conj(v)), O.conj(u))
                                assert A2 == -A and B2 == O.neg(B)
                                # Exact recovery
                                Bbar_lam = O.eval_mod(O.conj(B), lam, l)
                                assert Bbar_lam != 0
                                x_rec = (-A * pow(2 * Bbar_lam, -1, l)) % l
                                assert x_rec == x1
                                checked_sample = True
        assert checked_sample
        ratio = len(verified_xs) / (l - 1)
        print(
            f"  D={D:4d} (t={t}, n={n:2d}) |O^*|={len(units)} | l={l:3d}, lam={lam:3d} "
            f"| split E x E: {len(verified_xs):3d}/{l-1:3d} ({100*ratio:6.2f}%, 1/p={1/ratio:5.2f}) | OK"
        )

    print("\n--- Small Class-Number h(D) in {2, 3} Discriminants (Normalized (A/c, B/c)!) ---")
    higher_h = [
        (-15, 1, 4, 2, [("prin", 1, 0), ("(2,w)", 2, 0)]),
        (-20, 0, 5, 2, [("prin", 1, 0), ("(2,w-1)", 2, 1)]),
        (-24, 0, 6, 2, [("prin", 1, 0), ("(2,w)", 2, 0)]),
        (-23, 1, 6, 3, [("prin", 1, 0), ("(2,w)", 2, 0), ("(2,w-1)", 2, 1)]),
    ]
    for D, t, n, h, ideals in higher_h:
        O = QuadOrder(t, n)
        l, lam = find_split_prime(O, start=180)
        lam_b = (t - lam) % l
        max_c = max(c for _, c, _ in ideals)
        by_norm = enumerate_by_norm(O, max_c * l)
        total_xs = set()
        per_class = []
        for cname, c, r_id in ideals:
            xs = set()
            checked = False
            for nu, us in by_norm.items():
                if nu % c != 0:
                    continue
                nv = c * l - nu
                if nv not in by_norm or nv % c != 0:
                    continue
                us_b = [u for u in us if (u[0] + u[1] * r_id) % c == 0]
                vs_b = [v for v in by_norm[nv] if (v[0] + v[1] * r_id) % c == 0]
                for u in us_b:
                    u1 = O.eval_mod(u, lam, l)
                    u2 = O.eval_mod(u, lam_b, l)
                    for v in vs_b:
                        v1 = O.eval_mod(v, lam, l)
                        v2 = O.eval_mod(v, lam_b, l)
                        if v1 != 0 and u2 != 0:
                            x1 = (-u1 * pow(v1, -1, l)) % l
                            x2 = (v2 * pow(u2, -1, l)) % l
                            if x1 == x2 and x1 != 0:
                                xs.add(x1)
                                if not checked:
                                    O.herm_mul_check(u, v, c * l)
                                    A, B = O.inv_pair(u, v)
                                    assert A % c == 0 and B[0] % c == 0 and B[1] % c == 0
                                    tA, tB = A // c, (B[0] // c, B[1] // c)
                                    assert tA * tA + 4 * O.norm(tB) == l * l
                                    val = O.eval_mod(O.conj(tB), lam, l)
                                    assert val != 0
                                    assert (-tA * pow(2 * val, -1, l)) % l == x1
                                    checked = True
            assert checked
            per_class.append(f"{cname}:{len(xs)}")
            total_xs |= xs
        ratio = len(total_xs) / (l - 1)
        print(
            f"  D={D:4d} (h={h}) | l={l:3d} | total split E_b x E_bbar: "
            f"{len(total_xs):3d}/{l-1:3d} ({100*ratio:6.2f}%) [{', '.join(per_class)}] | OK"
        )


# =============================================================================
# 3. Part B: Projective CRT + Rational Reconstruction (Zero 2^k Sign Ambiguity)
# =============================================================================
def rational_reconstruct(a: int, m: int):
    """Recover (num, den) with a * den === num (mod m) and |num|, |den| < sqrt(m/2)."""
    a %= m
    r0, r1 = m, a
    t0, t1 = 0, 1
    bound = math.isqrt(m // 2)
    while r1 > bound:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    if t1 < 0:
        r1, t1 = -r1, -t1
    return r1, t1


def crt_pair(a1, m1, a2, m2):
    inv = pow(m1, -1, m2)
    k = ((a2 - a1) * inv) % m2
    return a1 + m1 * k, m1 * m2


def run_part_b():
    print("\n" + "=" * 78)
    print("PART B: PROJECTIVE CRT + RATIONAL RECONSTRUCTION (ZERO 2^k SIGN AMBIGUITY)")
    print("=" * 78)
    # Test on D = -15 (h=2), non-principal class (2, w), l = 1009 (a 10-bit prime)!
    O = QuadOrder(1, 4)  # D = -15
    l, lam = find_split_prime(O, start=1000)
    lam_b = (1 - lam) % l
    # Pick a genuine non-principal pair u, v in (2, w) with N(u) + N(v) = 2*l
    by_norm = enumerate_by_norm(O, 2 * l)
    u = v = x_true = None
    for nu, us in by_norm.items():
        if nu % 2 != 0:
            continue
        nv = 2 * l - nu
        if nv not in by_norm or nv % 2 != 0:
            continue
        for cu in us:
            if cu[0] % 2 != 0:
                continue
            u1, u2 = O.eval_mod(cu, lam, l), O.eval_mod(cu, lam_b, l)
            for cv in by_norm[nv]:
                if cv[0] % 2 != 0:
                    continue
                v1, v2 = O.eval_mod(cv, lam, l), O.eval_mod(cv, lam_b, l)
                if v1 and u2:
                    x1 = (-u1 * pow(v1, -1, l)) % l
                    if x1 == (v2 * pow(u2, -1, l)) % l and x1 != 0:
                        A, B = O.inv_pair(cu, cv)
                        if A != 0 and B[0] != 0 and B[1] != 0:
                            u, v, x_true = cu, cv, x1
                            break
            if u:
                break
        if u:
            break
    assert u is not None
    A_raw, B_raw = O.inv_pair(u, v)
    tA, tB = A_raw // 2, (B_raw[0] // 2, B_raw[1] // 2)
    assert tA * tA + 4 * O.norm(tB) == l * l

    # Collect small split primes r_i until M = prod r_i > 2 * l^2
    R0_crt, R1_crt, M = 0, 0, 1
    primes_used = []
    r = 17
    while M <= 2 * l * l:
        r += 2
        if not is_prime(r) or O.D % r == 0 or r == l:
            continue
        mus = [m for m in range(r) if (m * m - O.t * m + O.n) % r == 0]
        if not mus:
            continue
        mu = mus[0]
        mu_b = (O.t - mu) % r
        if mu == mu_b:
            continue
        # Simulate ONLY observing the unordered 2 lines in P^1(F_r)!
        u_m, v_m = O.eval_mod(u, mu, r), O.eval_mod(v, mu, r)
        ub_m, vb_m = O.eval_mod(O.conj(u), mu, r), O.eval_mod(O.conj(v), mu, r)
        # Quadratic form of the unordered pair of lines (up to arbitrary unknown scalar s_r!):
        s_r = (3 * r + 7) % r or 1  # arbitrary unknown scalar!
        alpha_q = (s_r * (-u_m * vb_m)) % r
        beta_q = (s_r * (u_m * ub_m - v_m * vb_m)) % r
        gamma_q = (s_r * (ub_m * v_m)) % r
        if beta_q == 0:
            continue  # skip primes dividing tA
        # Recover projective ratios [B0/A, B1/A] mod r with ZERO sign ambiguity!
        # -alpha_q = s * (B0 + B1 * mu), gamma_q = s * (B0 + B1 * mu_b)
        inv_diff = pow((mu - mu_b) % r, -1, r)
        s_B1 = ((-alpha_q - gamma_q) * inv_diff) % r
        s_B0 = ((-alpha_q - s_B1 * mu) % r)
        inv_beta = pow(beta_q, -1, r)
        ratio0 = (s_B0 * inv_beta) % r
        ratio1 = (s_B1 * inv_beta) % r
        R0_crt, M_new = crt_pair(R0_crt, M, ratio0, r)
        R1_crt, _ = crt_pair(R1_crt, M, ratio1, r)
        M = M_new
        primes_used.append(r)

    # Rational reconstruction!
    n0, d0 = rational_reconstruct(R0_crt, M)
    n1, d1 = rational_reconstruct(R1_crt, M)
    # Common denominator A_rec = lcm(d0, d1):
    g = math.gcd(d0, d1)
    A_rec = (d0 // g) * d1
    B0_rec = n0 * (A_rec // d0)
    B1_rec = n1 * (A_rec // d1)
    # Recover x from (A_rec, B_rec) — completely scale & sign invariant!
    B_rec_bar = O.conj((B0_rec, B1_rec))
    val = O.eval_mod(B_rec_bar, lam, l)
    x_rec = (-A_rec * pow(2 * val, -1, l)) % l
    assert x_rec == x_true
    print(f"  D=-15 (h=2, ideal (2,w)), l={l}, true x={x_true}")
    print(f"  True normalized (tA, tB) = ({tA}, {tB}); reconstructed = ({A_rec}, ({B0_rec}, {B1_rec}))")
    print(f"  Used {len(primes_used)} small primes {primes_used} (M={M} > 2*l^2={2*l*l})")
    print(f"  ZERO-AMBIGUITY RECOVERED x = {x_rec} == {x_true}!! OK!")


# =============================================================================
# 4. Part C: Real Finite-Field E/F_p 1D Single-Sum Elliptic Net Verification
# =============================================================================
def random_pt_of_order(E: EC, N: int, order: int):
    cof = N // order
    for x in range(1, E.p):
        rhs = (x * x * x + E.A * x + E.B) % E.p
        if rhs == 0 or pow(rhs, (E.p - 1) // 2, E.p) != 1:
            continue
        P = E.mul(cof, (x, E.sqrt_mod(rhs)))
        if P is not None and E.mul(order, P) is None:
            return P
    return None


def single_sum_extract_lines(E: EC, l: int, r: int, Ps, Qs, Dr, T2=None):
    """
    Evaluate the 1D single-sum S_x(c1, c2) of length l on E^2 purely over F_p.
    If T2 is None: evaluate directly on E[r]^2.
    If T2 is a 2-torsion point: evaluate on shifts (0,1) and (1,0) of E[r]^2 + T2.
    """
    p = E.p
    assert math.gcd(l, p - 1) == 1
    inv_l_pm1 = pow(l, -1, p - 1)

    D_pt = Dr if T2 is None else E.add(Dr, T2)
    ordD = r if T2 is None else 2 * r
    net = EllipticNet(E, [Ps, Qs, D_pt])

    def get_gamma(vecB):
        r1 = (net.get(vecB) * E.inv(net.get(tuple((l + 1) * t for t in vecB)))) % p
        r2 = (net.get(tuple(2 * t for t in vecB)) * E.inv(net.get(tuple((l + 2) * t for t in vecB)))) % p
        GB = bezout_recover(p, l + 2, l + 4, r1, r2)
        return pow(GB, inv_l_pm1, p), GB

    gP, GP = get_gamma((1, 0, 0))
    gQ, GQ = get_gamma((0, 1, 0))

    def get_beta(is_Q, GB):
        idx = (lambda i, j: (0, i, j)) if is_Q else (lambda i, j: (i, 0, j))
        u1 = E.inv((pow(GB, l, p) * net.get(idx(l, 1))) % p)
        u2 = ((net.get(idx(1, 1)) * net.get(idx(0, 1 + ordD)))
              * E.inv((net.get(idx(1, 1 + ordD)) * net.get(idx(0, 1))) % p)) % p
        return bezout_recover(p, l, ordD, u1, u2)

    bP, bQ = get_beta(False, GP), get_beta(True, GQ)
    zpow = lambda b, e: pow(b, e, p) if e >= 0 else pow(E.inv(b), -e, p)

    def S(a1, a2):
        tot = 0
        for j in range(l):
            w1, w2 = net.get((j, 0, a1)), net.get((0, j, a2))
            if w1 and w2:
                term = (w1 * w2) % p
                term = (term * pow(gP, j * j, p) * pow(gQ, j * j, p)) % p
                term = (term * zpow(bP, j * a1) * zpow(bQ, j * a2)) % p
                tot = (tot + term) % p
        return tot

    if T2 is None:
        zeros = {(c1, c2) for c1 in range(r) for c2 in range(r) if S(c1, c2) == 0}
        lines = [
            (c1, c2)
            for c1 in range(r) for c2 in range(r)
            if (c1, c2) != (0, 0) and (c1 == 1 or (c1 == 0 and c2 == 1))
            and all(((t * c1) % r, (t * c2) % r) in zeros for t in range(r))
        ]
        return sorted(lines)
    else:
        found = set()
        for s1, s2 in ((0, 1), (1, 0)):
            zeros = set()
            for c1 in range(r):
                a1 = c1 if c1 % 2 == s1 else c1 + r
                for c2 in range(r):
                    a2 = c2 if c2 % 2 == s2 else c2 + r
                    if S(a1, a2) == 0:
                        zeros.add((c1, c2))
            for c1 in range(r):
                for c2 in range(r):
                    if (c1, c2) == (0, 0) or not (c1 == 1 or (c1 == 0 and c2 == 1)):
                        continue
                    if all(((t * c1) % r, (t * c2) % r) in zeros for t in range(r)):
                        found.add((c1, c2))
        return sorted(found)


def canon_line(a, b, mod):
    a %= mod
    b %= mod
    if a != 0:
        return (1, (b * pow(a, -1, mod)) % mod)
    return (0, 1)


def find_heegner_curve(D, t, n, A_rat, B_rat, l_t, r_t):
    """Find a prime p with 4p = t_p^2 + |D|*f^2 where curve y^2 = x^3 + A_rat*x + B_rat (or twist) has l_t*r_t | #E(F_p)."""
    D_abs = -D
    for f in range(1, 25):
        for tp_abs in range(1, 350):
            num = tp_abs * tp_abs + D_abs * f * f
            if num % 4 != 0:
                continue
            p = num // 4
            if p < 200 or not is_prime(p) or p in (l_t, r_t) or (4 * A_rat**3 + 27 * B_rat**2) % p == 0:
                continue
            if f % l_t == 0 or f % r_t == 0 or math.gcd(l_t, p - 1) != 1:
                continue
            for sgn in (1, -1):
                t_p = sgn * tp_abs
                N = p + 1 - t_p
                if N % (l_t * r_t) != 0 or N % (l_t * l_t) == 0 or N % (r_t * r_t) == 0:
                    continue
                # Check Frobenius eigenvalues exist
                if D % l_t == 0 or D % r_t == 0:
                    continue
                # Construct curve or quadratic twist matching order N
                nqr = next(z for z in range(2, p) if pow(z, (p - 1) // 2, p) == p - 1)
                for tw in (1, nqr):
                    E = EC(p, (A_rat * tw * tw) % p, (B_rat * tw**3) % p)
                    # Verify order on 3 random points
                    ok = True
                    tested = 0
                    for x in range(1, 40):
                        rhs = (x**3 + E.A * x + E.B) % p
                        if rhs != 0 and pow(rhs, (p - 1) // 2, p) == 1:
                            pt = (x, E.sqrt_mod(rhs))
                            if E.mul(N, pt) is not None:
                                ok = False
                                break
                            tested += 1
                            if tested >= 3:
                                break
                    if not ok:
                        continue
                    # Also verify P of exact order l_t and Tr of exact order r_t exist
                    P = random_pt_of_order(E, N, l_t)
                    Tr = random_pt_of_order(E, N, r_t)
                    if P is None or Tr is None:
                        continue
                    return E, N, t_p, f, P, Tr
    raise RuntimeError(f"Curve not found for D={D}")


def test_real_heegner_curve(D, t, n, A_rat, B_rat, l_t, r_t):
    O = QuadOrder(t, n)
    E, N, t_p, f, P, Tr = find_heegner_curve(D, t, n, A_rat, B_rat, l_t, r_t)
    # Eigenvalue of w_D on E(F_p):
    # If t == 1: pi_p = (t_p - f)/2 + f*w_D === 1  => w_D === (2 - t_p + f)/(2f)
    # If t == 0: pi_p = t_p/2 + (f/2)*sqrt(D) = t_p/2 + f*w_D === 1 => w_D === (2 - t_p)/(2f)
    # Unified! In both cases (with D = t^2 - 4n, sqrt(D) = 2*w_D - t):
    #   pi_p = (t_p + f*(2*w_D - t))/2 = (t_p - t*f)/2 + f*w_D === 1 on E(F_p)
    #   => w_D === (2 - t_p + t*f) / (2*f)!!
    lam = ((2 - t_p + t * f) * pow(2 * f, -1, l_t)) % l_t
    mu = ((2 - t_p + t * f) * pow(2 * f, -1, r_t)) % r_t
    assert (lam * lam - t * lam + n) % l_t == 0
    assert (mu * mu - t * mu + n) % r_t == 0
    lam_b = (t - lam) % l_t

    # Public Cornacchia factor pi_bar with N(pi_bar) = l_t and pi_bar(lam_b) = 0 mod l_t
    by_norm = enumerate_by_norm(O, l_t + 1)
    pibar = next(z for z in by_norm[l_t] if O.eval_mod(z, lam_b, l_t) == 0)
    c0 = O.eval_mod(pibar, lam, l_t)
    c0_r = O.eval_mod(pibar, mu, r_t)
    assert c0 != 0 and c0_r != 0

    # Find an x_sec in 2..l_t-2 that splits as E x E with (0,0)-fixed parity (or 2-torsion shifted)
    chosen = None
    for x_sec in range(2, l_t - 1):
        for nu, us in by_norm.items():
            nv = l_t - nu
            if nv not in by_norm:
                continue
            for u in us:
                u1, u2 = O.eval_mod(u, lam, l_t), O.eval_mod(u, lam_b, l_t)
                for v in by_norm[nv]:
                    v1, v2 = O.eval_mod(v, lam, l_t), O.eval_mod(v, lam_b, l_t)
                    if (u1 + x_sec * v1) % l_t == 0 and (-x_sec * u2 + v2) % l_t == 0:
                        # Prefer u in 2*O or v in 2*O so no 2-torsion shift is needed
                        if (u[0] % 2 == 0 and u[1] % 2 == 0) or (v[0] % 2 == 0 and v[1] % 2 == 0):
                            chosen = (x_sec, u, v, False)
                            break
                if chosen:
                    break
            if chosen:
                break
        if chosen:
            break
    assert chosen is not None, f"No c=1 even-parity x found for D={D}"
    x_sec, u, v, _ = chosen
    Q = E.mul(x_sec, P)
    Ps, Qs, Dr = E.mul(c0, P), E.mul(c0, Q), E.mul(c0_r, Tr)
    got_lines = single_sum_extract_lines(E, l_t, r_t, Ps, Qs, Dr, T2=None)

    # Predicted lines from M(u, v)
    ub, vb = O.conj(u), O.conj(v)
    u_m, v_m = O.eval_mod(u, mu, r_t), O.eval_mod(v, mu, r_t)
    r20_m, r21_m = O.eval_mod(O.neg(vb), mu, r_t), O.eval_mod(ub, mu, r_t)
    pred_lines = sorted([canon_line(-v_m, u_m, r_t), canon_line(-r21_m, r20_m, r_t)])
    assert got_lines == pred_lines, f"D={D} LINE MISMATCH: got {got_lines} != pred {pred_lines}"

    # Verify algebraic recovery
    A, B = O.inv_pair(u, v)
    x_rec = (-A * pow(2 * O.eval_mod(O.conj(B), lam, l_t), -1, l_t)) % l_t
    assert x_rec == x_sec
    print(
        f"  D={D:3d} (h=1) | F_{E.p:<5d} | l={l_t:2d}, r={r_t:2d} | pibar={str(pibar):8s} "
        f"| x={x_sec:2d} | F_p lines={got_lines} == pred | x_rec={x_rec} OK!"
    )


def test_real_h2_curves():
    """Verify real h(D)=2 curves for D=-15 and D=-20 with NON-PRINCIPAL primes l!"""
    # --- 1. D = -15 (h = 2), NON-PRINCIPAL l = 17, testing BOTH principal (x=5) & non-principal (x=3) splits! ---
    O15 = QuadOrder(1, 4)
    p, l, r = 61519, 17, 19
    E = EC(p, 58544, 55569)
    N, lam, lam_b, mu = 62016, 6, 12, 11
    P = random_pt_of_order(E, N, l)
    Tr = random_pt_of_order(E, N, r)
    alpha = (-5, -1)  # N(alpha) = 2*17 = 34, alpha in p_bar * a
    assert O15.norm(alpha) == 2 * l and O15.eval_mod(alpha, lam_b, l) == 0
    c0, c0_r = O15.eval_mod(alpha, lam, l), O15.eval_mod(alpha, mu, r)
    T2 = (502, 0)
    assert (T2[0] ** 3 + E.A * T2[0] + E.B) % p == 0

    for x_sec, split_kind, u, v, c_b, use_t2 in [
        (5, "principal E x E", (-1, 0), (2, -2), 1, None),
        (3, "NON-PRIN E_b x E_bbar", (-4, -1), (-2, -1), 2, T2),
    ]:
        Q = E.mul(x_sec, P)
        got = single_sum_extract_lines(E, l, r, E.mul(c0, P), E.mul(c0, Q), E.mul(c0_r, Tr), T2=use_t2)
        ub, vb = O15.conj(u), O15.conj(v)
        pred = sorted([
            canon_line(-O15.eval_mod(v, mu, r), O15.eval_mod(u, mu, r), r),
            canon_line(-O15.eval_mod(ub, mu, r), O15.eval_mod(O15.neg(vb), mu, r), r),
        ])
        assert got == pred, f"D=-15 x={x_sec} mismatch: {got} != {pred}"
        A, B = O15.inv_pair(u, v)
        tA, tB = A // c_b, (B[0] // c_b, B[1] // c_b)
        assert tA * tA + 4 * O15.norm(tB) == l * l
        x_rec = (-tA * pow(2 * O15.eval_mod(O15.conj(tB), lam, l), -1, l)) % l
        assert x_rec == x_sec
        print(
            f"  D=-15 (h=2) | F_{p:<5d} | l={l:2d} (NON-PRIN), r={r:2d} | {split_kind:21s} "
            f"| x={x_sec:2d} | F_p lines={got} == pred | x_rec={x_rec} OK!"
        )

    # --- 2. D = -20 (h = 2), w^2 + 5 = 0, H_{-20}(X) = X^2 - 1264000 X - 681472000 ---
    # Non-principal split primes for D=-20: l === 3, 7 mod 20 (since a^2+5b^2 === 1,4,5,6,9,14,16 mod 20; 2a^2+2ab+3b^2 === 3,7 mod 20!)
    # Check l = 23 (=== 3 mod 20): 2*23 = 46 = 1^2 + 5*3^2 = 1 + 45!! So N(1 + 3w) = 46 = 2*23!
    # Wait: l = 7 (too small?), l = 23, r = 7 (splits in O_{-20}: (-20/7) = (1/7) = +1!)
    O20 = QuadOrder(0, 5)
    l20, r20 = 23, 7
    found20 = None
    for f in range(1, 20):
        for tp_abs in range(2, 400, 2):  # 4p = t^2 + 20 f^2 => t even
            num = tp_abs * tp_abs + 20 * f * f
            if num % 4 != 0:
                continue
            p20 = num // 4
            if p20 < 300 or not is_prime(p20) or p20 in (l20, r20):
                continue
            if f % l20 == 0 or f % r20 == 0 or math.gcd(l20, p20 - 1) != 1:
                continue
            # Check H_{-20} splits mod p20: disc = 5 * 565760^2
            if pow(5, (p20 - 1) // 2, p20) != 1:
                continue
            for sgn in (1, -1):
                t_p = sgn * tp_abs
                N20 = p20 + 1 - t_p
                if N20 % (l20 * r20) != 0 or N20 % (l20 * l20) == 0 or N20 % (r20 * r20) == 0:
                    continue
                Etmp = EC(p20, 0, 1)
                sq5 = Etmp.sqrt_mod(5)
                j = ((1264000 + 565760 * sq5) * pow(2, -1, p20)) % p20
                if j in (0, 1728 % p20):
                    continue
                k = (j * pow((1728 - j) % p20, -1, p20)) % p20
                A0, B0 = (3 * k) % p20, (2 * k) % p20
                nqr = next(z for z in range(2, p20) if pow(z, (p20 - 1) // 2, p20) == p20 - 1)
                for tw in (1, nqr):
                    E20 = EC(p20, (A0 * tw * tw) % p20, (B0 * tw**3) % p20)
                    xtest = next(x for x in range(1, 80) if pow((x**3 + E20.A * x + E20.B) % p20, (p20 - 1) // 2, p20) == 1)
                    if E20.mul(N20, (xtest, E20.sqrt_mod((xtest**3 + E20.A * xtest + E20.B) % p20))) is not None:
                        continue
                    P20 = random_pt_of_order(E20, N20, l20)
                    Tr20 = random_pt_of_order(E20, N20, r20)
                    if P20 and Tr20:
                        found20 = (E20, N20, t_p, f, P20, Tr20)
                        break
                if found20:
                    break
            if found20:
                break
        if found20:
            break
    assert found20 is not None
    E20, N20, t_p20, f20, P20, Tr20 = found20
    # w_D = sqrt(-5), t = 0: pi_p = t_p/2 + f*w_D === 1 => w_D === (2 - t_p)/(2*f)
    lam20 = ((2 - t_p20) * pow(2 * f20, -1, l20)) % l20
    mu20 = ((2 - t_p20) * pow(2 * f20, -1, r20)) % r20
    assert (lam20 * lam20 + 5) % l20 == 0 and (mu20 * mu20 + 5) % r20 == 0
    lam20_b = (-lam20) % l20
    by_n20 = enumerate_by_norm(O20, 2 * l20 + 1)
    alpha20 = next(z for z in by_n20[2 * l20] if O20.eval_mod(z, lam20_b, l20) == 0)
    c0_20 = O20.eval_mod(alpha20, lam20, l20)
    c0_r20 = O20.eval_mod(alpha20, mu20, r20)
    # Note: for D = -20, non-principal primes l === 3, 7 mod 20 satisfy l === 3 mod 4!
    # Since a^2 + 5b^2 === 0, 1, 2 mod 4 (never 3), N(u)+N(v)=l forces one norm === 2 mod 4
    # (u in (2, w-1) \ 2*O), so the lines sit on the 2-torsion shifted coset using the
    # ALWAYS-rational 2-torsion point T2 of E20 (since t_p is always even for D=-20)!
    roots2_20 = [x for x in range(E20.p) if (x**3 + E20.A * x + E20.B) % E20.p == 0]
    assert roots2_20, "D=-20 always has a rational 2-torsion point!"
    T2_20 = (roots2_20[0], 0)
    chosen20 = None
    for x_sec in range(2, l20 - 1):
        for nu, us in by_n20.items():
            nv = l20 - nu
            if nv not in by_n20:
                continue
            for u in us:
                u1, u2 = O20.eval_mod(u, lam20, l20), O20.eval_mod(u, lam20_b, l20)
                for v in by_n20[nv]:
                    v1, v2 = O20.eval_mod(v, lam20, l20), O20.eval_mod(v, lam20_b, l20)
                    if (u1 + x_sec * v1) % l20 == 0 and (-x_sec * u2 + v2) % l20 == 0:
                        chosen20 = (x_sec, u, v)
                        break
                if chosen20:
                    break
            if chosen20:
                break
        if chosen20:
            break
    assert chosen20 is not None
    x_sec, u, v = chosen20
    Q20 = E20.mul(x_sec, P20)
    got20 = single_sum_extract_lines(
        E20, l20, r20, E20.mul(c0_20, P20), E20.mul(c0_20, Q20), E20.mul(c0_r20, Tr20), T2=T2_20
    )
    ub, vb = O20.conj(u), O20.conj(v)
    pred20 = sorted([
        canon_line(-O20.eval_mod(v, mu20, r20), O20.eval_mod(u, mu20, r20), r20),
        canon_line(-O20.eval_mod(ub, mu20, r20), O20.eval_mod(O20.neg(vb), mu20, r20), r20),
    ])
    assert got20 == pred20, f"D=-20 mismatch: {got20} != {pred20}"
    A20, B20 = O20.inv_pair(u, v)
    x_rec20 = (-A20 * pow(2 * O20.eval_mod(O20.conj(B20), lam20, l20), -1, l20)) % l20
    assert x_rec20 == x_sec
    print(
        f"  D=-20 (h=2) | F_{E20.p:<5d} | l={l20:2d} (NON-PRIN), r={r20:2d} | principal E x E (T2)  "
        f"| x={x_sec:2d} | F_p lines={got20} == pred | x_rec={x_rec20} OK!"
    )


def run_part_c():
    print("\n" + "=" * 78)
    print("PART C: REAL FINITE-FIELD E/F_p SINGLE-SUM 1D ELLIPTIC NET VERIFICATION")
    print("=" * 78)
    heegner_curves = [
        # (D, t, n, A, B, l, r)
        (-3,  1, 1,    0,    7, 13,  7),
        (-4,  0, 1,    1,    0, 13,  5),
        (-7,  1, 2,  -35,  -98, 23, 11),
        (-8,  0, 2,  -30,   56, 17, 11),
        (-11, 1, 3, -264, 1694, 23,  5),
        (-19, 1, 5, -152,  722, 17,  7),
    ]
    for D, t, n, A, B, l_t, r_t in heegner_curves:
        test_real_heegner_curve(D, t, n, A, B, l_t, r_t)
    test_real_h2_curves()


if __name__ == "__main__":
    run_part_a()
    run_part_b()
    run_part_c()
    print("\n*** ALL PART A + PART B + PART C UNIFIED CM COLLAPSE CHECKS PASSED 100%! ***")
