#!/usr/bin/env python3
"""
Zero-dependency numerical verification of Genus-2 Riemann Theta theorems:
- Theorem G1a (plane_sum_genusG_theta4_factor): all 16 characteristics (6 odd + 10 even)
  on non-diagonal Omega in H_2, testing both signM(M) = +1 and signM(M) = -1.
- Theorem G1b (single_point_coset_expansion): exact l^2-coset expansion of the single-point
  V_x (x) <P_1> sum, plus explicit non-vanishing on a hyperplane (M Z)_0 = 0 where the full
  V_x (x) L sum vanishes identically.
"""

import cmath
import math
import sys


def char_parity(alpha, beta):
    return sum(a * b for a, b in zip(alpha, beta)) % 2


def riemann_theta_g2(omega, alpha, beta, z, bound=4):
    """Genus-2 Riemann theta function with characteristic (alpha/2, beta/2)."""
    total = 0j
    i_pi = 1j * math.pi
    o00, o01 = omega[0][0], omega[0][1]
    o10, o11 = omega[1][0], omega[1][1]
    a0, a1 = alpha
    b0, b1 = beta
    z0, z1 = z
    for n0 in range(-bound, bound + 1):
        v0 = 2 * n0 + a0
        for n1 in range(-bound, bound + 1):
            v1 = 2 * n1 + a1
            quad = v0 * o00 * v0 + v0 * o01 * v1 + v1 * o10 * v0 + v1 * o11 * v1
            lin = v0 * z0 + v1 * z1
            ch = v0 * b0 + v1 * b1
            total += cmath.exp(i_pi * (quad / 4.0 + lin + ch / 2.0))
    return total


def riemann_theta4_g2(omega, alpha, beta, Y, bound=4):
    prod = 1 + 0j
    for i in range(4):
        prod *= riemann_theta_g2(omega, alpha, beta, Y[i], bound=bound)
    return prod


def sign_M(M):
    s = sum((sum(row) - 1) // 2 for row in M)
    return -1 if (s % 2 != 0) else 1


def mat_mul_vec_c(M, Z):
    """Compute (M Z)_i in C^2 for i in range(4)."""
    out = []
    for i in range(4):
        z0 = sum(M[i][j] * Z[j][0] for j in range(4))
        z1 = sum(M[i][j] * Z[j][1] for j in range(4))
        out.append((z0, z1))
    return out


def verify_matrix(M, ell, u_int, v_int):
    # Check M * M^T = ell * I and M^T * M = ell * I
    for i in range(4):
        for j in range(4):
            mmt = sum(M[i][k] * M[j][k] for k in range(4))
            mtm = sum(M[k][i] * M[k][j] for k in range(4))
            expected = ell if i == j else 0
            assert mmt == expected and mtm == expected, f"Non-orthogonal M at ({i},{j})"
    # Check rows of M are orthogonal to u_int, v_int mod ell (since V_x is self-orthogonal)
    for row in M:
        assert sum(row[j] * u_int[j] for j in range(4)) % ell == 0
        assert sum(row[j] * v_int[j] for j in range(4)) % ell == 0


def test_g1a(omega, ell, u_int, v_int, M, Z, label):
    verify_matrix(M, ell, u_int, v_int)
    sM = sign_M(M)
    MZ = mat_mul_vec_c(M, Z)
    l_omega = [[ell * omega[r][s] for s in range(2)] for r in range(2)]
    l_MZ = [(ell * MZ[i][0], ell * MZ[i][1]) for i in range(4)]

    all_chars = [
        ((a0, a1), (b0, b1))
        for a0 in (0, 1) for a1 in (0, 1)
        for b0 in (0, 1) for b1 in (0, 1)
    ]
    odd_chars = [c for c in all_chars if char_parity(*c) == 1]
    assert len(odd_chars) == 6, f"Expected 6 odd chars, got {len(odd_chars)}"

    max_err = 0.0
    for alpha, beta in all_chars:
        par = char_parity(alpha, beta)
        # Check oddness at z = 0
        if par == 1:
            val0 = riemann_theta_g2(omega, alpha, beta, (0j, 0j), bound=4)
            assert abs(val0) < 1e-13, f"Odd theta did not vanish at 0: {val0}"

        # LHS: sum over j, k in (Fin 2 -> Fin ell)
        lhs = 0j
        for j0 in range(ell):
            for j1 in range(ell):
                for k0 in range(ell):
                    for k1 in range(ell):
                        j = (j0, j1)
                        k = (k0, k1)
                        W = [[j[r] * u_int[i] + k[r] * v_int[i] for r in range(2)] for i in range(4)]
                        exp_sign = sum(alpha[r] * W[i][r] for r in range(2) for i in range(4))
                        chi = -1.0 if (exp_sign % 2 != 0) else 1.0
                        Y = [
                            (ell * Z[i][0] + W[i][0] / ell, ell * Z[i][1] + W[i][1] / ell)
                            for i in range(4)
                        ]
                        lhs += chi * riemann_theta4_g2(omega, alpha, beta, Y, bound=4)

        rhs = (ell ** 4) * (sM ** par) * riemann_theta4_g2(l_omega, alpha, beta, l_MZ, bound=3)
        err = abs(lhs - rhs) / max(1.0, abs(rhs))
        max_err = max(max_err, err)
        assert err < 1e-10, f"G1a mismatch ({label}, {alpha}, {beta}): lhs={lhs}, rhs={rhs}, err={err}"

    print(f"[PASS] G1a ({label}, signM={sM:+d}): all 16 chars (6 odd + 10 even), max rel err = {max_err:.3e}")


def test_g1b(omega, ell, u_int, v_int, d1_int, d2_int, M, Z):
    sM = sign_M(M)
    MZ = mat_mul_vec_c(M, Z)
    l_omega = [[ell * omega[r][s] for s in range(2)] for r in range(2)]
    i_pi = 1j * math.pi

    odd_chars = [
        ((a0, a1), (b0, b1))
        for a0 in (0, 1) for a1 in (0, 1)
        for b0 in (0, 1) for b1 in (0, 1)
        if (a0 * b0 + a1 * b1) % 2 == 1
    ]

    max_err = 0.0
    for alpha, beta in odd_chars:
        par = char_parity(alpha, beta)
        # LHS: single-point sum over j0, k0 in Fin ell (only coordinate 0 shifted!)
        lhs = 0j
        for j0 in range(ell):
            for k0 in range(ell):
                w0 = [j0 * u_int[i] + k0 * v_int[i] for i in range(4)]
                exp_sign = sum(alpha[0] * w0[i] for i in range(4))
                chi = -1.0 if (exp_sign % 2 != 0) else 1.0
                Y = [(ell * Z[i][0] + w0[i] / ell, ell * Z[i][1]) for i in range(4)]
                lhs += chi * riemann_theta4_g2(omega, alpha, beta, Y, bound=4)

        # RHS: exact l^2 coset expansion over c1, c2 in Fin ell with shifts Delta_i = (0, (1/l)(M r)_i)
        rhs = 0j
        for c1 in range(ell):
            for c2 in range(ell):
                r = [c1 * d1_int[j] + c2 * d2_int[j] for j in range(4)]
                Mr = [sum(M[i][j] * r[j] for j in range(4)) for i in range(4)]
                # Delta_i = (0, Mr[i] / ell), shift in argument is (ell * Omega) * Delta_i
                Y_shift = [
                    (
                        ell * MZ[i][0] + l_omega[0][1] * (Mr[i] / ell),
                        ell * MZ[i][1] + l_omega[1][1] * (Mr[i] / ell),
                    )
                    for i in range(4)
                ]
                sign_r = -1.0 if ((beta[1] * sum(r)) % 2 != 0) else 1.0
                rr = sum(rj * rj for rj in r)
                rZ1 = sum(r[j] * Z[j][1] for j in range(4))
                phi_r = sign_r * cmath.exp(i_pi * omega[1][1] * rr + 2.0 * i_pi * ell * rZ1)
                rhs += phi_r * riemann_theta4_g2(l_omega, alpha, beta, Y_shift, bound=4)

        rhs *= (ell ** 2) * (sM ** par)
        err = abs(lhs - rhs) / max(1.0, abs(rhs))
        max_err = max(max_err, err)
        assert err < 1e-10, f"G1b mismatch ({alpha}, {beta}): lhs={lhs}, rhs={rhs}, err={err}"

    print(f"[PASS] G1b exact l^2-coset expansion (all 6 odd chars): max rel err = {max_err:.3e}")

    # Now test hyperplane failure: choose Z with (M Z)_0 = (0, 0), generic in other rows!
    # M = [[1,1,1,0], [-1,0,1,-1], [0,1,-1,-1], [1,-1,0,-1]]
    # Pick Z = M^T * W / ell where W[0] = (0, 0) and W[1..3] are generic!
    W = [
        (0.0 + 0.0j, 0.0 + 0.0j),
        (0.17 + 0.09j, 0.29 - 0.06j),
        (-0.23 + 0.11j, 0.13 + 0.08j),
        (0.31 - 0.07j, -0.19 + 0.12j),
    ]
    Z_hyp = [
        (
            sum(M[i][j] * W[i][0] for i in range(4)) / ell,
            sum(M[i][j] * W[i][1] for i in range(4)) / ell,
        )
        for j in range(4)
    ]
    MZ_hyp = mat_mul_vec_c(M, Z_hyp)
    assert abs(MZ_hyp[0][0]) < 1e-14 and abs(MZ_hyp[0][1]) < 1e-14

    alpha, beta = (1, 0), (1, 0)  # odd characteristic
    # Full V_x (x) L sum must vanish:
    full_sum = 0j
    for j0 in range(ell):
        for j1 in range(ell):
            for k0 in range(ell):
                for k1 in range(ell):
                    W_shift = [[(j0 if r == 0 else j1) * u_int[i] + (k0 if r == 0 else k1) * v_int[i] for r in range(2)] for i in range(4)]
                    exp_sign = sum(alpha[r] * W_shift[i][r] for r in range(2) for i in range(4))
                    chi = -1.0 if (exp_sign % 2 != 0) else 1.0
                    Y = [(ell * Z_hyp[i][0] + W_shift[i][0] / ell, ell * Z_hyp[i][1] + W_shift[i][1] / ell) for i in range(4)]
                    full_sum += chi * riemann_theta4_g2(omega, alpha, beta, Y, bound=4)

    # Single-point V_x (x) <P_1> sum at the exact same hyperplane point:
    single_sum = 0j
    for j0 in range(ell):
        for k0 in range(ell):
            w0 = [j0 * u_int[i] + k0 * v_int[i] for i in range(4)]
            exp_sign = sum(alpha[0] * w0[i] for i in range(4))
            chi = -1.0 if (exp_sign % 2 != 0) else 1.0
            Y = [(ell * Z_hyp[i][0] + w0[i] / ell, ell * Z_hyp[i][1]) for i in range(4)]
            single_sum += chi * riemann_theta4_g2(omega, alpha, beta, Y, bound=4)

    assert abs(full_sum) < 1e-12, f"Expected full sum to vanish on hyperplane, got {full_sum}"
    assert abs(single_sum) > 1e-3, f"Expected single-point sum to be nonzero, got {single_sum}"
    print(f"[PASS] G1b hyperplane contrast at (M Z)_0 = 0:")
    print(f"       |full V_x (x) L sum|        = {abs(full_sum):.3e} (vanishes)")
    print(f"       |single-point V_x (x) <P1>| = {abs(single_sum):.6f} (NONZERO -> single-point lifting fails!)")


def main():
    ell = 3
    # a0 = 1, b0 = 1, inv2 = -1 (mod 3), x = 1 (centered small lifts for fast numerical truncation):
    u_int = [1, -1, 0, -1]
    v_int = [1, 1, 1, 0]
    d1_int = [-1, 0, 1, 1]
    d2_int = [0, -1, -1, 1]
    M_pos = [
        [1, 1, 1, 0],
        [-1, 0, 1, -1],
        [0, 1, -1, -1],
        [1, -1, 0, -1],
    ]
    M_neg = [
        [-1, -1, -1, 0],
        [-1, 0, 1, -1],
        [0, 1, -1, -1],
        [1, -1, 0, -1],
    ]
    # Non-diagonal symmetric Omega in Siegel upper half-space H_2
    omega = [
        [0.2 + 1.1j, 0.15 + 0.35j],
        [0.15 + 0.35j, -0.1 + 1.3j],
    ]
    Z = [
        (0.11 + 0.05j, -0.07 + 0.03j),
        (-0.09 + 0.04j, 0.13 - 0.02j),
        (0.06 - 0.03j, 0.08 + 0.05j),
        (-0.12 - 0.04j, -0.05 + 0.07j),
    ]

    test_g1a(omega, ell, u_int, v_int, M_pos, Z, "M_pos")
    test_g1a(omega, ell, u_int, v_int, M_neg, Z, "M_neg")
    test_g1b(omega, ell, u_int, v_int, d1_int, d2_int, M_pos, Z)
    print("ALL NUMERICAL CHECKS PASSED.")


if __name__ == "__main__":
    main()
