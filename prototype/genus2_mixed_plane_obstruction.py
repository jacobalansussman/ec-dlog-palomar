#!/usr/bin/env python3
"""Numerical controls for the genus-two mixed-plane cross-Gram obstruction.

For the even characteristic, Fourier restriction gives the quadratic form

    sum_{r,s} Omega[r,s] * n[r]^T * (M[r] * M[s]^T) * n[s].

The usual collapse to period ell*Omega requires every Gram block to equal
ell*I.  In particular Mx*M0^T = ell*I, which forces M0 = Mx.

This script preserves three controls:
  * distinct planes with non-diagonal Omega: the proposed identity fails;
  * the same distinct planes with diagonal Omega: the identity holds;
  * a common plane with non-diagonal Omega: the identity holds.

The test is zero-dependency and uses truncated theta series only as numerical
controls.  The off-diagonal bilinear-form argument and matrix forcing statement
are proved independently in
ECDlogPalomar/Genus2HCDLP/MixedPlaneObstruction.lean.
"""

import cmath
import itertools
import math

ELL = 3
BOUND = 5

MX = [
    [1, 1, 1, 0],
    [-1, 0, 1, -1],
    [0, 1, -1, -1],
    [1, -1, 0, -1],
]
UX = [1, -1, 0, -1]
VX = [1, 1, 1, 0]

# MX*O, where O swaps the first two columns, gives a different public plane.
M0 = [
    [1, 1, 1, 0],
    [0, -1, 1, -1],
    [1, 0, -1, -1],
    [-1, 1, 0, -1],
]
U0 = [0, 1, 2, 1]
V0 = [1, 0, 2, 2]

OMEGA = [
    [0.2 + 1.1j, 0.15 + 0.35j],
    [0.15 + 0.35j, -0.1 + 1.3j],
]
OMEGA_DIAGONAL = [
    [0.2 + 1.1j, 0j],
    [0j, -0.1 + 1.3j],
]
Z = [
    [0.11 + 0.05j, -0.07 + 0.03j],
    [-0.09 + 0.04j, 0.13 - 0.02j],
    [0.06 - 0.03j, 0.08 + 0.05j],
    [-0.12 - 0.04j, -0.05 + 0.07j],
]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def mat_vec(matrix, vector):
    return [dot(row, vector) for row in matrix]


def theta_even(omega, z):
    """Truncated genus-two theta value with alpha=beta=0."""
    total = 0j
    for n0, n1 in itertools.product(range(-BOUND, BOUND + 1), repeat=2):
        quadratic = (
            n0 * n0 * omega[0][0]
            + 2 * n0 * n1 * omega[0][1]
            + n1 * n1 * omega[1][1]
        )
        linear = n0 * z[0] + n1 * z[1]
        total += cmath.exp(1j * math.pi * quadratic + 2j * math.pi * linear)
    return total


def theta4_even(omega, arguments):
    return math.prod((theta_even(omega, z) for z in arguments), start=1 + 0j)


def mixed_plane_error(omega, auxiliary_matrix, auxiliary_u, auxiliary_v):
    lhs = 0j
    for j0, k0, j1, k1 in itertools.product(range(ELL), repeat=4):
        arguments = []
        for i in range(4):
            w0 = j0 * UX[i] + k0 * VX[i]
            w1 = j1 * auxiliary_u[i] + k1 * auxiliary_v[i]
            arguments.append(
                (
                    ELL * Z[i][0] + w0 / ELL,
                    ELL * Z[i][1] + w1 / ELL,
                )
            )
        lhs += theta4_even(omega, arguments)

    mx_z0 = mat_vec(MX, [z[0] for z in Z])
    m0_z1 = mat_vec(auxiliary_matrix, [z[1] for z in Z])
    ell_omega = [[ELL * omega[r][s] for s in range(2)] for r in range(2)]
    rhs = ELL**4 * theta4_even(
        ell_omega,
        [(ELL * mx_z0[i], ELL * m0_z1[i]) for i in range(4)],
    )
    return abs(lhs - rhs) / max(1.0, abs(rhs))


def verify_planes():
    for matrix, u, v in ((MX, UX, VX), (M0, U0, V0)):
        for i in range(4):
            for j in range(4):
                assert dot(matrix[i], matrix[j]) == (ELL if i == j else 0)
        assert dot(u, u) % ELL == 0
        assert dot(v, v) % ELL == 0
        assert dot(u, v) % ELL == 0
        for row in matrix:
            assert dot(row, u) % ELL == 0
            assert dot(row, v) % ELL == 0


def main():
    verify_planes()
    generic = mixed_plane_error(OMEGA, M0, U0, V0)
    diagonal = mixed_plane_error(OMEGA_DIAGONAL, M0, U0, V0)
    common = mixed_plane_error(OMEGA, MX, UX, VX)

    print(f"non-diagonal Omega, distinct planes: relative error {generic:.3e}")
    print(f"diagonal Omega, distinct planes:     relative error {diagonal:.3e}")
    print(f"non-diagonal Omega, common plane:    relative error {common:.3e}")

    assert generic > 1e-8, "the distinct-plane obstruction witness disappeared"
    assert diagonal < 1e-9, "diagonal-Omega positive control failed"
    assert common < 1e-9, "common-plane positive control failed"

    cross = [
        [dot(MX[i], M0[j]) for j in range(4)]
        for i in range(4)
    ]
    print("Mx*M0^T:")
    for row in cross:
        print("  ", row)
    assert cross != [[ELL if i == j else 0 for j in range(4)] for i in range(4)]
    print("All mixed-plane obstruction controls passed.")


if __name__ == "__main__":
    main()
