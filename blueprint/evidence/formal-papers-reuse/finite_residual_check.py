#!/usr/bin/env python3
"""Independent exact-rational sanity checks; not a proof or a Lean build.

Scalar slice model in X=R^2, Y=R: D(u,v)=u, Q(t)=(t,0),
f(u,v)=u+c*u^2-(a+c*a^2), selected zero x=(a,0).
The remainder difference on the slice is c*(u^2-v^2), with K=abs(c),
M=1. We enumerate finite rational balls satisfying 4*M*K*r <= 1.
Also test the abstract contraction constants and demonstrate why neither
selected-zero nor trial-point slice membership may simply be omitted.
"""

import json
from fractions import Fraction as F
from pathlib import Path


def rational(x):
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def main():
    checked = 0
    radius_coefficient_pairs = 0
    zero_radius_cases = 0
    for r in map(F, [0, "1/4", "1/2", 1, 2]):
        for c in map(F, ["-1/4", "-1/8", 0, "1/8", "1/4"]):
            if 4 * abs(c) * r > 1:
                continue
            radius_coefficient_pairs += 1
            grid = sorted({r * F(k, 8) for k in range(-8, 9)})
            for a in grid:
                for y in grid:
                    # Check the actual quadratic-difference premise for these points.
                    assert abs(c * (a*a - y*y)) <= abs(c) * (abs(a) + abs(y)) * abs(a-y)
                    residual = y + c*y*y - (a + c*a*a)
                    picard_y = (a + c*a*a) - c*y*y
                    assert picard_y - y == -residual
                    assert abs(a - picard_y) <= F(1, 2) * abs(a-y)
                    assert F(2, 3) * abs(residual) <= abs(a-y) <= 2 * abs(residual)
                    checked += 1
                    zero_radius_cases += int(r == 0)

    # Sharp constants of the proof component, without assuming a global inverse.
    abstract = 0
    sharp = {}
    for lam in [F(k, 16) for k in range(-8, 9)]:
        for a in [F(k, 4) for k in range(-4, 5)]:
            for y in [F(k, 4) for k in range(-8, 9)]:
                phi_y = a + lam * (y-a)
                qresidual = y - phi_y
                d = abs(a-y)
                assert F(2, 3)*abs(qresidual) <= d <= 2*abs(qresidual)
                abstract += 1
                if a == 0 and y == 1 and lam in [F(-1, 2), F(1, 2)]:
                    sharp[rational(lam)] = {
                        "distance": rational(d), "preconditioned_residual": rational(abs(qresidual)),
                        "lower_is_equality": F(2, 3)*abs(qresidual) == d,
                        "upper_is_equality": 2*abs(qresidual) == d,
                    }

    # D(u,v)=f(u,v)=u, Q(t)=(t,0), M=1,K=0,r=1; remainder=0.
    # The l-infinity norm gives both examples exact rational distances.
    # Example 1: x=(0,0) in range Q; y=(0,1/2) outside range Q.
    # Example 2: x=(0,1/2) is a zero outside range Q; y=(0,0) in range Q.
    off_slice = []
    for omitted, x, y in [
        ("trial_point_slice", (F(0),F(0)), (F(0),F(1,2))),
        ("selected_zero_slice", (F(0),F(1,2)), (F(0),F(0))),
    ]:
        d = max(abs(x[0]-y[0]), abs(x[1]-y[1]))
        qf_y = abs(y[0])
        assert x[0] == 0 and d > 2*qf_y
        off_slice.append({"omitted_hypothesis": omitted, "distance": rational(d),
                          "preconditioned_residual": rational(qf_y),
                          "claimed_upper_bound_fails": True})

    result = {
        "status": "PASS_FINITE_EXACT_RATIONAL_CHECK_ONLY",
        "semantics": "Finite sanity checks, not a proof, compile receipt, or axiom audit",
        "quadratic_slice_cases": checked,
        "radius_coefficient_pairs": radius_coefficient_pairs,
        "zero_radius_cases": zero_radius_cases,
        "abstract_half_contraction_cases": abstract,
        "sharp_abstract_constants": sharp,
        "off_slice_counterexamples": off_slice,
    }
    out = Path(__file__).with_name("finite_residual_result.json")
    out.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
