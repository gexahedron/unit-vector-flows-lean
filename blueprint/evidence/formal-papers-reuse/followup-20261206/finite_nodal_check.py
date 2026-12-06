#!/usr/bin/env python3
"""Exact-rational adversarial checks, not a proof or a Lean build.

X=R^2, Y=X'=Y'=P=R, all product norms are max norms.
D(x,z)=x, Q(f)=(f,q*f), D'=Q'=id,
ev(x,z)=a*x+b*z, ev'(g)=c*g, K(p)=(0,p/b), b != 0.
Check signs, matching, right-inverse equations and the stated norm bound.
"""

from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json


def main():
    values = list(map(F, [-2,-1,0,1,2]))
    nonzero = list(map(F, [-2,-1,"-1/2","1/2",1,2]))
    samples = list(map(F, [-1,0,1]))
    cases = 0
    operators = 0
    for a,b,c,q in product(values, nonzero, values, values):
        qnorm = max(F(1),abs(q))
        knorm = 1/abs(b)
        evnorm = abs(a)+abs(b)
        evpnorm = abs(c)
        bound = (1+knorm*(evnorm+evpnorm))*qnorm
        exact_operator_norm = max(F(1),(abs(a)+abs(c))/abs(b))
        assert exact_operator_norm <= bound
        operators += 1
        for f,g in product(samples,repeat=2):
            delta = a*f+b*q*f-c*g
            x,z = f,q*f-delta/b
            assert a*x+b*z-c*g == 0
            assert x == f
            assert z == (c*g-a*f)/b
            assert max(abs(x),abs(z),abs(g)) <= bound*max(abs(f),abs(g))
            cases += 1

    uniform = []
    for n in [1,2,4,8,16,32]:
        eps = F(1,n)
        # Matching forces z=g/eps, so R(0,1) already has norm n.
        uniform.append({"epsilon":str(eps), "component_inverse_norms":[1,1],
                        "evaluation_norms":[str(eps),"1"],
                        "evaluation_lift_norm":n, "forced_inverse_norm_lower_bound":n})

    # In R^3, D(x,z,w)=x, ev(x,z,w)=z. Selected Q(f)=(f,0,0), K(p)=(0,p,0).
    # The constructed inverse has w=0 and the stated bound is 3. Other right inverses may add w=N*f.
    N = 10
    constructed_bound = 3
    arbitrary_inverse_norm = N
    assert arbitrary_inverse_norm > constructed_bound

    result = {
        "status":"PASS_EXACT_RATIONAL_SANITY_CHECK_ONLY",
        "scope":"Finite signs/norm checks and explicit counterexamples; no theorem proof or kernel audit",
        "operators_checked":operators,"input_cases_checked":cases,
        "uniformity_counterexample":uniform,
        "arbitrary_inverse_counterexample":{
            "same_component_Q_Qprime_K_bound":constructed_bound,
            "another_valid_matched_inverse_norm":arbitrary_inverse_norm,
            "lesson":"The theorem bounds its constructed R, not every preselected inverse."},
        "off_reference_warning":{
            "family":"F(x,a)=(1+a)x on an infinite-dimensional Banach space",
            "reference":"at (0,0), state derivative is id; total is [id,0] and Fredholm",
            "other_point":"at (0,-1), total derivative is zero and not Fredholm",
            "lesson":"Reference-point attachment must not be extended to arbitrary parameters."},
    }
    Path(__file__).with_name('finite_nodal_result.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:v for k,v in result.items() if k != 'uniformity_counterexample'},indent=2))


if __name__ == '__main__':
    main()
