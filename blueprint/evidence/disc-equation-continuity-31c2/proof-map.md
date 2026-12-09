# The original disc equation: proof map and scope

## The action and the equation

The sole owned action is `face-pregluing--disc-equation-continuity`.
Its original contract is preserved verbatim in `original-action.json`.
The contribution's public consumer is
`JainFirst.Unconditional.DiscEquationContinuity.original_disc_equation_continuity`
in `JainFirst/Unconditional/DiscEquationContinuity/Main.lean`.

Fix an ordinary stage and retained ordinary face, or an original local-S face,
an attaching node, and a positive reference scale. Let `D` be precisely the
family selected by `DiscScaleFrames.ordinaryFrames` or
`DiscScaleFrames.trineFrames`. On the original fixed source at the reference
scale, the function in the theorem is

\[
  \Phi_a(v)=h_a^{-1}\bigl(F_a(g_a(v))\bigr).
\]

Here `g_a` is `D.source a`, `h_a` is `D.target a`, and `F_a` is the original
measured equation of the same retained `W`. In Lean this function is
`pulledEquation D a`. Its value at zero is the inverse target identification
applied to the actual pregluing residual. The proof does not replace that
residual by zero.

## Precise conclusion

There is a positive radius and an open parameter neighbourhood of the fixed
positive reference scale such that all of the following hold on one fixed
closed source ball:

1. The source identification sends every point of the ball into the actual
   region of the original equation at each scale in that neighbourhood.
2. The transported equation is smooth in the state at every point of the
   ball, including its boundary.
3. At every scale in that neighbourhood, both the values and the actual
   Frechet derivatives vary continuously in scale, uniformly over the
   entire ball. Derivatives are compared in the operator norm of the
   original fixed source and original fixed measured target.

Equivalently, for every positive tolerance and every scale in the resulting
neighbourhood, all sufficiently close scales in the same neighbourhood give
both value distance and derivative distance smaller than that tolerance at
every point of the ball. This is the proposition `LocalC1Equation` in `Main`.
The all-carrier theorem includes every ordinary stage, including the empty
stage, and every original local-S face.

The inputs are the original retained `W`, the original `StageWeight`, the
bounds `0 < epsilonL < pi`, and `W.PhysicalDomains`. The same inputs already
occur in the retained-frame and physical-coefficient APIs. `W.PhysicalDomains`
records coefficient-domain constraints on that retained `W`; the existing
`selectedWeightOrder_retainedJointOriginalDiscW_with_physical_domains`
producer supplies these constraints with the selected `W`. Continuity of the
transported equation, an inverse for its derivative, or a solved correction
are not additional hypotheses.

## Reduction to existing mathematics

| Module | What is proved for the original objects |
| --- | --- |
| `Readers` | The retained value and jet readers are continuous in operator norm; their literal readbacks agree with the original section. The transported original residual agrees with its fixed-density representation. |
| `OrdinaryBackground` and `TrineData` | The actual physical coefficients, bounded background and centre residual give local continuous parameter data on the original faces. |
| `OrdinaryModel` and `TrineLiteral` | The complete physical residual equals the existing restored Banach equation on the actual source region and coefficient domain. This is a literal equation identity, including the offset. |
| `Generic` | A continuous model parameter and the local literal identity transfer the existing uniform Banach-model theorem to the actual equation. Local equality on an open state neighbourhood identifies the actual Frechet derivative. |
| `Ordinary` and `Trine` | The generic result is instantiated for the two original kinds of face and transported through the fixed target density isometry. |
| `Main` | The ordinary closed-ball theorem and a smaller trine closed ball give the joint statement with the original carrier quantifiers and named frame families. |

The existing analytic engine is
`JainFirst.Pairwise.NativeOrdinaryTwistedEquationBanach`, in particular
`exists_uniform_restoredBanachEquation`. This reduction does not use
compactness of a ball in the infinite-dimensional state space. The generic
lemma uses the proved uniform model estimate and continuity of its
coefficient/reader/offset parameter. The underlying
`JainFirst.Analysis.UniformBanachParameter` theorem obtains uniform control
from joint Banach smoothness near the background and zero state; its compact
set is the singleton `{(p₀, 0)}`. Equality on an open state neighbourhood
transfers smoothness and the genuine derivative. The final closed ball lies
strictly inside that open ball, so no derivative restricted to the ball is
substituted for the Frechet derivative.

## Relationship to the paper

The manuscript invokes disc gluing in the finite-boundary calculation at
`eq:pair-square` in
`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`. This action supplies
one analytic ingredient of that gluing construction for the retained
equations. It does not by itself prove the compactified-boundary
identification or the differential-square formula. The source reviews have
not identified a manuscript correction required by this contribution.

This is a local assertion at each positive reference scale. A fixed-space
limit at scale zero, uniformly bounded right inverses, nonlinear corrections,
collars, compactification, and continuation are separate actions. The proof
preserves the original contract's distinction between these later steps and
the positive-scale continuity proved here.

## Acceptance boundary

This document describes the intended theorem and the reviewed construction.
Acceptance additionally requires a successful exact-source fresh build of
the nine implementation roots and `Audit`, the exhaustive actual-origin
declaration audit, and independent validation of the original compiler
artifact and original contract. The draft's source and individual successful
diagnostic modules alone do not close the action. The final acceptance record,
when present, is authoritative for the checked source and execution details.
