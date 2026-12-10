# Independent delta review: phase norm proof repairs

**Verdict: PASS for the mathematical proof changes and unchanged public
contracts.** This is a source review, not a successful compiler result.
The reviewer ran no Lean compiler and changed no mathematical source or producer.

The reviewed checkout HEAD was `9043eda23ea8978a544270117988c77ed5321dcf`. Exact implementation hashes are:

| File | Reviewed SHA-256 |
| --- | --- |
| PhaseBound.lean | `7b312d39cf3492fc54d87ddd142eb46780ecb4c57d0208f0f8e7b9681a2aadfd` |
| PhaseFinite.lean | `ed7c9b46223dec8b74ac2d98a630192a50d8db80c3c7621e7c312d2de3e5141a` |

The older source reviews remain frozen historical records. Their former hashes
were respectively `2d49a6bdc93eee533027a382eed2ce6bda0f70a5ba8671fb44bc416ce8511fe3`
and `647bf8b6b076d7a237999c38fc0262bbfa6094bf4207bf02cf99afabaaf09e01`.

## What the compiler diagnostic established

The complete retained log for hosted run `48458708086`, attempt 1, job
`148853322349`, has SHA-256
`38117bfcb190968b02af695906162f98f536f6b58b9999216a7f774652a9d266`.
That run used the earlier five-root source at `ba954c9d` and failed in
`PhaseBound`. Its first diagnostic distinguished the opaque exported real-order
instances in the pointwise `Eq.le` proof. Its second reported the unavailable
`NormSMulClass` instance used by `norm_smul` on the continuous-linear-map space.
The analogous `PhaseFinite` change prevents the same proof pattern there; the
old failed run did not independently establish a `PhaseFinite` failure.

## Isometry bound

The isometry specialization now invokes the existing theorem
`LinearIsometry.norm_toContinuousLinearMap_le` on `e.toLinearIsometry`.
Its conclusion is precisely the needed operator-norm bound by one for the
underlying continuous linear map. It retains the same supplied isometry and
the same preceding bound with `L = 1`. It neither assumes that the operator
norm equals one nor introduces a nontrivial-space hypothesis.

## Decay estimate in the original norm

Both repaired decay arguments use the same valid implication. Put
`c = exp(-δ|a|)` and `d = exp(δ|a|)`. The exact identity `c*d = 1` gives

\[
 f=c\,(d f),\qquad
 \|f\|\le |c|\,\|d f\|=c\,\|d f\|\le cB.
\]

The scalar-action equality follows from `smul_smul` and `one_smul`.
`ContinuousLinearMap.opNorm_smul_le` supplies the inequality directly for the
operator norm; no norm-scaling equality instance on the operator space is
needed. The scalar norm is simplified only in `ℝ`, using positivity of the
exponential. Multiplication of the existing bound by the scalar is justified
by `Real.exp_nonneg`.

In `PhaseBound`, this uses exactly the earlier uniform scaled bound `h` and
its already selected positive `B`. In `PhaseFinite`, it uses exactly `hs` and
the same common `B = max 1 M`. The finite-family selection, empty-carrier
coverage, heterogeneous fibres, original phase functionals, and quantifier
order are unchanged. The construction still selects one constant before all
carrier, isometry, shift, and trace-plane choices.

The inspected pinned mathlib file
`Mathlib/Analysis/Normed/Operator/Basic.lean` has SHA-256
`04aa2e67d3eaf133fe2b1048d719c079dbfc431ed38ec3ae6514abe1bdefe190`.
It supplies both library lemmas with these contracts. The changes use ordinary
library inequalities and exact scalar algebra; no assumption, axiom, admission,
kernel option, or replacement norm was introduced.

## Contract and audit consequences

A direct comparison with `ba954c9d7dc6e63eec3fb3d8d92eeefb87b80dd9` found all four
`PhaseBound` theorem statements and the one `PhaseFinite` theorem statement
byte-for-byte unchanged. The diff is confined to the three proof sites described
above. Imports, contexts, typeclass assumptions, and declaration names are
unchanged. The eight-origin audit therefore retains its 46 public heads and
four definition bodies. Generated proof-helper counts must still be obtained
from the eventual complete fresh transcript for these new source hashes.

No mathematical or manuscript change is indicated by these repairs. Fresh
compilation and independent executable-evidence review remain required; the
failed old producer is not evidence that the repaired source passes. The full
native sliced-inverse action remains Open.
