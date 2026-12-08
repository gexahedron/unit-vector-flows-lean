# Focused independent review of the transverse correction

## Disposition and scope

**PASS for the mathematical scope reviewed. No substantive issue found and no Lean change requested.**

Reviewer: `/root/cut_homotopy`, 2026-12-08. The reviewer authored the separate cut and selected-application modules, not the three sets of declarations below. Earlier assistance on these files was limited to compiler-level section-variable and source-visibility diagnostics. This is a supplemental review of the correction argument; it does not replace the independent whole-contribution contract review or executable acceptance gates.

The following exact sources were read in full after their reported strict diagnostic passes:

| Source under `JainFirst/Unconditional/ContinuationCollaredClass/` | SHA-256 |
| --- | --- |
| `TransverseCorrection.lean` | `3fd2472eb030e6509112f5517908eb4269777b0f7ce16dd9fb4caf944dce4e1b` |
| `ActualTransverseCorrection.lean` | `c7a3e35318cf4d4137f63f887a219b5cec6dcca76f8b06ccc050e83c9aad9e4a` |
| `ClassDifference.lean` | `27a60ce10b1bc7348b0a4c981cb1322571fbaa87c5390d244dd30c16d6eda7f6` |

The manuscript examined was `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, SHA-256 `f9470e810fc88096b03d4a6e4e86abea79eeea6d6ed021d31e6a8ecf64956e2e`. Primary supporting definitions were checked in `Floer/SignedSquareClassCore.lean`, `Floer/SignedSquareReparametrization.lean`, `Floer/Cards/ClassInvariant2ConeCore.lean`, and `Pairwise/NativeContinuationEndpointActualSewing.lean`.

## 1. Correction signs and source-square argument

Write `Q = [0,1]²`, `R(s,t) = (s,r(t))`, and `E_e(τ,t) = F(e,H(τ,t))`, where `H(0,t)=t`, `H(1,t)=r(t)`, and `H` fixes transverse endpoints. The reviewed identity is

\[
 [F\circ R]=[F]+[E_1]-[E_0].
\]

The signs agree with the repository's actual signed-square convention. `signedSquareClass_boundary` records the forward right path minus the forward left path, together with the labelled corner terms. The correction at end `e` has forward end boundary `F(e,r(t)) - F(e,t)`. Its labelled corner terms vanish because its lower and upper paths are constant in `τ`. Adding the right correction and subtracting the left therefore changes exactly the two required parametrized end chains, in the correct order. Reversing either displayed sign would fail this boundary calculation.

`source_transverse_correction` first proves this equality for the identity map of `Q`, with its **two separately labelled horizontal sides**. Boundary injectivity is applied there: the ambient square and each horizontal side are contractible. The supporting theorem explicitly requires both ambient contractibility and contractibility of every label, and the imported interval-side equivalences supply those hypotheses. The proof does not assume that the full target manifold or its Lagrangians are contractible.

The generic theorem then pushes this source identity forward by the original `F`, using `PolygonClass.map` and the actual lower/upper label maps. Thus the proof is a naturality argument in the correct open labelled-chain quotient, rather than a claim that arbitrary open surfaces are determined by their endpoints in the target.

## 2. Full-path hypotheses and literal smoothing

The generic cancellation theorem requires pointwise equality of the **entire ordered end paths**:

\[
 \forall t,\ F(0,t)=G(0,t),\qquad
 \forall t,\ F(1,t)=G(1,t).
\]

Its proof uses these equations at `H(τ,t)` to identify the two complete correction squares. Equality of corner points, boundary supports, or unparametrized path images is not substituted for these hypotheses. Neither individual correction is declared zero.

The actual application takes `r(t) = chordParameter (endpointSewnParameter t)` and the existing explicit interpolation `actualSewnParameterHomotopy`, whose real formula is `(1-τ)t + τ endpointSewnParameter(t)`. The four scalar endpoint identities are proved from that formula. This is the original cap sewing, not an independently chosen reparametrization or an assumed homotopy of the desired capped classes.

`actualSewnWholeSquare` is literally the original full-product `actualCollaredSquare` precomposed by `id × r`. `actualCollarEndCorrection e` applies that same original collar to the full end-parameter homotopy. Every compact factor and the planar collar segment remain present. In particular, a constant raw zero-Hamiltonian chord is not used to collapse its potentially nonconstant collared end path.

## 3. Independent data and clocks

`actualSewnWholeClass_sub_eq_original_of_endClocks` quantifies independently over `D'`, the second boundary tracks, and the second continuous interior clock. It requires the same full `input` and `output` maps and equality of clock values only at `chordStart` and `chordFinish`. The existing literal `actualCollaredSquare_output` and `_input` readbacks then identify the full sewn paths. No equality of interior Hamiltonians, almost-complex structures, or clocks is used.

The common ambient form, window `W`, supports `L,U`, and transverse sewing remain fixed. These restrictions are explicit and appropriate for one comparison problem; the theorem does not compare independently changed endpoint sewing data.

`ClassDifference` specializes this result to two one-way cap records with independent continuation data `K,K'` and their common literal moving-boundary clock. It retains both cap records and allows separate late indices `j,k`. The threshold `max Nu Nv` is obtained from the two individual whole-strip comparisons. Neither the physical cuts nor their sequences are identified, and the proof does not assume the desired class difference.

## 4. Manuscript correspondence and limits

The weights discussion defines the open labelled quotient as degree-two mapping-cone chains modulo degree-three boundaries and explicitly retains parametrized ends. Its reparametrization paragraph proves **longitudinal** invariance. The reviewed transverse correction respects this distinction.

The paragraph following `lem:vanishing-end-caps` uses a convex-chart contraction of an ordinary tail to its radial cap. The moving-boundary discussion around `eq:planar-collar-area` subsequently compares **differences** of collared strips with fixed ordered ends and fixed limiting clock values. The reviewed identity and cancellation provide precisely the additional bookkeeping needed when the common cap smoothing changes the parametrization of those collared ends. The signs match the paper's negative/output versus positive/input ordering.

No false manuscript assertion was found in these passages. Explicitly recording the transverse correction would clarify the exposition, but these reviewed theorems do not require changing the paper's class-difference claim. They do not prove the subsequent Fredholm/Maslov identification, area evaluation, or an independently required original selected-family construction. Those remain separate obligations; this review supports no unconditional closure of the entire Jain conjecture.

The three reviewed Lean sources were not edited during this review. Final contribution acceptance must separately record the frozen-source strict fresh checks, exhaustive actual-origin axiom audit, and original-contract review.
