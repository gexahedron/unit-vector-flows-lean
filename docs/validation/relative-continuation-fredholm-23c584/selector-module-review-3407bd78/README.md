# Focused selector Module projection review

**Source-level verdict: accepted. Compiler acceptance remains pending.**

This addendum covers only `3407bd78eb57402ce7494bef59ce6c4c443e9353`, tree `8048e6674d833cd134e18ded3d5653316893a688`, whose sole parent is the reviewed proof `7ad335ceaffacbc00475ad74f37b78e046cb681b`. The complete earlier integration and mathematical review remains recorded at `ab9790175825ea739f1b3a73843a86269de077f4`.

## Exact delta

A complete Git-tree comparison finds one changed path: `JainFirst/Unconditional/RelativeIdentityRegularity/SelectedIdentityAdoption.lean`. Its new blob is `cd41906534243e33ea4d155ec28f20edc8031845`, SHA256 `5f970e352beeeb57d31a0e4dae888911261abc277659ba7a58bdbafed968f4c9`.

The only additions are a comment and these two declarations, immediately before the existing finite-dimensional Jet supplier:

```lean
public local instance identityFredholmDerivativeModule : Module ℝ (Point →L[ℝ] Feature) :=
  (identityFredholmDerivativeNormedSpace (edge := edge)).toModule
public local instance identityFredholmJetModule : Module ℝ Jet :=
  (identityFredholmJetNormedSpace (edge := edge)).toModule
```

Deleting this exact addition restores the complete original 26,200-byte file. All four existing feature/derivative/Jet/finite-dimensional supplier declarations, including their private visibility modifiers, remain unchanged. Every existing public statement and proof, import, option, budget and linter setting is byte-identical.

## Mathematical and audit assessment

The pinned Mathlib `NormedSpace` class extends `Module`. Its complete primary source was rehashed at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, path `Mathlib/Analysis/Normed/Module/Basic.lean`, blob `0350660fc7cd3bf23a319af0ca91ca4dbbbafb32`. Each new alias projects the scalar-module field of the existing named normed-space value with the same edge argument. Thus the repair exposes the already chosen algebra; it adds no mathematical structure choice or analytic hypothesis.

The finite-dimensional supplier repeats the exact derivative/Jet Module pattern already diagnosed in MovingOneEnd. This review treats the two aliases as a bounded static propagation of that demonstrated issue. It does not report an observed selector compiler failure or an actual selector compilation success.

The existing `MovingRegularAttachmentAudit`, blob `d3b4d9121db4514dc3fee6b9e372cea3a49c0360`, directly public-imports and import-alls the selector module, enumerates every declaration by actual module origin, and recursively checks its axioms against Std3. Both added public local declarations are covered without changing its required-head list or freezing declaration counts.

The complete one-path delta preserves the 43-root manifest, all six audits, all current-main peer paths and the 15-file compact provenance inventory. The audit structure remains 37 implementations, six audits, 38 origin observations, 37 distinct origins, 69 required checks, 66 distinct heads and three complete selected-factory definition bodies.

## Contract retained

The original action and all nine cases remain as reviewed at 7ad. The actual active selector still constructs the state-Fredholm field for its own retained section. The original completion, reference, weight, endpoints, full chords and actual fixed-Hilbert-coordinate real-neck derivative are unchanged. No relative Fredholm premise, new choice of section, or equality with an independently selected reference has been added.

This addendum runs no compiler or workflow, changes no source or blueprint status, and claims no fresh proof acceptance.
