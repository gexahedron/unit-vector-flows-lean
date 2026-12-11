# Authored compact second compiler repair: pointwise zero derivative

Status: **source-only repair proposal, awaiting independent root review and the actual strict fresh gate**. This note is by the repair author, not an independent review. No compiler, Lean/Lake, or receipt wrapper has been run for the candidate.

## Original failure and exact parent

The parent is `ee0022a222a5f25048acbe174eaf6150b6433605`, tree `faa78e192c8abd16d40174b8134810d21dfecca3`. The original producer is `3dc46a38b8d039cfdc5d1854a45b7e94fee7a2cd`, run `48701752270/1`, job `149702806642`.

The native original incremental log is 21,614 bytes, SHA-256 `6531e298df318d215ac0ad8fa016a9d57cf883ae6c6024779b6f2e2e7fd90848`. I read the complete diagnostics and independently verified the original 40,932-byte readable ZIP, SHA-256 `93b83045b797ee335ad3800ab91d027e9b77787bef406a5c87327c33c3bc15ce`, all 14 unique safe members and all 13 indexed byte/hash records. Materialized copies match the original archive; its index binds the exact parent, producer and run. The archive itself is not included in this research checkpoint.

The log reports that `NativeCompactPhysicalOriginalDirectional` and `NativeSelectedContinuationReadoutDirectionalConjugacy` built incrementally. The sole failed implementation owner is `NativeCompactPhysicalOriginalStateDirectional`. This is useful incremental progress, not fresh acceptance of any contribution. The failed run's readable verifier is not invoked.

The two unsolved goals are in the final auxiliary coefficient identification. First, the proof of `hDerivativeZero z` leaves the pointwise derivative of a constant zero function. Second, the four-term coefficient calculation still contains this unremoved derivative. The same second calculation triggers the deprecated `ContinuousLinearMap.zero_apply` warning and unused `hValue`, `hDerivativeZero` and `add_zero` simp arguments. There is no diagnostic in the earlier auxiliary chart construction, transport of original derivative surjectivity, or the all-slope conjugacy.

## Two exact proof-block changes

The first block replaces the function-valued simplification by the actual pointwise API:

```lean
    rw [hValueZero]
    exact fderivWithin_const_apply (0 : Fibre)
```

At pinned Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/Analysis/Calculus/FDeriv/Const.lean` distinguishes `fderivWithin_const_apply`, whose conclusion evaluates the derivative at x, from `fderivWithin_const`, whose conclusion is a function equality for `Function.const`. The former matches the actual failed goal directly. It requires no additional unique-differentiability or state-derivative hypothesis.

The second block rewrites the two already proved literal zero identities before expanding the raw coefficient:

```lean
    rw [hn,hm,hDerivativeZero z,hValue z]
    simp only [spatialCoefficientFirstJet,zero_apply,map_zero,add_zero,
      ContinuationSectionCoefficients.statePrincipal,
      ContinuationSectionCoefficients.statePotential,hParameter]
```

This order matters. The former combined simp list could simplify the full bounded-value function via `map_zero` before the explicitly named `hDerivativeZero` matched it. The reported residual goal indeed has the derivative of the rewritten constant function. Applying the pointwise derivative identity first avoids that matching problem. The proved pointwise value identity is then applied to the coordinate argument. The remaining simplification retains every original full first-jet term: the principal-derivative term vanishes because its actual transverse argument is now zero, while the zeroth derivative remains the original `statePotential` at the same background and parameter.

The deprecated qualified zero-application alias is replaced by the current `zero_apply`. The pinned Mathlib `ContinuousLinearMap/Basic.lean` explicitly defines the old name as a deprecated alias of this theorem. `map_zero` handles the remaining continuous-linear-map application to zero; `add_zero` removes that term. No broad unfolding or linter/option suppression is introduced.

## Mathematical and public-interface preservation

The original public theorem header, its hypotheses and all its conclusion fields are byte-identical. The complete source prefix, including the auxiliary private constructor, is unchanged. The subsequent proof from `hOntoN` through the final all-slope right inverse is byte-identical. Imports, options, budgets, local-instance commands and every other owner/audit/parser/manifest remain unchanged.

The result still belongs to the supplied original C at the supplied arbitrary represented state x. It still constructs an auxiliary centred chart at the same physical solution, transports the original onto property, identifies the actual L-infinity coefficient N′ with M₀ from its full raw formula, and returns directional Fredholmness through the existing complete conjugacy. No centre assumption on x, equality of independently chosen coefficients, new inverse premise, or derivative-zero premise is added. In particular, the coefficient identity is not inferred from equality of completed operators.

`EXACT-REPLACEMENTS.json` contains the two once-only old/new blocks. Native forward reconstruction gives the candidate, and reverse reconstruction recovers every original source byte. This is an implementation check, not a Lean elaboration claim.

## Exact source pins

- Original owner: 19,021 bytes, SHA-256 `0f86968a8ec811e2234b5c1935c43dbc6e48c586222ff63a546390daf26158cb`, Git blob `bcad289709b9220a968c3ea2cb293c764e01490a`.
- Candidate owner: 19,019 bytes, 351 LF, SHA-256 `444b0045a51b1c360618bc43be6d218d149f71cb24f043f31da3be45c1636826`, Git blob `fda3271006d9b7ad2fdd43759da2aee9aa240ad7`.
- Pinned pointwise derivative API: `Mathlib/Analysis/Calculus/FDeriv/Const.lean`, 14,761 bytes, SHA-256 `c8f775aac875707d5f0de761dee87e89a80514085af385102e20f1839d611118`, Git blob `b80792fde67f1fbf87c05634be81b3612096b41b`.
- Pinned zero-application API: `Mathlib/Topology/Algebra/Module/ContinuousLinearMap/Basic.lean`, 46,481 bytes, SHA-256 `dc0b1859240762386427a7f2c9396e1834cbd499ab65a06c00cdb20111620ba4`.
- Original four-term symbol: `JainFirst/Analysis/SpatialCoefficientFirstJet.lean`, 761 bytes, SHA-256 `523ca7ad1e3bc2842ddc2a6e7170288939c31e7643d544df34b87d1ab0a0cc78`.
- Original centre coefficient definitions: `JainFirst/Pairwise/NativeSelectedContinuationFredholmChartData.lean`, 9,084 bytes, SHA-256 `f122b2bf17040c47972693cb082cfd610c189967053097c26772369e68bfe8c5`.

The full primary-source and manifest pins are in `PRIMARY-SOURCE-PINS.json`. All were fetched from their immutable defining revisions and checked by Git blob identity. The selected plaintext diagnostic is preserved; the full original job, archive and inherited material remain outside this publication. The original sliced-inverse action remains Open.
