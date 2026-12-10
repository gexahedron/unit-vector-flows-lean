# Joint initial cylindrical and base-model weight selection

**Uncompiled research candidate; independent review pending.** This isolated checkpoint belongs to the same action #213 investigation. It does not change an existing selector, a production file, another agent's action, a contribution manifest, a workflow, the paper or the blueprint.

## Exact retention issue

The accepted all-stage ordinary directional theorem consumes
`∃ baseCap, BaseModelWeightCap G φ ε baseCap ∧ δ < baseCap`.
The current complete-cylindrical weight record retains the actual endpoint rates and spectra, full product-frame and diagonal-transfer weight conditions, and ordinary continuation admissibility, but does not explicitly retain this normalized base-model cap.

`selectedWeightOrder_with_originalPacket_baseModels` already demonstrates the appropriate initial-selection pattern. This candidate reuses the same production base cap and combines it with the complete-cylindrical cap before the original packet is selected.

## Construction

The single public theorem is
`NativeCylindricalCommonWeightPicker.select_originalPacket_at_completeCylindricalWeight_and_baseModels`.

1. `exists_completeCylindricalWeightCap` supplies a positive cap β_C whose conclusion holds for every later local family F and parameter aL at each permitted δ.
2. `exists_baseModelWeightCap` supplies a positive cap β_B whose normalized models work for every later local family/member at that same local height ε.
3. The proof invokes `originalLocalPacket_selector` exactly once below `min β_C β_B`.
4. The full returned original packet is retained unchanged. The complete-cylindrical certificate follows from δ<β_C, and the base-model certificate follows from δ<β_B.

No inverse of the full preglue and no new target estimate is assumed. The existing original cylindrical end family Q, its height and collar, and the native cylindrical test window W are input data. Here Q is the cylindrical end-family parameter, not an ordinary recovery function; neither kind of datum is replaced.

## Same-witness boundary

This is a stronger **initial existence theorem**. Forgetting the last base-cap conjunct recovers the weaker initial packet/cylindrical conclusion with the exact same existential F,aL,δ. It does not prove that a pre-existing weaker selector's chosen values satisfy the new cap, and it does not identify two independent `Classical.choose` results.

The stronger result must be used before choosing the ordinary and continuation component charts, the ordinary recovery Q, the preglue frame family and its original physical phase. It chooses no regular continuation auxiliary parameter; that one common parameter is still selected later from the same retained family. No downstream old datum is silently shrunk or reselected.

The theorem does not itself select all required regular families or promote the complete nine-case sliced-inverse action. It provides the particular initial retention clause needed to apply the accepted all-stage directional result to the same ordinary component.

## Review and validation

The source uses only production imports at immutable main916e927b. The full actual cap definitions, the original packet selector call in the existing complete-cylindrical theorem, and the base-model selector proof were read. Both caps are obtained before the single packet call, and their quantifiers permit the exact returned F,aL. All theorem-specific hypotheses appear explicitly in the statement; hQ and W also occur in the returned certificate.

The source is 4621 UTF-8 bytes / 95 LF lines, SHA-256 `500bbe869412e3299ebebf5f7b0297c0f56b981cfe97e78defd54637f78b3799`, Git blob `fb2e75030ccf8b2b31458e6abfc48c121c7a7f7e`. The source-written inventory is one public theorem, no public definitions, no private helpers, and two local instance commands. This is not an elaborated-origin count.

No compiler has been run. The native workspace is offline; exact GitHub text, immutable input hashes and full public readback are the saved evidence. Existing peer work and selectors remain untouched.
