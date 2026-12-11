# Owner repair note: first forest45 coefficient-source diagnostics

## Executed evidence

The complete source-bound diagnostic packet is `443a4a5c5b8f7be4ee5b8a642d4f0f65dc5c35de`, from source `e12597f392b5f4235799508cc89651f16f5b5a89`, workflow run `48672293223`, job `149601224932`. Its complete raw log has SHA-256 `3c91b4220037e5cb6e6e9a091262daba5af1c4f2c9863524417eb2074a8b6397`. No fresh phase was accepted.

These are proposed compiler repairs only. They require an independent source-delta review and another strict build; this note does not claim successful elaboration.

## MovingCoefficientLabelHomotopy

Old blob: `245aa5d2d34c6711de068039b0fe368bf897a3b7`.
New blob: `9398c38b5401ac3adad4c4aa42512074fc8ca18b`.

The only two edits annotate the source membership variable in the two inclusion witnesses in the private `exists_graph_label_homotopyEquiv` statement:
`hz : z ∈ cobordismFixedBoundaryLower prof P`.

The original errors at lines 61 and 62 reported that the type of `hz` was an unresolved membership metavariable, so its conjunction projection could not be elaborated. The annotations specify the already intended domain; neither subset map changes.

The entire `ActualCoefficientLabels` section is byte-identical. All three public theorem statements, proof bodies, names, kinds and axiom print commands are unchanged. The private statement has only explicit type annotations.

## OriginalFrozenCoefficientLabels

Old blob: `24cd545910a56b6228ff47cd43a1a2e63e9101d9`.
New blob: `0edb7cc3fd7717f7d09d40a001db95f2194ff26d`.

Four bounded changes address the reported primary failures and warnings:

1. The two homological namespace opens move inside `namespace JainFirst.PolygonClass`. They are still in scope for the two homology calculations that use them. They no longer expose the two unrelated constants named `d` while elaborating the later payload constructor pattern. The coefficient payload definition itself is otherwise byte-identical. The readback and frozen-class errors occurred after this malformed definition, so their proof bodies are retained for the next compiler run rather than changed speculatively.

2. The unused proof-field binder `boundary z hz` is renamed `boundary _z hz`. Its type and body are unchanged up to binder name.

3. Equality of the original disc pair map followed by inclusion with the widened-label disc pair map is proved by `TopPair.hom_ext_of_fst`. The ambient composite simplifies by the exported `TopPair.Hom.fst_comp`, `TopPair.ofSubsetMap_fst` and `Category.comp_id`; the remaining ambient map equality is literal reflexivity. This avoids unfolding the opaque definition of `TopPair.ofSubsetMap` in both components. It uses the same original disc map and boundary inclusion.

4. `coefficientStripLabelInclusion` is written as an `abbrev` with EXACTLY the original proposition and proof body. It remains a definition (`ConstantInfo.defnInfo`), and the forest audit must continue to require its full material body. The only declaration metadata change is the abbreviation reducibility hint. The parent explicitly approved this choice. No theorem conversion, axiom gate change, or linter suppression is made.

All six public theorem headers are mechanically byte-identical. All six axiom print commands are unchanged. The four public definitions remain four actual definitions; their intended data/proofs are unchanged, apart from the stated binder name and reducibility hint.

## Exact primary APIs read

- TauCeti, pinned `aa3cfad1274c06cff25f2b58848498b3c3f68d0f`, `TauCeti/Topology/Category/TopPair.lean`, blob `13891a648f691c15a67c6375fc618c86b2046489`: `hom_ext_of_fst`, `Hom.fst_comp`, `ofSubsetMap_fst`, and the non-exposed `ofSubsetMap` implementation.
- Pinned mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/Topology/Category/TopPair.lean`, blob `45b5585c312b50e49ed8ef4822fb9e17d0e2b924`: the actual pair components and `ofHom`.
- `JainFirst/Floer/Disc.lean`, blob `c8a679248bca889695154ad2851c839c56ef8e69`: the exposed literal `Disc.pairMap`, `Disc.relClass`, area and disc data.
- `NativeBubblePayload`, blob `bb89ef1fc3329b5706a106cf8f4b340461d60140`: exact payload constructor, area and attachment definitions.
- `ContinuationBubblePaperClassData`, blob `470b5c5f1cf9d9d20485f7a59e3097f08ae13e39`: frozen labelled classes.
- `JainFirst/Floer/Cards/PolygonMapDisc.lean`, blob `1d3d9b8a84ab9fd29fb6178e1c57fafb23ba9232`: labelled disc pushforward.
- Lean `v4.36.0`, `src/Lean/Linter/DefProp.lean`, blob `200f0b092745759f4c387a6a7c119d511d41e35a`: the linter checks `info.isDefinition` and explicitly skips `info.hints.isAbbrev`. This supports the intentional transparent inclusion certificate without suppressing the linter.

## Inventory impact

No required public head or actual constant kind changes. No origin, full-body selector, or guard may be removed. The source inventory hashes need the two new blobs. A syntax-level inventory scanner should recognize `abbrev` as the same definition kind already expected by the executable auditor.
