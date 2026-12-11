# Independent review: compact disc-parent signed junction repair

**PASS** for executed blob `100bc63725c06739059c462356770cb0e50ffedb` → candidate `10c7551f036561c901093fab21abcb1112cdc3a6`. This is a source review; actual compiler re-execution remains required.

I read both full sources, the full owned block of `bef461104d08b46b2823b25d91f816f6114dbb58` (canonical raw lines 2337–2566), owner receipt `e81b2a8d59de1c7ddc51d90e635a8709d7be96d8`, and machine report `6209047ce31467bf9f657dab46e8eb4c009a0aec`. The packet binds exact source `a3fb77fa74f8debf7c4d2b6d035d280539d351a2`, run 48782896665, job 149975689697, raw SHA256 `5db7cecbdb22754cf30211acf5624693a6e375415ee140b0f71bc5de0c618fee`. The two primary failures and their unused-simp warnings have the reported selected-index mismatch.

The candidate contains exactly two identical proof-line replacements:
```lean
    dsimp only [sel,Function.comp_apply] at hn ⊢
    simp only [actualPackedBoundaryWidth,ite_eq_right hn]
```

The local definition is already `sel := C.select ∘ κ`. After the existing `C.first` or `C.last` rewrite, the width conditional uses `C.select (κ (ψ n))`, whereas the existing nonzero proof retains `(sel ∘ ψ) n`. The added reduction exposes that same index in both locations. It does not choose another selector or prove a different rate.

I independently fetched both defining primaries at the executed source: `BoundaryNeckBypassPackedAnchor.lean`, blob `8d218b8310e94ae7c6b6924ac20bf61584c37309`, and `CompactBubbleOriginalRootOccupiedSignedData.lean`, blob `1e16f07b5236b20de684255be3405e4c76a7c61e`. The former defines the exact zero-test width and already uses the same nonzero conditional simplification; the latter's first/last fields are the exact composed endpoint widths consumed here.

Applying the two replacements reproduces the complete candidate; their inverses reproduce the complete executed source. Both source hashes match the owner report. The full public header remains byte-identical, SHA256 `b9df8bd8e3e67baa8c4e0ee97ba5f24ea99b6c12af08e5fc3e789f685c3441e9`, as does the enclosing prefix. All imports, options, guards, original maps, parent attachment, full cuts, readout and public clock remain unchanged. There are no material definitions or new declarations in this module.

No local build, extra fixtures, ref mutation, guard weakening, or compiler-acceptance claim was made. Independent machine evidence: `a2b62515bf6cc7b025c6636c852bb85d5d090420`.
