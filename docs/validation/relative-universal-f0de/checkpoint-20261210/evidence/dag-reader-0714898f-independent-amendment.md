# Reader amendment: literal JSON echo binding

This supersedes the exact-descriptor-binding portion of the source review for reader SHA256 `70820245937f664f4f9c3fdf409402d8a7323a0165769053a253444b0d78d113`. It does not invalidate the genuine codec fixture reconstruction or change any Lean proof source.

During the V2 review I identified an inherited Python equality gap: ordinary dictionary equality treats `{"metadata_free": true}` as equal to an echo containing numeric 1 or 1.0. The strict DAG_ROOT decoder rejected numeric metadata flags, but its AXIOMS echo was compared only with ordinary dict equality. Thus the claimed exact JSON-constructor binding needed tightening.

The corrected V1 reader is 20,701 bytes, SHA256 `0714898fd4e3f4bfe18642b818b6f80c1fa68d9f89635df24960842ffe0ee432`. I independently compared it with the frozen 70820245 bytes. Its only changes are the recursive `same_json` helper and use of that helper at the required_type-to-root binding. The helper checks exact Python value types before comparison, recursively preserves dictionary keys and ordered list elements, and compares scalar values without Boolean/number coercion.

I independently exercised the pure JSON-value comparison: a genuine literal copy passes; Boolean-to-integer, Boolean-to-float, canonical natural string-to-number and reversed parameter-list mutations fail. No fabricated proof log or Lean process was used. All literal node decoding, phase-state checks, source inventory, origin/axiom accounting and output behavior remain unchanged.

Source approval applies to the corrected 0714898f reader. The earlier reader must remain historical and must not be used to claim strict descriptor-echo validation. The complete actual Audit still needs original provider/source/compiler/input/output qualification, all twenty full kernel types, exhaustive originating declarations and original-contract review. A successful reader report remains explicitly non-proof acceptance.

