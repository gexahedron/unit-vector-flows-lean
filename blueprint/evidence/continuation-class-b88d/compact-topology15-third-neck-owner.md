# Compact original neck endpoint simplification

Status: source candidate; fresh compiler acceptance remains pending.

The actual cdd2c1a5e4fac25cbba7b12740566a7185c1bacd run 48856849130/job 150236818559 failed in CompactOriginalNeckReadback at lines 109 and 111. The complete owner block is raw lines 2555–2580; both errors compare an unsimplified Boolean conditional with its Iic 0 or Ici 1 branch. The raw SHA-256 is 9c64d0357c6e25c08b9c571ffae43bd6d852bc7f27005da32622d627f37055a7.

The candidate replaces exactly two occurrences of `simpa only [compactForestSignedEnd]` with `simpa [compactForestSignedEnd]`. It applies the same original `compact_selected_exact_endpoint_ray` theorem at false and true. That theorem's exact pinned source is blob 38de9164210cbfe4055d33684ba247ce3afe2a66; its own proof and consumer show the Boolean endpoint cases. The signed-end definition is blob 4673b8327eb9bf78dd0f2eac5c831f5a085d143c. The identical two-case simplification in MatchedLevelExistence blob ef01c90a601942119df64ef2a2ed84a718234e14 compiled normally in this actual job (raw line 2554).

Old source: 107d46bc5e03bbb8be33b3759b1d90862a646898. Candidate source: 4eea8663a68269b84902c0ed022ec93a9791d1e2. Candidate SHA-256: bb7def5ef345526ffa0874bac18e2e677a625dfbc7f2f0fb254c2e76c3f8057c; UTF-8 bytes 8192.

The inverse replacements recover the entire old source byte for byte. Both complete public theorem headers and positions, all hypotheses and conclusions, imports, original packing clock, full chord maps, axiom-print commands and controls are unchanged. No formalization status is advanced by this source review.
