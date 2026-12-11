# CompactOriginalCompleteLevelReadback — preventive source readiness

**Source-only preventive repair.** No topology failure was emitted and no topology compilation or acceptance is asserted. This candidate applies the observed moving-source failure pattern to the exact corresponding compact proof.

## Source and baseline

- Prepared topology baseline: effective SHA256 `f99549d0b5158d3214ff9baca477a837065307a956dcb57c596ed39ae1207844`, with Clocks `8d81087c4ef2505abb70abc35ea08dd4f99393b0`.
- Module: `JainFirst.Unconditional.ContinuationLevelClass.CompactOriginalCompleteLevelReadback`.
- Old source: `ff1247aa5b125b0f69b5ccef442c147186c7bbc1`, exactly matching the embedded f995 owner source.
- Candidate: `46a50e1c15ca4a20e3529f30b5127a18a5ffe93a`, fetched back exactly.
- Candidate SHA256: `e9038145ddf4d0e6f509403732569064a2fa8bfa01c87a7d8105b13bbac696e5`.
- Source size: 14,782 → 14,999 UTF-8 bytes; 14,436 → 14,639 UTF-16 units; 298 → 303 source lines.
- Exact five-edit, inverse, header/private-declaration and primary report: `bcac47b9b8df91182e75d386ee8aed715fbf0b0b`.

The source-character convention in the existing topology inventory is UTF-16 length. The candidate's value for that field is therefore 14,639, distinct from its 14,999 UTF-8 bytes.

## Exact repair

The first theorem's old lines 97–99 take the TLU field of `((A.native_windows j).refine hσ)` and try to simplify the whole-family argument using `selectedBubbleWindowMap_eq`. That theorem is pointwise in explicit `n,x`. The actual moving-source diagnostic at old lines 130/141 showed precisely the unapplied `selectedBubbleWindowMap` remaining in the TLU type, followed by an unsuccessful attempted reduction through unexposed `compactStripShift`.

The candidate inserts the following proof-local equality before the existing continuity/removal proof:

```lean
  have hWindow (seq : ℕ → ℕ) (center : ℕ → ℝ) :
      selectedBubbleWindowMap u seq center =
        fun n x ↦ stripMap (u (seq n)).map (x+(center n,0)) := by
    funext n x
    exact selectedBubbleWindowMap_eq u seq center n x
```

It replaces the one old TLU simp item `selectedBubbleWindowMap_eq` with `hWindow`. This helper block is byte-identical to the independently paired moving repair `3b376bb4fc005047de0058327c5fc5487f837dff`; it proves equality of the existing original maps and introduces no selected data or assumption.

The other three edits change only `Function.comp_apply` to `Function.comp_def` in the composed-limit simplifications at old lines 150, 153 and 182. They concern the two ordered-center divergence cases and the original root-anchor limit. These terms contain an unapplied composite function under `Tendsto`, exactly the already observed RootCutLevelWindows pattern.

## Actual failure and primary evidence

The matching moving failure is bound by packet `a13f0d6e2877d18acd6de9267cb8582961a3e70d`, ninth source `8bac776966062831ee3ad04f869807f1d99c05c0`, run 48823701584 / job 150119124322, canonical owner block 2506–2559. Raw manifest `ef94f241f85f9b3082a665b6c8ae05cafd8deeb6` has SHA256 `ae246ab618a34ea670c7a7ff6cccf4ffbcdb1758c1d62cb6e3e7730e0924221f`. Its moving repair has owner `3c8ae4043ee326666c13b53c9acaa8f128aa7d21` and root independent review `7dcbd82ee9fa5fa9dd54e560ce99f2528132637e`; that source is executing in the tenth forest run, without a success claim here.

I read the exact compact primary `CompactBubbleAllSiteExtraction`, blob `c4576d7722bea16608b7243b91a9d577f17dbece`, at merged geometry `7aa2fbb3d82d10325d2467e549ef76c6729d3b78`. Its native_windows theorem at lines 113–118 retains the literal original sequence, composed center clock, exact punctures and same limit.

The defining `SelectedWindowsCore` blob `cadf4892e8d33ec0b7a89ae2d625d900623e2c9a` was fetched again at accepted geometry source `fe59918d3a4805eccba235f39e45abbe04c4febf` and matched the previously read content exactly. Lines 41–49 and 123–157 establish the map readback and the entire TLU/refinement interfaces.

The composition evidence is the actual RootCutLevelWindows line-133 failure in packet `97fd7991408899682d2483a3c4a0989012c5926f`. Its precise repair `3b0830d4a0fa221781e4d7af6cc01661650fe80e` built in 21 seconds at ninth raw line 2414. Pinned Lean Core `8e32158627177a2fa009755be2dd46b2e75f5319`, at revision `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, lines 68–70, gives the pointwise and whole-function composition equations by reflexivity.

## Preservation and limits

All five replacements have unique forward occurrences and an exact whole-file inverse. All six complete public headers are unchanged. Their positions are now 74, 133, 177, 207, 240 and 270. All four complete private declarations, including their proofs, are exact; their positions are 59, 65, 121 and 229. This owner has no material definitions. Imports, options, variable blocks, axiom prints and all bytes outside the five proof regions are unchanged. No heartbeat increase or new top-level declaration was introduced.

The same W, actual A, original maps, strict clock, filled levels, exact finite punctures, state/forest, literal root sites, all root cuts and signed seams remain explicit. Neither an analytic input nor a class/certificate premise is added. The continuity and removal identities used to identify the filled maps are unchanged.

CompactOriginalNeckReadback `107d46bc5e03bbb8be33b3759b1d90862a646898` and all other topology sources remain untouched. No inventory, launcher, audit, control, branch/ref, workflow or status was changed. Only this candidate and bounded evidence are published; root owns any separately reviewed inventory layer and checkpoint. Scope remains 15 owners / 45 public declarations / seven material bodies / fourteen named private obligations / sixteen fresh roots, with topology unactivated and the conservation action Open.
