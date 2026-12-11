# OriginalCompleteLevelReadback — bounded tenth-run source repair

Status: source-only candidate. Independent pairing and a subsequent normal/fresh compiler execution remain separate.

## Exact execution and candidate

The complete ninth-run owner packet is `a13f0d6e2877d18acd6de9267cb8582961a3e70d`, for source `8bac776966062831ee3ad04f869807f1d99c05c0`, run `48823701584`, job `150119124322`, attempt 1. I read the entire owner block at canonical raw lines 2506–2559 and the entire executed source. The canonical raw is bound by manifest `ef94f241f85f9b3082a665b6c8ae05cafd8deeb6` and execution receipt `9881de6ba1b020f56d76395a5d91fdb6fb176c0f`; its SHA256 is `ae246ab618a34ea670c7a7ff6cccf4ffbcdb1758c1d62cb6e3e7730e0924221f` (420,552 UTF-8 bytes). No strict/audit phase was reached.

- Module: `JainFirst.Unconditional.ContinuationLevelClass.OriginalCompleteLevelReadback`.
- Executed blob: `0444eb3b49904e14ecb24a550401fd608b753935`.
- Candidate blob: `3b376bb4fc005047de0058327c5fc5487f837dff`, fetched back exactly.
- Candidate SHA256: `15c10e084919b9e9be7e24fab44af821a08a0fc6aa4bcc6ad56ba8d0f51df13c`.
- Source size: 17,607 → 17,866 UTF-8 bytes; 340 → 345 source lines.
- Reproducible exact-edit, hash, declaration and primary report: `64e3799ea6f4aeb62129ec771a14da5da006e646`.

## Actual diagnostics and their repair

The errors at old lines 130 and 141 show the entire TLU family still headed by the unapplied `selectedBubbleWindowMap`. The existing `selectedBubbleWindowMap_eq` rewrites a value at explicit `n,x`, so merely listing that pointwise theorem in `simpa only` does not expose the whole function. The log also reports that the attempted definitional reduction crosses unexposed `compactStripShift`.

The candidate adds one **proof-local** equality `hWindow` between `selectedBubbleWindowMap u seq center` and the literal translated original map function. It proves this by `funext n x` and exactly `selectedBubbleWindowMap_eq u seq center n x`. The two existing simplification lists then use that equality. This uses the already proved readback and does not unfold or alter the private shift implementation.

I read the defining source `SelectedWindowsCore.lean`, blob `cadf4892e8d33ec0b7a89ae2d625d900623e2c9a` at the executed commit: lines 41–49 give the map and exact pointwise theorem; lines 123–157 give the TLU field and refinement `(σ ∘ τ, a ∘ τ)`. I also read the actual central/signed window projections in `CylindricalBubbleAllSiteReadout`, blob `0152bf08546883f2e25340b2e4e59c52f2a69c0a`.

At old line 147 the emitted stale `edge✝` comes from `{lo hi : Set Target}` after section variables were rebound. The candidate expands only that binder to `Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))`. This is the literal expansion of the existing `RD` and `Target` aliases with the current parameter. The six public theorem headers remain byte-identical; the surrounding variable-binder source change is explicitly recorded rather than hidden.

## Three bounded downstream normalization changes

At old lines 191, 194 and 223, the proof terms are composed `Tendsto` statements passed as unapplied functions to the filter. The candidate changes only `Function.comp_apply` to `Function.comp_def` in those three existing lists. The current `site_premises` declaration in `CylindricalBubbleAllSitePacking` (`6f710588d9bb39b610dcbcbeba871fa68eed4cd9`) and `NativeAffineRootAnchor` in `FrozenPayloadAnchoredMaximalGeometry` (`49cbb287acf959d7723d7c7dce930cd62330900e`) show the exact ordered-center and anchor functions being composed.

The pinned Lean Core blob `8e32158627177a2fa009755be2dd46b2e75f5319`, `src/Init/Core.lean` at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, distinguishes the pointwise equation at line 68 from the whole-function equation at line 70; both are proved by reflexivity.

These are preventive copies of the actual RootCutLevelWindows line-133 failure in packet `97fd7991408899682d2483a3c4a0989012c5926f`. Its exact same normalization repair `3b0830d4a0fa221781e4d7af6cc01661650fe80e` is now recorded Built (21s) at ninth raw line 2414. The three later CompleteLevel locations were blocked by the variable-binder error; I do not claim that the compiler emitted errors at those locations.

## Preservation and limits

The machine report checks all seven replacement regions for unique forward application and exact reverse recovery of the complete old file. All six complete I9 public header strings and hashes are identical; the first declaration stays at line 115, and the remaining five move by five lines. All four private theorem regions are unchanged. This owner has no material definitions. Imports, options, all six axiom-print commands, and every other source byte are unchanged outside those seven regions. No heartbeat setting was increased.

The original maps, supplied strict clock, central and signed filled levels, exact puncture sets, actual packing/forest, literal payload root indices and anchors, all final root cuts and rectangle seams are retained. No convergence, no-puncture, small-image, no-atom or class premise is introduced. The only additional local equality is proved from the existing pointwise identity.

No branch, workflow, audit, manifest, proof control, inventory or action status was changed. This receipt establishes the bounded source delta and its intended meaning; compiler acceptance remains pending.
