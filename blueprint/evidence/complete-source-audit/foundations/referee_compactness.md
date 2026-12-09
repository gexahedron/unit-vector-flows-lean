# Independent referee of compactness/gluing proposals

Accept with one concrete simplification: omit the two newly proposed Open frame-transition and frame-jet-comparison nodes. Keep a single Open action realizing each same native collar map in its original Sobolev norm/frame.

`NativeEndGluingAcceptance` existentially selects its two frames (`Gluing.lean:48–57`); its module documentation explicitly permits taking them equal. Neither actual milestone consumer (`Milestones.lean:140,251`) fixes a distinct second frame. The chosen correction/source pipeline retains original frozen norms. Set the second frame equal to the original first frame and its trace planes equal as well. Then the transition is identity, the two within derivatives in `frameJetChange` (`Gluing.lean:30`) vanish, and the global two-sided estimate has C=1. These clauses require no independent geometric task. No Green credit is needed: the actual Sobolev realization remains Open, and the identity consequences belong in its evidence/assembly explanation.

The exact patch is recorded in `referee_compactness.json`: omit both added frame nodes and their strip-gluing inputs; sharpen the Sobolev node to one original realization; update collar evidence to remove promises of separate frame actions. Retain the separate collar-parameter/FullConverges equivalence because it is a necessary nontrivial clause (`Gluing.lean:61–63`).

The other focused proposals pass:

- `TrineGluingCompactUniform:55,115` proves exactly the supplied-native-recovery compact-window all-jet claim, including per-window/order thresholds uniform in every packet/recovery and arbitrary cofinal indexing filters. It neither supplies recovery nor applies to ordinary P. `CompactBroken:96` additionally requires literal first-height data and only proves its narrower strip broken relation.
- Pointwise exact recovery does not give a coherent open/injective native collar. The original pre-datum cap is necessary for reusing all-packet phase/index consequences: `NativeGluing:87–100` selects below min(beta,kappa), while `GluingNativeIndex:91–124` requires the same delta<kappa, all-strip regularity and chain additivity. The proposal keeps this same-witness retention/repacking boundary honest.
- `StripSmallEnergy:336` assumes one common boundary J0 and both one-sided data-convergence hypotheses. `SelectedStripComplex:106` applies only to its selectedGeometry family. The actual P application therefore stays Open and retains the r² source-area term.
- `SelectedNonempty:77` already constructs one nonempty finite profile family, strict subsequence and ordered centers together. Removing the separate principal extraction avoids an unnecessary independently chosen witness. Preserve history.
- The marked-disc preglue residual is a necessary independent estimate for this contraction route; two-strip estimates do not prove it.
- The new P physical-equation action is necessary: `SectionRealization` only identifies residuals on its declared core (`Analysis:67`), and native `Strip.equation` is distinct from smoothness/finite energy (`StripCore:64–82`). Keep the exact correction map rather than choosing a replacement native strip.
- The revised no-neck premises and critical scaled-gradient/shell source arrows match `HamiltonianStripNoNeck:55`, `CriticalClassGradient:81` and `CriticalClassShellSource:69`.

Checked current hashes against every sourceBindings entry present at review time; all matched. Existing compact-window evidence remains an aggregate PASS receipt. No new Lean compilation, axiom check, canonical edit or claim of completed native collars was made.
