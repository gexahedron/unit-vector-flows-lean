# Original selected moving completed-zero recovery

Status: complete source draft, uncompiled, excluded from the active manifest.
No native-atlas completion or formal acceptance is claimed.

Source: `NativeRelativeContinuationSectionMovingSelectedRecovery.lean`.
SHA-256: `12c70228569d414dcc9522fdbda2f47dab311a84744f9bd16fa10180cd5db300`.

## Exact statement

In namespace
`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference`, the two
new theorems are

```lean
RetainedMovingSectionCoefficients.core_zero_iff_nativeEquation
RetainedMovingSectionCoefficients.native_of_completed_zero
```

Both retain the same original attachment

```lean
A : RetainedMovingSectionCoefficients hQ W s p b
  Kplus Kminus bplus bminus p₀ u C Ψ L
```

The first derives core-zero equivalence from `A.section_eq`, the same full
G/F native identities and the exact common-tail freeze. It supplies the
generic recovery theorem's core equation without assuming it separately.

The second takes the original outgoing and incoming
`EdgeMemberSpectralRateWeight` certificates at the same `δ`, an arbitrary
completed state `v ∈ C.tube.region`, a parameter
`q ∈ movingNeckNeighborhood p₀.1`, and `Ψ (v,q) = 0`. Its conclusion is

```lean
∃ w : ContinuationStrip
  (translatedData Kplus.family Kminus.family bplus bminus q.1 q.2)
  (lowerTrack G edge hRef Up hUp WB a forward q.1)
  (fun _ ↦ (upperBrane edge hR s).support) input.val output.val,
  w.map = (relativeMovingTube WB forward C.tube p₀.1 q.1).map v
```

Thus the result includes the actual equation, smooth closed strip, both
entire original chord paths, the actual moving lower track, unchanged upper
brane, and finite energy of the literal original density. The physical map
is exactly the map already represented by that zero.

## Discharged inputs

- **Strict positivity of the original weight.** Split the original
  `forward` direction. `Kplus.lower_negative_collar` identifies its
  starting brane with the original outgoing or incoming lower embedding.
  Retype the existing `input.val` as a chord on that identical support,
  preserving all of its path, smoothness and equation fields. The first
  component of `outgoing p b input'` or `incoming p b input'` gives an
  `AdmissibleWeight δ gap`; its first conjunct is `0 < δ`. There is no new
  chord or weight choice. The transient proof retyping changes only the
  lower-membership certificate.
- **Original full end jets.** Apply
  `movingRelativeContinuation_fullEndJets_of_retainedRates` to the same
  outgoing/incoming certificates, families, parameters, original strip
  `u` and original `δ`.
- **Physical smoothness of the completed zero.** Apply the exact
  `A.completed_zero_smooth_closedStrip` theorem with `hδ.le`. There is no
  smooth-core input.
- **Core equation.** Derive it from the same A, using the new first theorem.
- **Whole chord smoothness.** Use the original
  `input.property.2.2.1` and `output.property.2.2.1` directly.
- **Native finite energy.** Supply those inputs to
  `C.native_of_completed_zero` from the separate generic native-recovery
  draft. Its energy proof uses the literal moved physical map's own
  longitudinal L² derivative and exact J bounded-clock equality. The
  moved centre is used only for the already established L² estimate.

No new smoothness, energy, decay, PDE, spectral gap, frame, tube, radius,
background or chart hypothesis is introduced for the desired completed
zero. The original G/F/Ψ/L attachment and the original endpoint certificates
remain the explicit mathematical inputs.

## Remaining scope

The construction-time attachment must still be retained before the active
selected section theorem erases its G/F witnesses. The `.ofCoefficients`
constructor in the regularity draft supplies that attachment by definitional
equalities for the already chosen G/F/Ψ/L. This file does not recover it
from an arbitrary erased outer existential.

All five research modules in this composition need fresh compiler and
exhaustive-audit validation after their dependency cohort is qualified.
Native-to-weighted coverage, the joint local zero homeomorphism, relative
identity-face restriction and any separate index/Fredholm attachment are
not asserted here. The original action remains Open, and peer ownership
of the index adapter is unchanged. No paper mismatch has been found.

## Exact dependency boundary

`moving-selected-recovery-draft-import-review.json` records the complete
source closure using the existing repository import parser. It explicitly
maps the four research predecessors to their saved sources; this does not
make them installed or accepted modules.

The dependency closure has 2489 project modules: 2456 exact source matches
in the qualified inherited cohort, 11 current owned implementation roots,
four uncompiled research predecessors, and 18 base source modules absent
from the selected cohort. There are no inherited source mismatches, missing
project sources or new direct external boundaries.

The 18 absent base modules include the nine regularity prerequisites,
the three centre-L² prerequisites, the five energy prerequisites, and
`NativeSelectedContinuationZeroChartsReconstruction`. Two of the energy
prerequisites (`EmbeddedStripAreaBound` and `NativeStripDensityBound`) were
separately found by build_scout to have exact compatible PR77 receipts and
physical artifacts; absence from the current selected map is not a claim
that no compatible receipt exists elsewhere. All remaining qualifications
must be checked explicitly before any expanded build.
