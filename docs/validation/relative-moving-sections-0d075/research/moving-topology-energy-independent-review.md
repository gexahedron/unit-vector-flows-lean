# Independent review of the two remaining-atlas drafts

Both drafts pass a source-level mathematical contract review. Neither has been
compiled, neither belongs to the active eleven-root contribution manifest, and
this review grants no executable or original-action acceptance. The exact
reviewed hashes and public heads are recorded in
`moving-topology-energy-independent-review.json`.

## Joint continuity on the actual compactified strip

`NativeRelativeContinuationSectionMovingTopology.lean` preserves the original
`compactClock`, relative `sectionGaugeClock`, and `sectionGaugePhysicalMap`.
Its auxiliary bounded clock is used only to prove continuity locally around a
fixed finite neck. It does not replace the physical map or choose a new chart,
frame, tube, weight, or endpoint path.

The local presentation is mathematically sufficient at the two compactified
longitudinal endpoints. For a neck near T₀, the existing common-tail theorem
identifies both tails with the same original endpoint clock, namely zero in
the forward orientation and one in the reverse orientation. The continuous
bounded source has endpoint values ±(|T₀| + 3), which lie beyond the common
tail threshold ±(|T₀| + 2). The interior case uses the exact inverse identity
between the finite strip parameter and `stripParameter`; it does not infer
endpoint continuity from smoothness on the open cylinder.

The two-neck result retains the exact clock difference multiplied by the
original transverse taper. The map-valued result uses the same smooth planar
action and evaluation on the existing continuous-map space. The compactified
square is compact and locally compact, so joint evaluation supplies the
needed compact-open continuity. The claim is continuity at every finite
neck, including negative necks in the smooth extension. It does not assert
continuity at an infinite neck or one global bounded clock for all necks.

## Finite energy with J alone evaluated at a bounded source

`NativeRelativeContinuationSectionMovingEnergy.lean` addresses the previously
identified mismatch in the existing energy theorem's fixed `Iic 0` and
`Ici 1` hypotheses. The new generic hypothesis is the exact equality of J at
the original longitude and at `continuationBoundedLength 1`. This is used
only to bound the original almost-complex endomorphism on a compact set. The
Hamiltonian, equation, physical map, energy density, and longitudinal
derivative remain unchanged.

I independently compared the new density estimate with the existing proof in
`NativeSelectedContinuationZeroChartsEnergy.lean`. After replacing only the
old `hSame` fixed-tail case split with the new J-cap identity, the remaining
proof is identical modulo whitespace. The integrability proof is likewise
identical modulo whitespace after changing the supplier's name and replacing
the two tail arguments with the J-cap argument. The compactness used here is
the compact image of the given continuous map on the compactified square;
it is not an assumption that the entire target is compact.

The literal translated datum has the autonomous original J at every
longitude, as recorded by `translatedData_sameComplexStructure` and
`data_structure`. Hence its wrapper proves the J-cap identity for all finite
necks and both original relative Hilbert parameters. It does not need a
Hamiltonian tail at either fixed cut and does not move the source of the PDE.

The conclusion remains conditional on smoothness, the actual equation, and
L² control of the same map's actual ambient longitudinal derivative. These
premises must later be discharged for the completed zero under consideration.
In particular, the argument does not claim that a relatively gauged centre
solves the original continuation equation. Its longitudinal L² estimate still
needs the separate compact-support comparison identified in the atlas
handoff. The energy constant may depend on the fixed datum and compact image;
no uniform parameter-family estimate is asserted.

## Conditions for later adoption

Both new modules require fresh strict compilation and exhaustive origin
audits of their seven public heads and the private bounded-clock helper.
The energy draft has five project dependencies outside the currently
qualified inherited cohort; their exact source, recipe and artifact inputs
must be qualified, or they must be built freshly. The topology draft's sole
direct import is the already qualified MovingReadout module. Source reuse
does not waive these executable requirements.

These adapters would remove two explicit obstacles in the existing roadmap.
They do not provide the remaining same-tube completed-zero regularity,
G/F provenance, native inverse and coverage, or same-frame Fredholm
certificate. No manuscript error is established. The original
`continuation-analysis--parameter-sections` action remains Open.
