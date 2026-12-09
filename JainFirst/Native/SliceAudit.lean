module

public import JainFirst.Native.SliceCornerBubbles

/-!
# Partial SLICE2 verification and remaining obligations

The declarations audited below close the native corner and disc-bubble sector.
They do not define the strip differential or prove its scalar-square identity.
In particular, a finite evaluation fibre does not supply a regular Sobolev
operator, a compactified one-dimensional strip space, or a gluing collar.

No conditional theorem with an open analytic antecedent is introduced by these
modules. The following six work packages remain for the requested slice; they
are not a kernel-visible count of antecedents of a scalar-square theorem,
because that theorem has not been constructed.

* Native strip index, Sobolev/Fredholm realization, and simultaneous regularity
  in the relevant indices for one admissible datum: 2500--5000 new Lean lines.
* Finite index-one translation quotients, class-refined weights, and the actual
  differential on the four chords: 700--1800 lines after regularity/compactness.
* Stable index-two strip compactification with energy and class conservation,
  index balance, and exhaustive boundary identification: 3000--6500 lines.
* Broken-strip gluing with parameter recovery, translation-gauge separation,
  and uniqueness of its collar: 2000--4500 lines after regularity.
* Constant-strip plus disc gluing on both boundary labels, including native
  disc/evaluation regularity and inverse gluing: 2500--5500 lines.
* Finite boundary parity, multiplicative weights on the actual glued classes,
  and the scalar-square conclusion: 300--900 lines after the preceding work.

The total 11000--24200-line range is an uncalibrated estimate, not a measurement
of a completed slice. The measured completed sector is the new source listed
in the accompanying check log. Existing `SliceGeometry.lean` was not changed;
it fails its direct check and is not imported by this audit.

`StripCompactnessGeometric` expressly does not construct stable buildings or
low-index compactness. `StripCompactnessIndex.index_two_components` is integer
arithmetic conditional on component lower bounds and an index balance.
`StripGluingLocal.IsSequentialTwoLevelGluingChart` is a proposition rather than
an existence theorem. `bijOn_of_slice_coordinates` still takes reconstruction
and gauge separation as premises. Those statements cannot close the remaining
packages merely by specializing their index types to one vertex.

The unchanged catalogue reports 41 open / 78 cards in
`interface_cards_v5_1.json` via `python3 prove2me/open_count.py`. That is a
catalogue status, not a kernel dependency count for SLICE2.

Each command below prints an exact exported signature and its axiom set.
-/

#check @JainFirst.Native.Slice.Block.productStructure_apply
#print axioms JainFirst.Native.Slice.Block.productStructure_apply

#check @JainFirst.Native.Slice.Block.productStructure_compatible
#print axioms JainFirst.Native.Slice.Block.productStructure_compatible

#check @JainFirst.Native.Slice.Block.stripData
#print axioms JainFirst.Native.Slice.Block.stripData

#check @JainFirst.Native.Slice.Block.stripData_hamiltonian
#print axioms JainFirst.Native.Slice.Block.stripData_hamiltonian

#check @JainFirst.Native.Slice.Block.stripData_complexStructure
#print axioms JainFirst.Native.Slice.Block.stripData_complexStructure

#check @JainFirst.Native.Slice.Block.Corner
#print axioms JainFirst.Native.Slice.Block.Corner

#check @JainFirst.Native.Slice.Block.Chord
#print axioms JainFirst.Native.Slice.Block.Chord

#check @JainFirst.Native.Slice.Block.cornerChord
#print axioms JainFirst.Native.Slice.Block.cornerChord

#check @JainFirst.Native.Slice.Block.cornerChordEquiv
#print axioms JainFirst.Native.Slice.Block.cornerChordEquiv

#check @JainFirst.Native.Slice.Block.chord_eq_vertexPoint
#print axioms JainFirst.Native.Slice.Block.chord_eq_vertexPoint

#check @JainFirst.Native.Slice.Block.card_chord
#print axioms JainFirst.Native.Slice.Block.card_chord

#check @JainFirst.Native.Slice.Block.finite_chord
#print axioms JainFirst.Native.Slice.Block.finite_chord

#check @JainFirst.Native.Slice.Block.corner_transverse
#print axioms JainFirst.Native.Slice.Block.corner_transverse

#check @JainFirst.Native.Slice.Block.constantStrip
#print axioms JainFirst.Native.Slice.Block.constantStrip

#check @JainFirst.Native.Slice.Block.constantStrip_energy
#print axioms JainFirst.Native.Slice.Block.constantStrip_energy

#check @JainFirst.Native.Slice.Block.constantStrip_not_nonstationary
#print axioms JainFirst.Native.Slice.Block.constantStrip_not_nonstationary

#check @JainFirst.Native.Slice.Block.stationary_strip_map
#print axioms JainFirst.Native.Slice.Block.stationary_strip_map

#check @JainFirst.Native.Slice.Block.stationary_strip_endpoints
#print axioms JainFirst.Native.Slice.Block.stationary_strip_endpoints

#check @JainFirst.Native.Slice.Block.zeroEnergy_strip_map
#print axioms JainFirst.Native.Slice.Block.zeroEnergy_strip_map

#check @JainFirst.Native.Slice.Block.stationary_strip_unique
#print axioms JainFirst.Native.Slice.Block.stationary_strip_unique

#check @JainFirst.Native.Slice.Block.nonstationary_strip_energy_pos
#print axioms JainFirst.Native.Slice.Block.nonstationary_strip_energy_pos

#check @JainFirst.Native.Slice.Block.nonempty_triangleClassFiber
#print axioms JainFirst.Native.Slice.Block.nonempty_triangleClassFiber

#check @JainFirst.Native.Slice.Block.subsingleton_triangleClassFiber
#print axioms JainFirst.Native.Slice.Block.subsingleton_triangleClassFiber

#check @JainFirst.Native.Slice.Block.card_triangleClassFiber
#print axioms JainFirst.Native.Slice.Block.card_triangleClassFiber

#check @JainFirst.Native.Slice.Block.card_triangleMaslovTwoFiber
#print axioms JainFirst.Native.Slice.Block.card_triangleMaslovTwoFiber

#check @JainFirst.Native.Slice.Block.triangleClass_count
#print axioms JainFirst.Native.Slice.Block.triangleClass_count

#check @JainFirst.Native.Slice.Block.Torus.maslov
#print axioms JainFirst.Native.Slice.Block.Torus.maslov

#check @JainFirst.Native.Slice.Block.Torus.hemisphere
#print axioms JainFirst.Native.Slice.Block.Torus.hemisphere

#check @JainFirst.Native.Slice.Block.Torus.evaluationEquiv
#print axioms JainFirst.Native.Slice.Block.Torus.evaluationEquiv

#check @JainFirst.Native.Slice.Block.Torus.evaluationEquiv_class
#print axioms JainFirst.Native.Slice.Block.Torus.evaluationEquiv_class

#check @JainFirst.Native.Slice.Block.Torus.finite_evaluationFiber
#print axioms JainFirst.Native.Slice.Block.Torus.finite_evaluationFiber

#check @JainFirst.Native.Slice.Block.Torus.card_evaluationFiber
#print axioms JainFirst.Native.Slice.Block.Torus.card_evaluationFiber

#check @JainFirst.Native.Slice.Block.Torus.card_classFiber
#print axioms JainFirst.Native.Slice.Block.Torus.card_classFiber

#check @JainFirst.Native.Slice.Block.Torus.potential_eq_sum
#print axioms JainFirst.Native.Slice.Block.Torus.potential_eq_sum

#check @JainFirst.Native.Slice.Block.Torus.movedPoint
#print axioms JainFirst.Native.Slice.Block.Torus.movedPoint

#check @JainFirst.Native.Slice.Block.Torus.rotatedEvaluationEquiv
#print axioms JainFirst.Native.Slice.Block.Torus.rotatedEvaluationEquiv

#check @JainFirst.Native.Slice.Block.Torus.rotatedEvaluationEquiv_class
#print axioms JainFirst.Native.Slice.Block.Torus.rotatedEvaluationEquiv_class

#check @JainFirst.Native.Slice.Block.Torus.finite_rotatedEvaluationFiber
#print axioms JainFirst.Native.Slice.Block.Torus.finite_rotatedEvaluationFiber

#check @JainFirst.Native.Slice.Block.Torus.card_rotatedEvaluationFiber
#print axioms JainFirst.Native.Slice.Block.Torus.card_rotatedEvaluationFiber

#check @JainFirst.Native.Slice.Block.Torus.rotatedPotential_eq_sum
#print axioms JainFirst.Native.Slice.Block.Torus.rotatedPotential_eq_sum

#check @JainFirst.Native.Slice.Block.Torus.vertexRotations
#print axioms JainFirst.Native.Slice.Block.Torus.vertexRotations

#check @JainFirst.Native.Slice.Block.Torus.movedSupport_vertexRotations
#print axioms JainFirst.Native.Slice.Block.Torus.movedSupport_vertexRotations

#check @JainFirst.Native.Slice.Block.Torus.universalHemisphere
#print axioms JainFirst.Native.Slice.Block.Torus.universalHemisphere

#check @JainFirst.Native.Slice.Block.Torus.normalizedCharacter
#print axioms JainFirst.Native.Slice.Block.Torus.normalizedCharacter

#check @JainFirst.Native.Slice.Block.Torus.normalizedCharacter_add
#print axioms JainFirst.Native.Slice.Block.Torus.normalizedCharacter_add

#check @JainFirst.Native.Slice.Block.Torus.normalizedCharacter_zero
#print axioms JainFirst.Native.Slice.Block.Torus.normalizedCharacter_zero

#check @JainFirst.Native.Slice.Block.Torus.normalizedCharacter_hemisphere
#print axioms JainFirst.Native.Slice.Block.Torus.normalizedCharacter_hemisphere

#check @JainFirst.Native.Slice.Block.Torus.universalBubbleCount
#print axioms JainFirst.Native.Slice.Block.Torus.universalBubbleCount

#check @JainFirst.Native.Slice.Block.Torus.universalBubbleCount_eq_laurentPotential
#print axioms JainFirst.Native.Slice.Block.Torus.universalBubbleCount_eq_laurentPotential

#check @JainFirst.Native.Slice.Block.Torus.rotatedNormalizedCharacter
#print axioms JainFirst.Native.Slice.Block.Torus.rotatedNormalizedCharacter

#check @JainFirst.Native.Slice.Block.Torus.rotatedUniversalBubbleCount
#print axioms JainFirst.Native.Slice.Block.Torus.rotatedUniversalBubbleCount

#check @JainFirst.Native.Slice.Block.Torus.rotatedUniversalBubbleCount_eq_laurentPotential
#print axioms JainFirst.Native.Slice.Block.Torus.rotatedUniversalBubbleCount_eq_laurentPotential

#check @JainFirst.Native.Slice.Block.cornerTriangle
#print axioms JainFirst.Native.Slice.Block.cornerTriangle

#check @JainFirst.Native.Slice.Block.cornerTorusBasePoint
#print axioms JainFirst.Native.Slice.Block.cornerTorusBasePoint

#check @JainFirst.Native.Slice.Block.moved_cornerTorusBasePoint
#print axioms JainFirst.Native.Slice.Block.moved_cornerTorusBasePoint

#check @JainFirst.Native.Slice.Block.LowerCornerFiber
#print axioms JainFirst.Native.Slice.Block.LowerCornerFiber

#check @JainFirst.Native.Slice.Block.UpperCornerFiber
#print axioms JainFirst.Native.Slice.Block.UpperCornerFiber

#check @JainFirst.Native.Slice.Block.CornerBubbleFiber
#print axioms JainFirst.Native.Slice.Block.CornerBubbleFiber

#check @JainFirst.Native.Slice.Block.card_cornerBubbleFibers
#print axioms JainFirst.Native.Slice.Block.card_cornerBubbleFibers

#check @JainFirst.Native.Slice.Block.lowerCornerCoefficient_eq_potential
#print axioms JainFirst.Native.Slice.Block.lowerCornerCoefficient_eq_potential

#check @JainFirst.Native.Slice.Block.upperCornerCoefficient_eq_zero
#print axioms JainFirst.Native.Slice.Block.upperCornerCoefficient_eq_zero
