module

public import JainFirst.Unconditional.CollarValueUniqueness.Trine
public import JainFirst.Unconditional.Gluing.SliceCoverage

/-!
# Audit of the value-uniqueness lane, local-S family (agent T)

Every public declaration of `JainFirst/Unconditional/CollarValueUniqueness/TrineSupport.lean` and
`JainFirst/Unconditional/CollarValueUniqueness/Trine.lean` (including the auto-generated auxiliary proofs of
the definitions and the two file-local instances, listed from the environment) depends only on the standard
axioms `propext`, `Classical.choice`, `Quot.sound` (enforced by `#guard_msgs`).

The `example`s show the consumer fit: the value-uniqueness statement of the retained family is fed verbatim to
the hypothesis `huniq` of the published coverage reduction
`JainFirst.Unconditional.Gluing.stripCover_of_sliceCloseness`, whose remaining inputs (`hslice`, the sliced
physical closeness `SliceCloseness`) stay hypotheses of the example: they are not proved here.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.CollarValueUniqueness.TrineAudit

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.StripGluing JainFirst.Pairwise.TrineAmbient
  JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices JainFirst.Unconditional.TrineCoherentCorrections
  JainFirst.Pairwise.NativeBaseStage JainFirst.Unconditional.CollarValueUniqueness.Trine

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Y" => StripLp (E := TrineArcFibre) 4

attribute [local instance] JainFirst.Unconditional.CollarValueUniqueness.Trine.instFactLeENNRealOfNat_jainFirst_1

section Consumer

variable {D : StripData trineProductForm} {δ rate : ℝ}
  {A : TrineHeightSourceGluingFiniteFamilyData D δ rate} {hδ : 0 ≤ δ}
  {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}

/-- **Consumer fit (rate form).** For member `b`, with `ν₀` and `R₀ = N` of `exists_stripCover_uniqueness`,
any total families `T`, `sec`, `Q`, `sol` agreeing past `N` with the retained tube, the original offset
section, the family's right inverse and its correction, together with the two remaining inputs of the
coverage reduction (`hslice` and `SliceCloseness`, NOT proved here), give strip coverage. -/
example (C : TrineCoherentCorrectionFamily A hδ Csl) (hrate : 0 < rate)
    (b : TrineHeightBrokenConfigurations D) :
    ∃ ν₀ > (0 : ℝ), ∃ N : ℝ, C.neck ≤ N ∧
      ∀ (T : ∀ R : ℝ, SpatialStripTube I₃ (M := TrineProduct) δ (memberPlanes A b R))
        (sec : ∀ R : ℝ, StripW1p δ (memberPlanes A b R) 4 → Y)
        (Q : ∀ R : ℝ, Y →L[ℝ] StripW1p δ (memberPlanes A b R) 4)
        (sol : ∀ R : ℝ, StripW1p δ (memberPlanes A b R) 4)
        (sl : ∀ R : ℝ, StripW1p δ (memberPlanes A b R) 4 →L[ℝ] (Fin 2 → ℝ))
        {input middle output : HamiltonianChord D globalTrine globalEquators}
        (u : Strip D middle output) (v : Strip D input middle),
        (∀ (R : ℝ) (h : C.neck ≤ R), N < R →
          T R = (originalPacket A b R (C.original_neck_le.trans h)).tube ∧
          sec R = offsetSection (A.branches b).inverse
            (originalPacket A b R (C.original_neck_le.trans h))
            (originalOffset A b R (C.original_neck_le.trans h)) ∧
          Q R = C.right_inverse b R h ∧ sol R = C.correction b R h) →
        (∀ R, N < R → ∀ x, sl R x = 0 → x ∈ (Q R).range) →
        JainFirst.Unconditional.Gluing.SliceCloseness D T sec sl u v →
        ∀ w : ℕ → Strip D input output,
          JainFirst.Unconditional.Gluing.StripBrokenConverges D w u v → ∀ R₁ : ℝ,
            ∀ᶠ m in atTop, ∃ R, N < R ∧ R₁ < R ∧ ∃ a : ℝ, ∀ z ∈ closedStrip,
              stripMap ((T R).map (sol R)) z = stripMap (w m).map (z + (a, 0)) :=
  (exists_stripCover_uniqueness C hrate b).elim fun ν₀ hν ↦ hν.2.elim fun N hN ↦
    ⟨ν₀, hν.1, N, hN.1, fun T sec Q sol _ _ _ _ _ _ hagree hslice hclose ↦
      JainFirst.Unconditional.Gluing.stripCover_of_sliceCloseness D hν.1 hslice
        (hN.2 T sec Q sol hagree) hclose⟩

end Consumer

/-- **Consumer fit at the selected datum.** The same, with one `ν₀` and one `N` for every member, and no
hypothesis on the family beyond its own data (the rate, the height datum and finiteness are not assumed). -/
example (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) {rate δ : ℝ}
    (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters)
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F a)
    {A : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate} {hδ : 0 ≤ δ}
    {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
    (C : TrineCoherentCorrectionFamily A hδ Csl) :
    ∃ ν₀ > (0 : ℝ), ∃ N : ℝ, C.neck ≤ N ∧ ∀ b : TrineHeightBrokenConfigurations (F.data a),
      ∀ (T : ∀ R : ℝ, SpatialStripTube I₃ (M := TrineProduct) δ (memberPlanes A b R))
        (sec : ∀ R : ℝ, StripW1p δ (memberPlanes A b R) 4 → Y)
        (Q : ∀ R : ℝ, Y →L[ℝ] StripW1p δ (memberPlanes A b R) 4)
        (sol : ∀ R : ℝ, StripW1p δ (memberPlanes A b R) 4)
        (sl : ∀ R : ℝ, StripW1p δ (memberPlanes A b R) 4 →L[ℝ] (Fin 2 → ℝ))
        {input middle output : HamiltonianChord (F.data a) globalTrine globalEquators}
        (u : Strip (F.data a) middle output) (v : Strip (F.data a) input middle),
        (∀ (R : ℝ) (h : C.neck ≤ R), N < R →
          T R = (originalPacket A b R (C.original_neck_le.trans h)).tube ∧
          sec R = offsetSection (A.branches b).inverse
            (originalPacket A b R (C.original_neck_le.trans h))
            (originalOffset A b R (C.original_neck_le.trans h)) ∧
          Q R = C.right_inverse b R h ∧ sol R = C.correction b R h) →
        (∀ R, N < R → ∀ x, sl R x = 0 → x ∈ (Q R).range) →
        JainFirst.Unconditional.Gluing.SliceCloseness (F.data a) T sec sl u v →
        ∀ w : ℕ → Strip (F.data a) input output,
          JainFirst.Unconditional.Gluing.StripBrokenConverges (F.data a) w u v → ∀ R₁ : ℝ,
            ∀ᶠ m in atTop, ∃ R, N < R ∧ R₁ < R ∧ ∃ t : ℝ, ∀ z ∈ closedStrip,
              stripMap ((T R).map (sol R)) z = stripMap (w m).map (z + (t, 0)) :=
  (exists_stripCover_uniqueness_of_originalLocalPacket ε hε hπ F a hPacket C).elim fun ν₀ hν ↦
    hν.2.elim fun N hN ↦ ⟨ν₀, hν.1, N, hN.1, fun b T sec Q sol _ _ _ _ _ _ hagree hslice hclose ↦
      JainFirst.Unconditional.Gluing.stripCover_of_sliceCloseness (F.data a) hν.1 hslice
        (hN.2 b T sec Q sol hagree) hclose⟩

/-! ## Axioms -/

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.eq_of_spatialOffsetSection_zero_of_value_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.eq_of_spatialOffsetSection_zero_of_value_le

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.eventually_defect_le_of_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.eventually_defect_le_of_height

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.eventually_defect_le_of_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.eventually_defect_le_of_rate

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.exists_originalOffset_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.exists_originalOffset_decay

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.fibreLipschitz_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.fibreLipschitz_packet

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.instFactLeENNRealOfNat_jainFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.instFactLeENNRealOfNat_jainFirst

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.instProperSpaceTrineGluingWholeFeatures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.instProperSpaceTrineGluingWholeFeatures

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.lipschitzConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.lipschitzConstant

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.lipschitzConstant._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
set_option linter.auxLemma false in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.lipschitzConstant._proof_1

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.lipschitzConstant_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.lipschitzConstant_nonneg

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.norm_remainder_spatialOffsetSection_le_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.norm_remainder_spatialOffsetSection_le_value

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.valueUnique_of_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.valueUnique_of_defect

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.exists_lipschitzConstant_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.exists_lipschitzConstant_le

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.exists_neck_of_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.exists_neck_of_height

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.exists_neck_of_height_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.exists_neck_of_height_uniform

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.exists_neck_of_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.exists_neck_of_rate

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.exists_sliceValueUniqueness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.exists_sliceValueUniqueness

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.exists_sliceValueUniqueness_of_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.exists_sliceValueUniqueness_of_height

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.exists_sliceValueUniqueness_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.exists_sliceValueUniqueness_uniform

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.exists_sliceValueUniqueness_uniform_of_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.exists_sliceValueUniqueness_uniform_of_height

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.exists_sliceValueUniqueness_uniform_of_originalLocalPacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.exists_sliceValueUniqueness_uniform_of_originalLocalPacket

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.exists_stripCover_uniqueness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.exists_stripCover_uniqueness

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.exists_stripCover_uniqueness_of_originalLocalPacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.exists_stripCover_uniqueness_of_originalLocalPacket

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.exists_valueUniqueness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.exists_valueUniqueness

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.exists_valueUniqueness_of_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.exists_valueUniqueness_of_height

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.exists_valueUniqueness_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.exists_valueUniqueness_uniform

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.exists_valueUniqueness_uniform_of_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.exists_valueUniqueness_uniform_of_height

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.exists_valueUniqueness_uniform_of_originalLocalPacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.exists_valueUniqueness_uniform_of_originalLocalPacket

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.instFactLeENNRealOfNat_jainFirst_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.instFactLeENNRealOfNat_jainFirst_1

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.memberPlanes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.memberPlanes

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.memberPlanes._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
set_option linter.auxLemma false in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.memberPlanes._proof_1

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.memberPlanes._proof_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
set_option linter.auxLemma false in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.memberPlanes._proof_2

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.memberPlanes._proof_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
set_option linter.auxLemma false in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.memberPlanes._proof_3

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.memberPlanes._proof_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
set_option linter.auxLemma false in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.memberPlanes._proof_4

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.memberPlanes._proof_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
set_option linter.auxLemma false in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.memberPlanes._proof_5

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.memberPlanes._proof_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
set_option linter.auxLemma false in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.memberPlanes._proof_6

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.mul_le_one_of_le_tolerance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.mul_le_one_of_le_tolerance

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.stripCover_uniqueness_of_valueUniqueness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.stripCover_uniqueness_of_valueUniqueness

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.tolerance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.tolerance

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.tolerance._proof_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
set_option linter.auxLemma false in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.tolerance._proof_1

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.tolerance._proof_2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
set_option linter.auxLemma false in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.tolerance._proof_2

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.tolerance_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.tolerance_pos

/-- info: 'JainFirst.Unconditional.CollarValueUniqueness.Trine.valueUnique_of_neck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CollarValueUniqueness.Trine.valueUnique_of_neck

end JainFirst.Unconditional.CollarValueUniqueness.TrineAudit
