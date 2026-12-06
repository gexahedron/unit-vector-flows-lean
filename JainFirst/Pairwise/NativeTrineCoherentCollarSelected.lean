module

public import JainFirst.Pairwise.NativeTrineCoherentCollar
public import JainFirst.Pairwise.NativeTrineCoherentContinuity
public import JainFirst.Pairwise.NativeTrineCoherentClass
public import JainFirst.Pairwise.NativeTrineCoherentInjectivity
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseCoherentAdapter

/-!
# Actual coherent local-S collars from one original selection

The continuity, class and neck-injectivity producers discharge every
geometric hypothesis of the collar assembler for the very same `C`.
Only the original local packet, its retained index-cap inequality, and
the original positive weight and rate are supplied. No local fullness,
open image, native recovery, injectivity, or class conclusion is assumed.

The final theorem chooses the positive index cap before the one original
physical sliced-inverse/coherent-family selector. It preserves all of that
selector's outputs, including its middle-gap cap and complete packet, and
attaches the punctured collars to its single coherent correction family.
It does not replace an already chosen datum or decrease a retained weight.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeTrineCoherentCollar

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct
open JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Analysis.NativeCoherentBrokenCollar
open JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Pairwise.NativeBaseStage
open JainFirst.Unconditional.TrineCoherentCorrections

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance trineSelectedCollarExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The native strip in each collar is definitionally the named original
recovery used by the coherent-family producer and all invariant consumers. -/
theorem CollarFamily.nativeStrip_eq_coherentNativeStrip
    {D : StripData trineProductForm} {δ rate : ℝ}
    {A : TrineHeightSourceGluingFiniteFamilyData D δ rate} {hδ : 0 ≤ δ}
    {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
    {C : TrineCoherentCorrectionFamily A hδ Csl} {hδ' : 0 < δ}
    (K : CollarFamily C hδ') (b : TrineHeightBrokenConfigurations D)
    (t : Ioo (0 : ℝ) (1 / K.neck)) :
    K.nativeStrip b t = C.nativeStrip hδ' b
      (reciprocalNeckHomeomorph K.neck_pos t).val
      (K.original_neck_le.trans (reciprocalNeckHomeomorph K.neck_pos t).property.le) := rfl

/-- Every supplied coherent family at the unchanged selected datum has
punctured native collars. The original producers give the literal full-map
continuity, original integral class, and uniform quotient injectivity;
the assembler derives all remaining collar data at one common neck. -/
theorem exists_collarFamily_of_originalLocalPacket
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi) {rate δ : ℝ}
    {F : TrineKleinHilbertHeightFamily ε} {a : HilbertParameters}
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F a)
    (hCap : δ < Classical.choose
      (exists_trineHeight_family_uniform_gluingNativeIndex ε hε hπ))
    {A : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate} {hδ : 0 ≤ δ}
    {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
    (C : TrineCoherentCorrectionFamily A hδ Csl) (hδ' : 0 < δ) (hRate : 0 < rate) :
    Nonempty (CollarFamily C hδ') := by
  letI : Finite (TrineHeightBrokenConfigurations (F.data a)) :=
    finite_brokenConfigurations_of_originalLocalPacket ε hε hπ F a hPacket
  apply exists_collarFamily hε hπ hPacket hCap C hδ' hRate
  · intro b
    exact C.continuous_physicalMap b le_rfl
  · obtain ⟨T, hT, hn, hInj⟩ := C.exists_recoveredQuotient_neck_injective hRate hδ'
    refine ⟨T, ?_⟩
    intro b R S hR hS nR nS hTR hTS hEq
    have hPoint :
        (C.toRegionalFamily hRate).quotient hδ' b R (hT.trans hTR) (hn b R hTR) =
          (C.toRegionalFamily hRate).quotient hδ' b S (hT.trans hTS) (hn b S hTS) := hEq
    exact congrArg Subtype.val (@hInj b ⟨R, hTR⟩ ⟨S, hTS⟩ hPoint)
  · intro b
    exact C.eventually_nativeStrip_polygonClass_eq_add hδ' b

/-- One initial selection, made below the original native-index cap,
constructs the actual coherent local-S family and its punctured collars.
Every output of the original physical selector is retained, and the same
`C` appears in the final collar type. This is a local-S collar theorem;
it makes no assertion about disc collars or a compactified boundary. -/
theorem exists_selectedCoherentTrineCollars
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) {β : ℝ} (hβ : 0 < β) :
    ∃ rate > (0 : ℝ), ∃ (δ : ℝ) (hδ : 0 < δ),
      δ < β ∧ δ < Classical.choose
        (exists_trineHeight_family_uniform_gluingNativeIndex ε hε hπ) ∧
      ∃ κG : ℝ, δ < κG ∧ OriginalTrineMiddleCap ε κG ∧
      ∃ (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters),
      ∃ (A : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate)
        (Φ : ∀ b : TrineHeightBrokenConfigurations (F.data a),
          TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ.le),
        OriginalLocalPacket ε hε hπ rate δ F a ∧
        (∀ b, A.parameter_neck ≤ (Φ b).neck) ∧
        HasUniformOriginalTrinePhysicalSliceInverse A hδ.le Φ ∧
        ∃ C : TrineCoherentCorrectionFamily A hδ.le Φ, Nonempty (CollarFamily C hδ) := by
  let κ := Classical.choose (exists_trineHeight_family_uniform_gluingNativeIndex ε hε hπ)
  have hκ : 0 < κ :=
    (Classical.choose_spec (exists_trineHeight_family_uniform_gluingNativeIndex ε hε hπ)).1
  obtain ⟨rate, hRate, δ, hδ, hSmall, κG, hδG, hMiddle,
      F, a, A, Φ, hPacket, hNeck, hInv, ⟨C⟩⟩ :=
    exists_trineCoherentCorrectionFamily_on_selectedOriginalLocalPacket ε hε hπ
      (lt_min hβ hκ)
  have hCap : δ < κ := hSmall.trans_le (min_le_right _ _)
  refine ⟨rate, hRate, δ, hδ, hSmall.trans_le (min_le_left _ _), hCap,
    κG, hδG, hMiddle, F, a, A, Φ, hPacket, hNeck, hInv, C, ?_⟩
  exact exists_collarFamily_of_originalLocalPacket hε hπ hPacket hCap C hδ hRate

end JainFirst.Pairwise.NativeTrineCoherentCollar
