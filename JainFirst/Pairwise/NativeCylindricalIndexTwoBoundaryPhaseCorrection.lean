module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryNonlinearBounds
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryPhaseSliceNewton
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryRetainedEquation
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryGrowingJetsSelected
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySelectedEquation
import all JainFirst.NativeInterface.V2.Analysis
import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions
public import JainFirst.Pairwise.CobordismFixedBoundaryTranslation
public import JainFirst.StripGluingNewton
public import JainFirst.Native.StripAnalysis.StripDirectionalRetainedIndex

/-! The two physical cylindrical phases read the actual original
translation directions and the true same-weight preglue. Quantitative
phase columns and a two-dimensional centre kernel give the fixed-weight
phase-restricted inverse, and Newton then uses the actual quadratic
remainder and nonzero offset in that very section. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Module Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2 JainFirst.StripGluing
open JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices PhaseObservations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "ds" => ((1,0) : Point)
local instance phaseCorrectionFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section DirectionalTranslation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local notation "Dom" => (StripW1p δ planes 4)
local notation "Symbol" => (Lp (E × E × E →L[ℝ] E) ∞ ν)

/-- Transport the literal selected component translation into the
original directional model used by the gluing patch. This gives
the correctly signed exponential in the physical value slot and a
nonzero kernel vector, not a directional Fredholm claim. -/
theorem exists_cylindrical_directionalOrbit_of_weighted
    (N : Symbol) (hA : ∀ᵐ z ∂ν, ∀ x : E, N z (0,x,0) = x)
    (v : Dom) (hv : v ≠ 0) (hKer : stripJetOperator δ planes 4 N v = 0)
    (ξ : Point → E) (hξ : (v.val : Point → E × E × E) =ᵐ[ν] stripJet δ ξ)
    (a : ℝ) (ha : |a| ≤ δ) :
    ∃ o : StripW1p 0 planes 4, o ≠ 0 ∧
      stripJetOperator 0 planes 4 (stripDirectionalSymbol N a) o = 0 ∧
      ((fun z ↦ (o.val z).1) =ᵐ[ν] fun z ↦ Real.exp (a*z.1) • ξ z) ∧
      ‖o‖ ≤ (1+|a|)*‖v‖ := by
  have ha' : |a| ≤ δ-0 := by simpa only [sub_zero] using ha
  let Q := stripDirectionalSource δ 0 a ha' planes 4
  let o := Q v
  have hNe : o ≠ 0 := by
    intro hz
    exact hv (stripDirectionalSource_injective δ 0 a ha' planes 4 (hz.trans (map_zero Q).symm))
  have hO : stripJetOperator 0 planes 4 (stripDirectionalSymbol N a) o = 0 := by
    have h := DFunLike.congr_fun (stripJetOperator_directional δ 0 a ha' planes 4 N hA) v
    change stripJetOperator 0 planes 4 (stripDirectionalSymbol N a) o =
      stripDirectionalTarget (E := E) δ 0 a ha' 4 (stripJetOperator δ planes 4 N v) at h
    simpa only [hKer,map_zero] using h
  refine ⟨o,hNe,hO,?_,(Q.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_stripDirectionalSource_le δ 0 a ha' planes 4) (norm_nonneg _))⟩
  filter_upwards [stripDirectionalSource_ae δ 0 a ha' planes 4 v,hξ] with z hq hf
  have h0 := congrArg (fun p : E × E × E ↦ p.1) hq
  have h1 := congrArg (fun p : E × E × E ↦ p.1) hf
  change (o.val z).1 = stripDirectionalRatio δ 0 a z • (v.val z).1 at h0
  change (v.val z).1 = Real.exp (δ*|z.1|) • ξ z at h1
  have hExponent : a*z.1 + (0-δ)*|z.1| + δ*|z.1| = a*z.1 := by ring
  rw [h0,h1,smul_smul,stripDirectionalRatio,← Real.exp_add,hExponent]

/-- The selected one-dimensional component translation kernel stays
one-dimensional under the directional gauges at the same retained δ.
The analytic directional Fredholm and onto facts are provided by the
original same-cap family, not inferred from the nonzero orbit. -/
theorem cylindrical_directional_kernel_finrank_one
    (N : Symbol) (hδ : 0 ≤ δ) (hA : ∀ᵐ z ∂ν, ∀ x : E, N z (0,x,0) = x)
    [FiniteDimensional ℝ E] [CompleteSpace E]
    (hDir : ∀ a : ℝ, |a| ≤ δ →
      (stripJetOperator 0 planes 4 (stripDirectionalSymbol N a)).IsFredholm ∧
      ∃ I : StripLp (E := E) 4 →L[ℝ] StripW1p 0 planes 4,
        (stripJetOperator 0 planes 4 (stripDirectionalSymbol N a)).comp I = ContinuousLinearMap.id ℝ _)
    (hIndex : (stripJetOperator δ planes 4 N).index = 1)
    (a : ℝ) (ha : |a| ≤ δ) :
    FiniteDimensional ℝ (stripJetOperator 0 planes 4 (stripDirectionalSymbol N a)).ker ∧
      Module.finrank ℝ (stripJetOperator 0 planes 4 (stripDirectionalSymbol N a)).ker = 1 := by
  let D := stripJetOperator 0 planes 4 (stripDirectionalSymbol N a)
  obtain ⟨hFred,I,hI⟩ := hDir a ha
  have hOnto : Surjective D := fun y ↦ ⟨I y,DFunLike.congr_fun hI y⟩
  have hi : D.index = 1 :=
    (directional_index_eq_growing_of_full_slope_interval planes N hδ hA hDir a ha).trans hIndex
  have hf := D.index_of_surjective hOnto
  rw [hi] at hf
  exact ⟨hFred.finite_ker,by exact_mod_cast hf.symm⟩

end DirectionalTranslation


section SelectedOrbit

open JainFirst.Unconditional.CrossBlock

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
set_option quotPrecheck false in
local notation "nativeForm" D:max => (JainFirst.Pairwise.GraphTrace.nativeLiftedCollarForm.prod (sphereProductForm D))

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData (nativeForm D)} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ A r η)

local notation "Fibre" => ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
  (D → EuclideanSpace ℝ (Fin 2)))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "inc" => (cobordismFixedBoundary_fullAmbientInclusion D)
local notation "fam" => (family D j₀ j₁ hRange₀ hRange₁ selection)
set_option quotPrecheck false in
local notation "pOf" u:max => cobordismFixedBoundaryTracePlanes j₀ j₁ (Strip.map u) ((fam) (u)).frame.frame
  (lower_mem_range D j₀ hRange₀ u) (upper_mem_range D j₁ hRange₁ u)
set_option quotPrecheck false in
local notation "feat" u:max => (cobordismFixedBoundaryFeature inc (Strip.map u) ((fam) (u)).frame.matrix)
set_option quotPrecheck false in
local notation "Pcert" u:max => MixedStageCobordismRelativeUniformWeightCertificate D j₀ j₁ u (fam u).frame
  (lower_mem_range D j₀ hRange₀ u) (upper_mem_range D j₁ hRange₁ u) (fam u).reference

/-- The selected original weight certificate already contains the
physical translation in the actual nonlinear component section. Its
directional transport gives the real orbit used by either long-neck
phase column, with the original component trace and centre coefficient. -/
theorem exists_selected_cylindrical_directionalOrbit
    {δ : ℝ} {input output : HamiltonianChord A L₀ L₁}
    (u : Strip A input output)
    (C : CobordismFixedBoundarySpatialSectionData A (fam u).tube δ (pOf u))
    (hC : (Pcert u) C) (hN : u.Nonstationary)
    (α : ℝ) (hα : |α| ≤ δ) :
    ∃ o : StripW1p 0 (pOf u) 4, o ≠ 0 ∧
      stripJetOperator 0 (pOf u) 4 (stripDirectionalSymbol C.centreSymbol α) o = 0 ∧
      ((fun z ↦ (o.val z).1) =ᵐ[ν] fun z ↦ Real.exp (α*z.1) •
        cobordismFixedBoundary_longitudinalField u.map (fam u).frame.frame z) := by
  obtain ⟨v,s,hv,hvne,hSlice⟩ := hC.physicalSlice hN
  let ξ := cobordismFixedBoundary_longitudinalField u.map (fam u).frame.frame
  let f (z : Point) := ((fam u).frame.frame (stripParameter z.1,chordParameter z.2)).symm
    (mfderiv 𝓘(ℝ,Point) (Iₘ D) (stripMap u.map) z ds)
  have hvξ : (v.val : Point → Fibre × Fibre × Fibre) =ᵐ[ν] stripJet δ ξ := by
    filter_upwards [hv,openStrip_ae] with z hz hOpen
    have hg : f =ᶠ[𝓝 z] ξ := by
      filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hOpen] with w hw
      exact (cobordismFixedBoundary_longitudinalField_eq_open u.map (fam u).frame.frame hw).symm
    rw [hz]
    change stripJet δ f z = stripJet δ ξ z
    rw [stripJet,stripJet,hg.self_of_nhds,hg.fderivWithin_eq_of_nhds]
  have hK : stripJetOperator δ (pOf u) 4 C.centreSymbol v = 0 := by
    rw [← C.linearization_eq_centreSymbol]
    exact hSlice.2.1.2.1
  have hA : ∀ᵐ z ∂ν, ∀ x : Fibre, C.centreSymbol z (0,x,0) = x := by
    filter_upwards [C.centreSymbol_ae] with z hz x
    simp only [hz,map_zero,add_zero]
  obtain ⟨o,ho,hDo,hRead,_⟩ := exists_cylindrical_directionalOrbit_of_weighted C.centreSymbol hA
    v hvne hK ξ hvξ α hα
  exact ⟨o,ho,hDo,hRead⟩

/-- The selected index-one profile supplies both the actual signed
one-dimensional kernel and a physical normalized test of that kernel.
The signed inverse/Fredholm producer is consumed for every |a| ≤ δ on the
same exact section, not just for the chosen patch endpoint. -/
theorem exists_selected_cylindrical_directionalKernel_phase
    {δ : ℝ} (hδ : 0 ≤ δ) {input output : HamiltonianChord A L₀ L₁}
    (u : Strip A input output)
    (C : CobordismFixedBoundarySpatialSectionData A (fam u).tube δ (pOf u))
    (hC : (Pcert u) C) (hN : u.Nonstationary)
    (hOne : (fam u).reference.linearization.index = 1)
    (hDir : ∀ a : ℝ, |a| ≤ δ →
      (stripJetOperator 0 (pOf u) 4 (stripDirectionalSymbol C.centreSymbol a)).IsFredholm ∧
      ∃ I : StripLp (E := Fibre) 4 →L[ℝ] StripW1p 0 (pOf u) 4,
        (stripJetOperator 0 (pOf u) 4 (stripDirectionalSymbol C.centreSymbol a)).comp I =
           ContinuousLinearMap.id ℝ _)
    (α : ℝ) (hα : |α| ≤ δ) :
    let N := stripJetOperator 0 (pOf u) 4 (stripDirectionalSymbol C.centreSymbol α)
    let ξ := cobordismFixedBoundary_longitudinalField u.map (fam u).frame.frame
    FiniteDimensional ℝ N.ker ∧ Module.finrank ℝ N.ker = 1 ∧
    ∃ (I : StripLp (E := Fibre) 4 →L[ℝ] StripW1p 0 (pOf u) 4)
      (o : StripW1p 0 (pOf u) 4) (K : InteriorPhaseTest Fibre),
      N.comp I = ContinuousLinearMap.id ℝ _ ∧ o ≠ 0 ∧ N o = 0 ∧
      ((fun z ↦ (o.val z).1) =ᵐ[ν] fun z ↦ Real.exp (α*z.1) • ξ z) ∧
      (∀ z, 0 ≤ K.cutoff z) ∧ (∫ z, K.cutoff z * K.covector (ξ z) ∂ν) = 1 := by
  intro N ξ
  let : CompleteSpace Fibre := FiniteDimensional.completeSpace ℝ Fibre
  have hA : ∀ᵐ z ∂ν, ∀ x : Fibre, C.centreSymbol z (0,x,0) = x := by
    filter_upwards [C.centreSymbol_ae] with z hz x
    simp only [hz,map_zero,add_zero]
  have hIndex : (stripJetOperator δ (pOf u) 4 C.centreSymbol).index = 1 := by
    rw [← C.linearization_eq_centreSymbol]
    exact hC.index_eq_reference.trans hOne
  obtain ⟨hFin,hRank⟩ :=
    cylindrical_directional_kernel_finrank_one C.centreSymbol hδ hA hDir hIndex α hα
  obtain ⟨_,I,hI⟩ := hDir α hα
  obtain ⟨o,ho,hDo,hRead⟩ := exists_selected_cylindrical_directionalOrbit D j₀ j₁ hRange₀ hRange₁
    selection u C hC hN α hα
  obtain ⟨K,hK,hIntegral⟩ := exists_cylindrical_originalPhaseTest inc u (fam u).frame hN
  exact ⟨hFin,hRank,I,o,K,hI,ho,hDo,hRead,hK,hIntegral⟩

end SelectedOrbit

/-- Assemble the three dependent right inverses and the exact sum of
local kernel dimensions. The middle inverse is two-sided on the very same
common-chart symbol; its injectivity cannot be replaced by surjectivity. -/
theorem exists_cylindricalSplice_threeLocalInverses
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P Q : Bool → ℝ → Submodule ℝ E) (B : Bool → Submodule ℝ E)
    (L M R : Lp (E × E × E →L[ℝ] E) ∞ ν)
    (QL : StripLp (E := E) 4 →L[ℝ] StripW1p 0 P 4)
    (QR : StripLp (E := E) 4 →L[ℝ] StripW1p 0 Q 4)
    (hQL : (stripJetOperator 0 P 4 L).comp QL = ContinuousLinearMap.id ℝ _)
    (hQR : (stripJetOperator 0 Q 4 R).comp QR = ContinuousLinearMap.id ℝ _)
    (hM : (stripJetOperator 0 (fun side _ ↦ B side) 4 M).IsInvertible)
    (hFL : FiniteDimensional ℝ (stripJetOperator 0 P 4 L).ker)
    (hFR : FiniteDimensional ℝ (stripJetOperator 0 Q 4 R).ker)
    (hL : Module.finrank ℝ (stripJetOperator 0 P 4 L).ker = 1)
    (hR : Module.finrank ℝ (stripJetOperator 0 Q 4 R).ker = 1) :
    let Y := StripLp (E := E) 4
    let Model : Fin 3 → Bool → ℝ → Submodule ℝ E := ![P,(fun side _ ↦ B side),Q]
    let Symbol : Fin 3 → Lp (E × E × E →L[ℝ] E) ∞ ν := ![L,M,R]
    let N (i : Fin 3) := stripJetOperator 0 (Model i) 4 (Symbol i)
    ∃ I : ∀ i, Y →L[ℝ] StripW1p 0 (Model i) 4,
      (∀ i, (N i).comp (I i) = ContinuousLinearMap.id ℝ Y) ∧
      (∀ i, FiniteDimensional ℝ (N i).ker) ∧ (∑ i, Module.finrank ℝ (N i).ker) = 2 := by
  intro Y Model Symbol N
  have hI (i : Fin 3) : ∃ J : Y →L[ℝ] StripW1p 0 (Model i) 4,
      (N i).comp J = ContinuousLinearMap.id ℝ Y := by
    fin_cases i
    · exact ⟨QL,hQL⟩
    · exact ⟨_,hM.self_comp_inverse⟩
    · exact ⟨QR,hQR⟩
  choose I hInv using hI
  refine ⟨I,hInv,?_,?_⟩
  · intro j
    fin_cases j
    · exact hFL
    · exact hM.isFredholm.finite_ker
    · exact hFR
  have hM0 : Module.finrank ℝ (N 1).ker = 0 := by
    have hKer : (N 1).ker = ⊥ := LinearMap.ker_eq_bot.mpr hM.injective
    rw [hKer,finrank_bot]
  calc
    (∑ i, Module.finrank ℝ (N i).ker) =
        Module.finrank ℝ (N 0).ker + Module.finrank ℝ (N 1).ker + Module.finrank ℝ (N 2).ker :=
      Fin.sum_univ_three _
    _ = 2 := by rw [show Module.finrank ℝ (N 0).ker = 1 from hL,hM0,
                    show Module.finrank ℝ (N 2).ker = 1 from hR]

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_cylindrical_directionalOrbit_of_weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_cylindrical_directionalOrbit_of_weighted

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_directional_kernel_finrank_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_directional_kernel_finrank_one

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_selected_cylindrical_directionalOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_selected_cylindrical_directionalOrbit

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_selected_cylindrical_directionalKernel_phase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_selected_cylindrical_directionalKernel_phase

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_cylindricalSplice_threeLocalInverses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_cylindricalSplice_threeLocalInverses
