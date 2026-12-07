module

public import JainFirst.Pairwise.NativeCylindricalZeroSelected
public import JainFirst.Analysis.RepresentedZeroQuotientRestriction
public import JainFirst.Unconditional.Gluing.StripLocalInterval

import all JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedSliceCarrier
import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! The selected original full-index-two cylindrical quotient is
locally an interval at every actual regular nonstationary strip. All
sliced zeros near the centre are the same original native strips, by
the existing selected physical recovery. This proves an authentic
local real chart; it does not assume a gluing collar. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis Floer Floer.V4 GraphTrace NativeInterface.V2
open JainFirst.Unconditional.CrossBlock
open JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.NativeCylindricalRigid
open JainFirst.Unconditional.Gluing

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000

private theorem cylindrical_strictDeriv_comp_clm_at_zero
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (i : X →L[ℝ] Y) (f : Y → Z) (D : Y →L[ℝ] Z)
    (hf : HasStrictFDerivAt f D (0 : Y)) :
    HasStrictFDerivAt (fun x ↦ f (i x)) (D.comp i) (0 : X) := by
  have hf' : HasStrictFDerivAt f D (i 0) := by simpa only [map_zero] using hf
  exact hf'.comp (0 : X) i.hasStrictFDerivAt

private theorem cylindrical_levelSetChart_at_zero_of_index_one
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (f : X → Y) (L : X →L[ℝ] Y) (hf : HasStrictFDerivAt f L (0 : X))
    (hzero : f 0 = 0) (hFred : L.IsFredholm) (honto : Function.Surjective L)
    (hIndex : L.index = 1) :
    ∃ C : OpenPartialHomeomorph {z : X // f z = 0} (Fin 1 → ℝ),
      (⟨0,hzero⟩ : {z : X // f z = 0}) ∈ C.source := by
  have h := ContinuousLinearMap.index_of_surjective L honto
  rw [hIndex] at h
  have hDim : Module.finrank ℝ L.ker = 1 := by exact_mod_cast h.symm
  have hOn : L.range = ⊤ := LinearMap.range_eq_top.mpr honto
  let C := levelSetChartModel hf hOn hFred.closedComplemented_ker hFred.finite_ker hDim hzero
  refine ⟨C,?_⟩
  rw [levelSetChartModel_source]
  exact mem_levelSetChart_source hf hOn hFred.closedComplemented_ker hzero

private theorem cylindrical_regular_phaseZero_chart
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (f : W → Y) (D : W →L[ℝ] Y) (phase : W →L[ℝ] ℝ)
    (hzero : f 0 = 0) (hf : HasStrictFDerivAt f D (0 : W))
    (hFred : D.IsFredholm) (honto : Function.Surjective D) (hIndex : D.index = 2)
    (orbit : W) (hNorm : phase orbit = 1) (hKernel : D orbit = 0) :
    ∃ C : OpenPartialHomeomorph {z : phase.ker // f z.val = 0} (Fin 1 → ℝ),
      (⟨0,hzero⟩ : {z : phase.ker // f z.val = 0}) ∈ C.source := by
  let : CompleteSpace phase.ker := phase.isClosed_ker.completeSpace_coe
  obtain ⟨hSlice,hSliceOnto⟩ := stripIndexRealization_of_normalized_kernel D phase orbit hNorm hKernel hFred
  obtain ⟨_,_,_,_,hSfred,hSindex,_⟩ := hSlice
  have hSin : (D.comp phase.ker.subtypeL).index = 1 := by rw [hSindex,hIndex]; norm_num
  have hDf := cylindrical_strictDeriv_comp_clm_at_zero phase.ker.subtypeL f D hf
  exact cylindrical_levelSetChart_at_zero_of_index_one (fun z : phase.ker ↦ f z.val)
    (D.comp phase.ker.subtypeL) hDf hzero hSfred (hSliceOnto honto) hSin

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => (CobordismFixedBoundaryAmbient (D → UnitSphere))
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (GraphTrace.nativeLiftedCollarForm.prod (sphereProductForm D))

local instance forwardCylindricalLocalIntervalExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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
  {input output : HamiltonianChord A L₀ L₁}


local notation "Fibre" => ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
  (D → EuclideanSpace ℝ (Fin 2)))

/-- A genuine quotient chart into a one-dimensional real model at the
actual selected nonstationary index-two solution. The full index
belongs to the particular physical section used to build the chart,
and literal nearby completed zeros are recovered unconditionally. -/
theorem selected_indexTwo_actualQuotientRealChart
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0) (hηr : η ≤ r)
    (hLag₀ : (SmoothTwoForm.IsSymplectic.prod
      GraphTrace.cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic D)).isNondegenerate.IsLagrangianEmbedding I₀ (j₀ : N₀ → Xₘ D))
    (hLag₁ : (SmoothTwoForm.IsSymplectic.prod
      GraphTrace.cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic D)).isNondegenerate.IsLagrangianEmbedding I₁ (j₁ : N₁ → Xₘ D))
    {δ : ℝ} (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    (u : Strip A input output) (hn : u.Nonstationary)
    (hTwo : levelIndex D j₀ j₁ hRange₀ hRange₁ selection u = 2) :
    ∃ Ψ : OpenPartialHomeomorph (Floer.StripModuli input output) (Fin 1 → ℝ),
      JainFirst.NativeInterface.V2.stripPoint (I := Iₘ D) A input output ⟨u,hn⟩ ∈ Ψ.source := by
  let U := family D j₀ j₁ hRange₀ hRange₁ selection u
  let h₀ := lower_mem_range D j₀ hRange₀ u
  let h₁ := upper_mem_range D j₁ hRange₁ u
  obtain ⟨C,hC,hOnto⟩ := hReg.2.2 u
  obtain ⟨orbit,_,hRaw,hNe,_,hReal,_⟩ := hC.physicalSlice hn
  let v₀ : {v : Strip A input output // v.Nonstationary} := ⟨u,hn⟩
  let Native := {v : Strip A input output // v.Nonstationary}
  let Maps := C(ChordInterval × ChordInterval,Xₘ D)
  let m (v : Native) : Maps := v.val.map
  let endPoint (b : Bool) :=
    if b then output.val stripTransportMidpoint else input.val stripTransportMidpoint
  have hEnds (v : Strip A input output) (b : Bool) :
      CobordismFixedBoundaryEndReadoutJets (Iₘ D) (stripMap v.map) (endPoint b) b r :=
    selected_endReadoutJets D j₀ j₁ hRange₀ hRange₁ selection v b
  obtain ⟨Q,V,O,hV,hv₀,hO,_,_,H,hH⟩ :=
    exists_mixedStageCobordismRelativePhaseWeightedQuotient u U.frame hZero hRange₀ hRange₁ h₀ h₁
      hReg.1.le (hReg.2.1.trans_le hηr) C hC.fredholm endPoint hEnds hn orbit hNe hRaw
  obtain ⟨N₀,hN₀,h0N₀,_,hRecover⟩ :=
    NativeCylindricalZero.selectedLocalRecovery D j₀ j₁ hRange₀ hRange₁ selection
      hZero hLag₀ hLag₁ hReg.1 u hn C hC
  let State := StripW1p δ (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map U.frame.frame h₀ h₁) 4
  let B := mixedStageCobordismRelativePhaseWeightedCarrier Q.window V C.sectionMap Q.slice C.S.map m
  have hMapInd : IsInducing (fun v : Strip A input output ↦ v.map) := IsInducing.induced _
  have hmInd : IsInducing m := hMapInd.comp (IsInducing.induced _)
  obtain ⟨Ω,hΩ,hΩV⟩ := hmInd.isOpen_iff.mp hV
  obtain ⟨s,s',t,ht⟩ := hn
  let Ωns : Set Maps := {f | f (stripParameter s,t) ≠ f (stripParameter s',t)}
  have hΩns : IsOpen Ωns := isOpen_ne_fun (continuous_eval_const _) (continuous_eval_const _)
  let N := (Q.window ∩ N₀) ∩ C.S.map ⁻¹' (Ω ∩ Ωns)
  have hIncl : Q.window ∩ N₀ ⊆ C.S.region := fun _ h ↦ Q.window_region h.1
  have hN : IsOpen N := (C.S.continuousOn_map.mono hIncl).isOpen_inter_preimage
    (Q.window_open.inter hN₀) (hΩ.inter hΩns)
  have h0N : (0 : State) ∈ N := by
    refine ⟨⟨Q.window_zero,h0N₀⟩,?_,?_⟩
    · rw [hC.centre]
      exact show m v₀ ∈ Ω from (show v₀ ∈ m ⁻¹' Ω from hΩV.symm ▸ hv₀)
    · change C.S.map 0 (stripParameter s,t) ≠ C.S.map 0 (stripParameter s',t)
      rw [hC.centre]
      exact ht
  let Z := {b : State // b ∈ N ∧ C.sectionMap b = 0}
  let rep (b : Z) : Strip A input output := (hRecover b.val b.property.1.1.2 b.property.2).choose
  have hRep (b : Z) : (rep b).map = C.S.map b.val :=
    (hRecover b.val b.property.1.1.2 b.property.2).choose_spec
  let n (b : Z) : Native := ⟨rep b,s,s',t,by rw [hRep]; exact b.property.1.2.2⟩
  have hnV (b : Z) : n b ∈ V := by
    rw [← hΩV]
    change (rep b).map ∈ Ω
    rw [hRep]
    exact b.property.1.2.1
  have hB (x : State) (hx : x ∈ N) : x ∈ B ↔ C.sectionMap x = 0 ∧ Q.slice x = 0 := by
    change (x ∈ Q.window ∧ C.sectionMap x = 0 ∧ Q.slice x = 0 ∧
      ∃ v ∈ V, C.S.map x = m v) ↔ C.sectionMap x = 0 ∧ Q.slice x = 0
    constructor
    · intro hb
      exact ⟨hb.2.1,hb.2.2.1⟩
    · rintro ⟨hz,hs⟩
      let z : Z := ⟨x,hx,hz⟩
      exact ⟨hx.1.1,hz,hs,n z,hnV z,(hRep z).symm⟩
  let X : Submodule ℝ State := Q.slice.ker
  let : CompleteSpace Fibre := FiniteDimensional.completeSpace ℝ Fibre
  let : CompleteSpace State := Submodule.topologicalClosure.completeSpace _
  let : CompleteSpace (↥X) := Q.slice.isClosed_ker.completeSpace_coe
  let f (z : X) := C.sectionMap z.val
  let Zs := {b : X // b.val ∈ N ∧ f b = 0}
  let Zall := {z : X // f z = 0}
  let lift (b : Zs) : Zall := ⟨b.val,b.property.2⟩
  let proj (b : Zs) : Floer.StripModuli input output :=
    (H ⟨b.val.val,(hB _ b.property.1).2 ⟨b.property.2,b.val.property⟩⟩).val
  have hProj : IsOpenEmbedding proj :=
    isOpenEmbedding_representedZeroQuotient C.sectionMap Q.slice N hN B hB O hO H
  have hLift : IsOpenEmbedding lift := by
    have hc : Continuous lift := continuous_subtype_val.subtype_mk (fun b : Zs ↦ b.property.2)
    have hcomp : IsEmbedding ((Subtype.val : Zall → X) ∘ lift) := IsEmbedding.subtypeVal
    have hRange : range lift = {z : Zall | z.val.val ∈ N} := by
      ext z
      constructor
      · rintro ⟨w,rfl⟩
        exact w.property.1
      · intro hz
        exact ⟨⟨z.val,hz,z.property⟩,Subtype.ext rfl⟩
    exact ⟨IsEmbedding.of_comp hc continuous_subtype_val hcomp,hRange ▸
      hN.preimage (continuous_subtype_val.comp continuous_subtype_val)⟩
  let z₀ : Zs := ⟨0,h0N,hC.section_zero⟩
  let : Nonempty Zs := ⟨z₀⟩
  have hProj₀ : proj z₀ = JainFirst.NativeInterface.V2.stripPoint (I := Iₘ D) A input output v₀ :=
    hH _ v₀ hv₀ hC.centre
  have hIndex : ContinuousLinearMap.index (𝕜 := ℝ) (E := State)
      (F := StripLp (E := Fibre) 4) C.linearization = 2 := hC.index_eq_reference.trans hTwo
  have hSec : ContDiffAt ℝ ∞ C.sectionMap 0 :=
    C.section_smooth.contDiffAt (C.S.region_isOpen.mem_nhds C.S.zero_mem_region)
  have hStrong : HasStrictFDerivAt C.sectionMap C.linearization 0 :=
    hSec.hasStrictFDerivAt hC.derivative (by simp)
  have hChart := cylindrical_regular_phaseZero_chart (W := State)
    (Y := StripLp (E := Fibre) 4) C.sectionMap C.linearization Q.slice
    hC.section_zero hStrong hC.fredholm hOnto hIndex orbit Q.slice_normalized hReal.2.1
  obtain ⟨Ψ₀,hΨ₀⟩ := hChart
  have hz : lift z₀ ∈ Ψ₀.source := hΨ₀
  let L' := hLift.toOpenPartialHomeomorph lift
  let P' := hProj.toOpenPartialHomeomorph proj
  let Ψ := P'.symm.trans (L'.trans Ψ₀)
  refine ⟨Ψ,?_⟩
  rw [← hProj₀]
  change proj z₀ ∈ P'.target ∧ P'.symm (proj z₀) ∈ (L'.trans Ψ₀).source
  have hp : P'.symm (proj z₀) = z₀ := hProj.toOpenPartialHomeomorph_left_inv proj
  rw [hp]
  exact ⟨hProj.toOpenPartialHomeomorph_target proj ▸ mem_range_self z₀,by simp [L',hz]⟩

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.selected_indexTwo_actualQuotientRealChart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.selected_indexTwo_actualQuotientRealChart
