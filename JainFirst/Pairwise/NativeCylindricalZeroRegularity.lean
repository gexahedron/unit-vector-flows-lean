module

public import JainFirst.Pairwise.NativeCylindricalZeroGeometryCoefficients
public import JainFirst.Floer.StripParameterInverse
import all JainFirst.Floer.V4.PairExistence.SpatialStripCompletedTrace
import all JainFirst.Pairwise.CobordismFixedBoundaryNativeTube
import all JainFirst.Pairwise.CobordismFixedBoundaryAmbientFrame
import all JainFirst.Floer.StripCore

/-!
# Recovery of the actual smooth equation at every small cylindrical zero

Every zero in one explicit open neighbourhood of the same completed
section has its literal smooth physical map, original equation, both
original brane boundaries and complete original chord paths.  Its raw
weighted jet and membership in the original smooth core are proved.
The original finite-energy assertion is a separate attachment.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeCylindricalZero

open Floer Floer.V4 NativeInterface.V2 JainFirst.NativePairedCompletedZero

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance zeroRegularityExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ

variable {E W H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}
  (u : Strip A input output) (F : CobordismFixedBoundaryAmbientFrame i u.map)
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}
  (h₀ : ∀ s, u.map (s,chordStart) ∈ range j₀)
  (h₁ : ∀ s, u.map (s,chordFinish) ∈ range j₁) {δ : ℝ}
  (C : CobordismFixedBoundarySpatialSectionData A T δ
    (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame h₀ h₁))

local notation "Planes" => cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame h₀ h₁
local notation "Features" => CobordismFixedBoundaryFeatures E W
local notation "Jets" => CobordismFixedBoundarySpatialJets E W
local notation "ν" => (volume.restrict openStrip : Measure Point)

local instance zeroRegularityOperatorsFinite : FiniteDimensional ℝ (E →L[ℝ] W) :=
  ContinuousLinearMap.finiteDimensional
local instance zeroRegularityFeatureFinite : FiniteDimensional ℝ (Point →L[ℝ] Features) :=
  ContinuousLinearMap.finiteDimensional
local instance zeroRegularityJetsProper : ProperSpace Jets :=
  FiniteDimensional.proper ℝ Jets

include u F h₀ h₁ in
/-- Actual moving-plane traces pass through the original nonlinear tube
to both literal brane embeddings. This holds before imposing the equation. -/
theorem finite_boundaries (hδ : 0 ≤ δ) (b : StripW1p δ Planes 4) (hb : b ∈ region C)
    (s : ℝ) :
    stripMap (C.S.map b) (s,0) ∈ range j₀ ∧
      stripMap (C.S.map b) (s,1) ∈ range j₁ := by
  let z₀ : ClosedStripDomain := ⟨(s,0), by simp [closedStrip]⟩
  let z₁ : ClosedStripDomain := ⟨(s,1), by simp [closedStrip]⟩
  have hz₀ : closedStripValuePoint (s,0) = z₀ :=
    Subtype.ext (closedStripValuePoint_coe z₀.property)
  have hz₁ : closedStripValuePoint (s,1) = z₁ :=
    Subtype.ext (closedStripValuePoint_coe z₁.property)
  have hv₀ : C.S.value b z₀ ∈ ball (0 : E) T.radius := by
    simpa only [C.S.fullBoundedValue_apply, hz₀] using
      value_mem_geometric C hb (s,0)
  have hv₁ : C.S.value b z₁ ∈ ball (0 : E) T.radius := by
    simpa only [C.S.fullBoundedValue_apply, hz₁] using
      value_mem_geometric C hb (s,1)
  have hm₀ := C.S.value_mem_movingPlane_of_region hδ hb.1 false s z₀.property
  have hm₁ := C.S.value_mem_movingPlane_of_region hδ hb.1 true s z₁.property
  simp only [cobordismFixedBoundaryTracePlanes, Bool.false_eq_true, ite_false, ite_true,
    Submodule.mem_comap] at hm₀ hm₁
  obtain ⟨a₀,ha₀⟩ := hm₀
  obtain ⟨a₁,ha₁⟩ := hm₁
  let x₀ := (h₀ (stripParameter s)).choose
  let x₁ := (h₁ (stripParameter s)).choose
  have hx₀ : j₀ x₀ = u.map (stripParameter s,chordStart) := (h₀ _).choose_spec
  have hx₁ : j₁ x₁ = u.map (stripParameter s,chordFinish) := (h₁ _).choose_spec
  have hc₀ : chordParameter (0 : ℝ) = chordStart := Subtype.ext (by norm_num [projIcc])
  have hc₁ : chordParameter (1 : ℝ) = chordFinish := Subtype.ext (by norm_num [projIcc])
  have he₀ := C.S.stripMap_eq_tube hb.1 z₀.property
  have he₁ := C.S.stripMap_eq_tube hb.1 z₁.property
  rw [tube_eq u F C, hc₀] at he₀
  rw [tube_eq u F C, hc₁] at he₁
  rw [he₀,he₁]
  refine ⟨T.lower_exact _ _ hv₀ x₀ hx₀ ⟨a₀,?_⟩,
    T.upper_exact _ _ hv₁ x₁ hx₁ ⟨a₁,?_⟩⟩
  · let D : M → E →L[ℝ] W := fun x ↦ mfderiv I 𝓘(ℝ, W) i x
    let a : E := F.frame (stripParameter s,chordStart) (C.S.value b z₀)
    have ha : (mfderiv I₀ I j₀ x₀ a₀ : E) = a := ha₀
    calc
      _ = D (u.map (stripParameter s,chordStart)) a := F.matrix_eq _ _
      _ = D (j₀ x₀) a := congrArg (fun x : M ↦ D x a) hx₀.symm
      _ = D (j₀ x₀) (mfderiv I₀ I j₀ x₀ a₀) := congrArg (D (j₀ x₀)) ha.symm
      _ = _ := (mfderiv_comp_apply x₀ (i.contMDiff.mdifferentiableAt (by simp))
        (j₀.contMDiff.mdifferentiableAt (by simp)) a₀).symm
  · let D : M → E →L[ℝ] W := fun x ↦ mfderiv I 𝓘(ℝ, W) i x
    let a : E := F.frame (stripParameter s,chordFinish) (C.S.value b z₁)
    have ha : (mfderiv I₁ I j₁ x₁ a₁ : E) = a := ha₁
    calc
      _ = D (u.map (stripParameter s,chordFinish)) a := F.matrix_eq _ _
      _ = D (j₁ x₁) a := congrArg (fun x : M ↦ D x a) hx₁.symm
      _ = D (j₁ x₁) (mfderiv I₁ I j₁ x₁ a₁) := congrArg (D (j₁ x₁)) ha.symm
      _ = _ := (mfderiv_comp_apply x₁ (i.contMDiff.mdifferentiableAt (by simp))
        (j₁.contMDiff.mdifferentiableAt (by simp)) a₁).symm

set_option backward.isDefEq.respectTransparency true in
include u F h₀ h₁ in
/-- An arbitrary zero of the unchanged completed equation supplies the
weak CR predicate needed by the actual boundary bootstrap. -/
theorem zero_weak (hδ : 0 ≤ δ) (b : StripW1p δ Planes 4) (hb : b ∈ region C)
    (hz : C.sectionMap b = 0) :
    IsWeakCauchyRiemannOn (V := E) 4 JainFirst.Native.StripAnalysis.complexClosedStrip
      (fun (z : ℂ) (x : E) ↦ C.principal (C.background (z.re,z.im),x))
      (fun (z : ℂ) (x : E) ↦ -C.zerothResidual (C.background (z.re,z.im),x))
      (fun z : ℂ ↦ C.S.fullBoundedValue b (z.re,z.im)) := by
  unfold CobordismFixedBoundarySpatialSectionData.sectionMap at hz
  have hBase (w : Point) (hw : w ∈ closedStrip) : C.zerothResidual (C.background w,0) = 0 := by
    rw [C.zerothResidual_eq]
    exact C.baseResidual_zero w hw
  have hWeak := SpatialStripTube.spatialSection_zero_isWeakCauchyRiemannOn
    (E := E) (H := H) (M := M) (Z := Jets) (I := I) (δ := δ) (planes := Planes) C.S
    C.background C.U C.U_open C.principal C.zerothResidual
    C.principal_smooth C.zerothResidual_smooth hδ C.background_mem hBase b hb.1 hz
  exact hWeak

include u F h₀ h₁ in
/-- Every small completed zero has the literal original smooth map,
original raw weighted jet and original pointwise equation. -/
theorem zero_regular (hZero : ∀ t y, A.hamiltonian (t,y) = 0) (hδ : 0 ≤ δ)
    (hσ : form.IsNondegenerate)
    (hLag₀ : hσ.IsLagrangianEmbedding I₀ (j₀ : N₀ → M))
    (hLag₁ : hσ.IsLagrangianEmbedding I₁ (j₁ : N₁ → M))
    (hdim₀ : 2 * Module.finrank ℝ B₀ = Module.finrank ℝ E)
    (hdim₁ : 2 * Module.finrank ℝ B₁ = Module.finrank ℝ E)
    (b : StripW1p δ Planes 4) (hb : b ∈ region C) (hz : C.sectionMap b = 0) :
    ContDiffOn ℝ ∞ (C.S.fullBoundedValue b : Point → E) closedStrip ∧
      ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (C.S.map b)) closedStrip ∧
      (b.val : Point → E × E × E) =ᵐ[ν] stripJet δ (C.S.fullBoundedValue b : Point → E) ∧
      b ∈ C.S.core ∧ (∀ w ∈ openStrip, stripResidual A (C.S.map b) w = 0) := by
  have hProj : MapsTo (Prod.fst : Point × E → Point)
      (closedStrip ×ˢ ball (0 : E) (radius C)) closedStrip :=
    fun q hq ↦ hq.1
  have hFeature : ContDiffOn ℝ ∞ (fun q : Point × E ↦ (C.background q.1,q.2))
      (closedStrip ×ˢ ball (0 : E) (radius C)) :=
    ((background_smooth u F C).comp contDiff_fst.contDiffOn hProj).prodMk
      contDiff_snd.contDiffOn
  have hDom (q : Point × E) (hq : q ∈ closedStrip ×ˢ ball (0 : E) (radius C)) :
      (C.background q.1,q.2) ∈ C.U ×ˢ ball (0 : E) C.S.radius :=
    ⟨C.background_mem (subset_closure (mem_range_self q.1)),
      ball_subset_ball (radius_le_spatial C) hq.2⟩
  exact completedWeakZero_regular (ambientGeometry C hZero) C.S hσ j₀ j₁
    hLag₀ hLag₁ hdim₀ hdim₁
    (fun w x ↦ C.principal (C.background w,x))
    (fun w x ↦ C.zerothResidual (C.background w,x))
    (radius C) (radius_pos C) (radius_le_spatial C)
    (C.principal_smooth.comp hFeature hDom) (C.zerothResidual_smooth.comp hFeature hDom)
    (coefficients u F C hZero) hδ b hb.1 hb.2 (zero_weak u F h₀ h₁ C hδ b hb hz)
    (fun s ↦ (finite_boundaries u F h₀ h₁ C hδ b hb s).1)
    (fun s ↦ (finite_boundaries u F h₀ h₁ C hδ b hb s).2)
    (physicalReadout u F C hZero b hb)

private theorem compact_boundary_of_finite
    (q : C(Square,M)) (hstart : ∀ t, q (chordStart,t) = u.map (chordStart,t))
    (hfinish : ∀ t, q (chordFinish,t) = u.map (chordFinish,t))
    (side : Bool)
    (hfinite : ∀ s : ℝ, q (stripParameter s,if side then chordFinish else chordStart) ∈
      (if side then L₁ else L₀)) (s : ChordInterval) :
    q (s,if side then chordFinish else chordStart) ∈ (if side then L₁ else L₀) := by
  have hbase (p : ChordInterval) :
      u.map (p,if side then chordFinish else chordStart) ∈ (if side then L₁ else L₀) := by
    cases side
    · exact u.atLower p
    · exact u.atUpper p
  by_cases hs₀ : (s : ℝ) = 0
  · rw [show s = chordStart from Subtype.ext hs₀, hstart]
    exact hbase chordStart
  by_cases hs₁ : (s : ℝ) = 1
  · rw [show s = chordFinish from Subtype.ext hs₁, hfinish]
    exact hbase chordFinish
  have hsI : (s : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne s.property.1 (Ne.symm hs₀),lt_of_le_of_ne s.property.2 hs₁⟩
  simpa only [stripParameter_finiteStripParameter s hsI] using hfinite (finiteStripParameter s)

include u F h₀ h₁ in
/-- Both boundary supports hold on their entire original compactified
edges; the corner values follow from the complete unchanged chord paths. -/
theorem full_boundaries (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
    (hδ : 0 ≤ δ) (b : StripW1p δ Planes 4) (hb : b ∈ region C) :
    (∀ s : ChordInterval, C.S.map b (s,chordStart) ∈ L₀) ∧
      (∀ s : ChordInterval, C.S.map b (s,chordFinish) ∈ L₁) := by
  have hstart (t : ChordInterval) : C.S.map b (chordStart,t) = u.map (chordStart,t) :=
    (full_ends u F C b t).1.trans (u.atOutput t).symm
  have hfinish (t : ChordInterval) : C.S.map b (chordFinish,t) = u.map (chordFinish,t) :=
    (full_ends u F C b t).2.trans (u.atInput t).symm
  have hc₀ : chordParameter (0 : ℝ) = chordStart := Subtype.ext (by norm_num [projIcc])
  have hc₁ : chordParameter (1 : ℝ) = chordFinish := Subtype.ext (by norm_num [projIcc])
  constructor
  · apply compact_boundary_of_finite u (C.S.map b) hstart hfinish false
    intro s
    have h := (finite_boundaries u F h₀ h₁ C hδ b hb s).1
    change C.S.map b (stripParameter s,chordParameter 0) ∈ range j₀ at h
    simpa only [hc₀,hRange₀,Bool.false_eq_true,ite_false] using h
  · apply compact_boundary_of_finite u (C.S.map b) hstart hfinish true
    intro s
    have h := (finite_boundaries u F h₀ h₁ C hδ b hb s).2
    change C.S.map b (stripParameter s,chordParameter 1) ∈ range j₁ at h
    simpa only [hc₁,hRange₁,ite_true] using h

end JainFirst.Pairwise.NativeCylindricalZero
