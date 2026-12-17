module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryPreglue
public import JainFirst.Floer.V4.PairExistence.CompactChordSpliceActualFrame
public import JainFirst.Floer.V4.PairExistence.SpatialChordFibreSplice
import all JainFirst.Floer.V4.PairExistence.SpatialChordFibreSplice

/-!
# Direct spatial splice at a zero-H cylindrical end, without compact target

The literal original tubes are read in one fixed Darboux chart. The
actual fibre derivatives align the moving frame before interpolating the
nonlinear fibres. No Hamiltonian flow, compact ambient, altered target,
new weight or substituted component section is used. These are geometric
primitives: they do not prove a global source tube or a right inverse.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti TauCeti.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 120000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]
  {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E}

local notation "Point" => (ℝ × ℝ)
local notation "Chart" => PartialDiffeomorph I 𝓘(ℝ,E) M E ∞
local notation "Endo" => (E →L[ℝ] E)

/-- Express the SAME chosen Darboux chart in the original native model
by a fixed continuous linear coordinate change. Its physical source is
unchanged. This is not a new geometric chart/weight selection. -/
def chartInModel {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (χ : PartialDiffeomorph I 𝓘(ℝ,F) M F ∞) (e : F ≃L[ℝ] E) : Chart :=
  χ.trans e.toPartialDiffeomorph

/- Preserve the original section instance arguments for consumers. Disable the
unused-section-variable lint only around declarations affected by their inferred scope. -/
set_option linter.unusedSectionVars false in
theorem chartInModel_source {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (χ : PartialDiffeomorph I 𝓘(ℝ,F) M F ∞) (e : F ≃L[ℝ] E) :
    (chartInModel χ e).source = χ.source := by
  ext x
  rw [chartInModel,PartialDiffeomorph.trans_source]
  simp [ContinuousLinearEquiv.toPartialDiffeomorph_toPartialEquiv]

set_option linter.unusedSectionVars false in
theorem chartInModel_apply {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (χ : PartialDiffeomorph I 𝓘(ℝ,F) M F ∞) (e : F ≃L[ℝ] E) (x : M) :
    chartInModel χ e x = e (χ x) := by
  rw [chartInModel,PartialDiffeomorph.coe_trans,
    ContinuousLinearEquiv.toPartialDiffeomorph_toPartialEquiv]
  rfl

/-- The actual middle-point differential supplies the fixed coordinate
change. In particular a centred Darboux chart in BoundaryCoordinates n
can be used with the ORIGINAL native tube fibre, even on a noncompact
cylindrical ambient. No dimension-equality axiom is supplied. -/
def chartInModelAt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (χ : PartialDiffeomorph I 𝓘(ℝ,F) M F ∞) (x : M) (hx : x ∈ χ.source) : Chart :=
  chartInModel χ (partialChartFrame χ x hx).symm

theorem chartInModelAt_center {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (χ : PartialDiffeomorph I 𝓘(ℝ,F) M F ∞) (x : M) (hx : x ∈ χ.source)
    (hZero : χ x = 0) :
    x ∈ (chartInModelAt χ x hx).source ∧ chartInModelAt χ x hx x = 0 := by
  refine ⟨?_,?_⟩
  · rwa [chartInModelAt,chartInModel_source]
  · rw [chartInModelAt,chartInModel_apply,hZero,map_zero]

/-- The actual zero-displacement fibre Jacobians of the original
component tubes in the chosen stationary chord chart. -/
def fibreJacobian
    (ψ : Chart)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (ℓ : ℝ) (z : Point) : Endo × Endo :=
  (chartFibreFDeriv (S.coordinateTube ψ) (z + (ℓ,0)) 0,
    chartFibreFDeriv (T.coordinateTube ψ) (z - (ℓ,0)) 0)

/-- The frame used in the spliced neck, computed from the two component
fibre Jacobians. -/
def movingFrame
    (ψ : Chart)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (ℓ : ℝ) (z : Point) : Endo :=
  pregluingCutoff z.1 • ((fibreJacobian ψ S T ℓ z).1.comp eL.toContinuousLinearMap) +
    pregluingCutoff (-z.1) • ((fibreJacobian ψ S T ℓ z).2.comp eR.toContinuousLinearMap)

/-- Read both actual nonlinear component fibres in the common chord chart.
The displacement is transported by the exact differentiated chart maps. -/
def coordinate
    (ψ : Chart)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (ℓ : ℝ) (z : Point) (x : E) : E :=
  let K := fibreJacobian ψ S T ℓ z
  let y := movingFrame ψ S T eL eR ℓ z x
  pregluingCutoff z.1 • S.coordinateTube ψ ((z + (ℓ,0)),K.1.inverse y) +
    pregluingCutoff (-z.1) • T.coordinateTube ψ ((z - (ℓ,0)),K.2.inverse y)

set_option linter.unusedSectionVars false in
/-- This actual moving-frame coordinate is the existing finite-dimensional
compact-feature splice, with the original translated tube readouts as its
features. Thus its nonlinear estimates may be reused without importing a
compact ambient or any trine/ordinary geometric package. -/
theorem coordinate_eq_compactChordSplice
    (ψ : Chart) (S : SpatialStripTube I (M := M) δ P)
    (T : SpatialStripTube I (M := M) δ Q) (eL eR : E ≃L[ℝ] E)
    (ℓ : ℝ) (z : Point) (x : E)
    (hL : DifferentiableAt ℝ (S.coordinateTube ψ) (z + (ℓ,0),0))
    (hR : DifferentiableAt ℝ (T.coordinateTube ψ) (z - (ℓ,0),0)) :
    coordinate ψ S T eL eR ℓ z x =
      compactChordSplice (S.coordinateTube ψ) (T.coordinateTube ψ) eL eR
        (((z + (ℓ,0)),(z - (ℓ,0)),pregluingCutoff z.1),x) := by
  have hJL : chartFibreFDeriv (S.coordinateTube ψ) (z + (ℓ,0)) 0 =
      fiberDerivative (S.coordinateTube ψ) (z + (ℓ,0),0) :=
    (hasFDerivAt_fiberDerivative (S.coordinateTube ψ) hL).fderiv
  have hJR : chartFibreFDeriv (T.coordinateTube ψ) (z - (ℓ,0)) 0 =
      fiberDerivative (T.coordinateTube ψ) (z - (ℓ,0),0) :=
    (hasFDerivAt_fiberDerivative (T.coordinateTube ψ) hR).fderiv
  simp only [coordinate,fibreJacobian,movingFrame,compactChordSplice,
    compactChordSpliceJacobian,compactChordSpliceLeft,compactChordSpliceRight,
    StripGluing.cutoff_neg,hJL,hJR]

/-- Direct common-chart splice on a noncompact target. There is no global
Hamiltonian flow, compact ambient instance, or replacement of either
original exterior tube. At zero Hamiltonian this is the physical splice. -/
def tube
    (ψ : Chart)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (ℓ : ℝ) (w : Point × E) : M :=
  if w.1.1 ≤ -1 then S.tube (w.1 + (ℓ,0),eL w.2) else
    if 1 ≤ w.1.1 then T.tube (w.1 - (ℓ,0),eR w.2) else
      ψ.symm (coordinate ψ S T eL eR ℓ w.1 w.2)

set_option linter.unusedSectionVars false in
@[simp] theorem tube_left
    (ψ : Chart)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (ℓ : ℝ) {z : Point} (x : E) (hz : z.1 ≤ -1) :
    tube ψ S T eL eR ℓ (z,x) = S.tube (z + (ℓ,0),eL x) := by
  simp only [tube,ite_eq_left hz]

set_option linter.unusedSectionVars false in
@[simp] theorem tube_right
    (ψ : Chart)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (ℓ : ℝ) {z : Point} (x : E) (hz : 1 ≤ z.1) :
    tube ψ S T eL eR ℓ (z,x) = T.tube (z - (ℓ,0),eR x) := by
  have hz' : ¬ z.1 ≤ -1 := by linarith
  simp only [tube,ite_eq_right hz',ite_eq_left hz]

set_option linter.unusedSectionVars false in
/-- The buffered neck formula agrees with the literal left exterior
fibre on its entire cutoff plateau, for every allowed displacement. The
identity cancels the real fibre Jacobian, not just its zero value. -/
theorem coordinate_left_plateau
    (ψ : Chart)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (ℓ : ℝ) {z : Point} (x : E) (hz : z.1 ≤ -1)
    (hK : (fibreJacobian ψ S T ℓ z).1.IsInvertible) :
    coordinate ψ S T eL eR ℓ z x = S.coordinateTube ψ ((z+(ℓ,0)),eL x) := by
  have hz' : 1 ≤ -z.1 := by linarith
  simp only [coordinate,movingFrame,pregluingCutoff_of_le_neg_one hz,
    pregluingCutoff_of_one_le hz',one_smul,zero_smul,add_zero,
    ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,hK.inverse_apply_self]

set_option linter.unusedSectionVars false in
/-- The symmetric true right exterior plateau, at the same displacement
and with the original right component time and frame. -/
theorem coordinate_right_plateau
    (ψ : Chart)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (ℓ : ℝ) {z : Point} (x : E) (hz : 1 ≤ z.1)
    (hK : (fibreJacobian ψ S T ℓ z).2.IsInvertible) :
    coordinate ψ S T eL eR ℓ z x = T.coordinateTube ψ ((z-(ℓ,0)),eR x) := by
  have hz' : -z.1 ≤ -1 := by linarith
  simp only [coordinate,movingFrame,pregluingCutoff_of_one_le hz,
    pregluingCutoff_of_le_neg_one hz',one_smul,zero_smul,zero_add,
    ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,hK.inverse_apply_self]

/-- A common valid buffered chart represents the actual nonlinear tube
on both sides of *each* seam, not only in the open interpolation region.
This is the equality needed to paste its full displaced first jets. -/
theorem tube_eq_buffered_chartCoordinate
    (ψ : Chart)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (ℓ : ℝ) (z : Point) (x : E)
    (hL : z.1 ≤ -1 → (fibreJacobian ψ S T ℓ z).1.IsInvertible ∧
      S.tube ((z+(ℓ,0)),eL x) ∈ ψ.source)
    (hR : 1 ≤ z.1 → (fibreJacobian ψ S T ℓ z).2.IsInvertible ∧
      T.tube ((z-(ℓ,0)),eR x) ∈ ψ.source) :
    tube ψ S T eL eR ℓ (z,x) = ψ.symm (coordinate ψ S T eL eR ℓ z x) := by
  by_cases hLeft : z.1 ≤ -1
  · rw [tube_left ψ S T eL eR ℓ x hLeft,
      coordinate_left_plateau ψ S T eL eR ℓ x hLeft (hL hLeft).1]
    exact (ψ.toPartialEquiv.left_inv (hL hLeft).2).symm
  · by_cases hRight : 1 ≤ z.1
    · rw [tube_right ψ S T eL eR ℓ x hRight,
        coordinate_right_plateau ψ S T eL eR ℓ x hRight (hR hRight).1]
      exact (ψ.toPartialEquiv.left_inv (hR hRight).2).symm
    · simp [tube,hLeft,hRight]

set_option linter.unusedSectionVars false in
/-- The buffered neck representation and the two genuine translated
exterior charts make the same nonlinear tube smooth on the entire
closed strip times the common displacement ball. In particular both
seams are interior to a single actual chart formula. -/
theorem tube_contMDiffOn_of_buffered_charts
    (ψ : Chart)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (ℓ r : ℝ)
    (hLRadius : MapsTo eL (ball (0 : E) r) (ball 0 S.radius))
    (hRRadius : MapsTo eR (ball (0 : E) r) (ball 0 T.radius))
    (hL : ∀ z ∈ Ioo (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1, ∀ x ∈ ball (0 : E) r, z.1 ≤ -1 →
      (fibreJacobian ψ S T ℓ z).1.IsInvertible ∧ S.tube ((z+(ℓ,0)),eL x) ∈ ψ.source)
    (hR : ∀ z ∈ Ioo (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1, ∀ x ∈ ball (0 : E) r, 1 ≤ z.1 →
      (fibreJacobian ψ S T ℓ z).2.IsInvertible ∧ T.tube ((z-(ℓ,0)),eR x) ∈ ψ.source)
    (hMid : ContDiffOn ℝ ∞ (fun w : Point × E ↦ coordinate ψ S T eL eR ℓ w.1 w.2)
      ((Ioo (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1) ×ˢ ball (0 : E) r))
    (hTarget : MapsTo (fun w : Point × E ↦ coordinate ψ S T eL eR ℓ w.1 w.2)
      ((Ioo (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1) ×ˢ ball (0 : E) r) ψ.target) :
    ContMDiffOn 𝓘(ℝ,Point × E) I ∞ (tube ψ S T eL eR ℓ)
      (closedStrip ×ˢ ball (0 : E) r) := by
  let D := closedStrip ×ˢ ball (0 : E) r
  let B := (Ioo (-2 : ℝ) 2 ×ˢ Icc (0 : ℝ) 1) ×ˢ ball (0 : E) r
  let left (w : Point × E) := (w.1+(ℓ,0),eL w.2)
  let right (w : Point × E) := (w.1-(ℓ,0),eR w.2)
  have hfL : ContDiff ℝ ∞ left := (contDiff_fst.add contDiff_const).prodMk (eL.contDiff.comp contDiff_snd)
  have hfR : ContDiff ℝ ∞ right := (contDiff_fst.sub contDiff_const).prodMk (eR.contDiff.comp contDiff_snd)
  have hl : ContMDiffOn 𝓘(ℝ,Point × E) I ∞ (S.tube ∘ left) D := by
    refine S.tube_smooth.comp hfL.contMDiff.contMDiffOn (fun w hw ↦ ⟨?_,hLRadius hw.2⟩)
    change (w.1+(ℓ,0)).2 ∈ Icc (0 : ℝ) 1
    simpa only [Prod.snd_add,add_zero] using (show w.1.2 ∈ Icc (0 : ℝ) 1 from hw.1)
  have hr : ContMDiffOn 𝓘(ℝ,Point × E) I ∞ (T.tube ∘ right) D := by
    refine T.tube_smooth.comp hfR.contMDiff.contMDiffOn (fun w hw ↦ ⟨?_,hRRadius hw.2⟩)
    change (w.1-(ℓ,0)).2 ∈ Icc (0 : ℝ) 1
    simpa only [Prod.snd_sub,sub_zero] using (show w.1.2 ∈ Icc (0 : ℝ) 1 from hw.1)
  have hm : ContMDiffOn 𝓘(ℝ,Point × E) I ∞
      (fun w : Point × E ↦ ψ.symm (coordinate ψ S T eL eR ℓ w.1 w.2)) B :=
    ψ.symm.contMDiffOn.comp hMid.contMDiffOn hTarget
  have hLong : Continuous (fun w : Point × E ↦ w.1.1) := continuous_fst.comp continuous_fst
  intro w hw
  by_cases hwL : w.1.1 < -1
  · apply (hl w hw).congr_of_eventuallyEq_of_mem _ hw
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (hLong.continuousAt.eventually_lt continuousAt_const hwL)] with y hy
    exact tube_left ψ S T eL eR ℓ y.2 hy.le
  · by_cases hwR : 1 < w.1.1
    · apply (hr w hw).congr_of_eventuallyEq_of_mem _ hw
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (continuousAt_const.eventually_lt hLong.continuousAt hwR)] with y hy
      exact tube_right ψ S T eL eR ℓ y.2 hy.le
    · have hOpen : IsOpen ((fun y : Point × E ↦ y.1.1) ⁻¹' Ioo (-2 : ℝ) 2) := isOpen_Ioo.preimage hLong
      have hwMid : w.1.1 ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [not_lt.mp hwL],by linarith [not_lt.mp hwR]⟩
      have hn : B ∈ 𝓝[D] w := by
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hOpen.mem_nhds hwMid)] with y hy hyB
        exact ⟨⟨hyB,hy.1⟩,hy.2⟩
      apply ((hm w ⟨⟨hwMid,hw.1⟩,hw.2⟩).mono_of_mem_nhdsWithin hn).congr_of_eventuallyEq_of_mem _ hw
      filter_upwards [hn] with y hy
      exact tube_eq_buffered_chartCoordinate ψ S T eL eR ℓ y.1 y.2
        (hL y.1 hy.1 y.2 hy.2) (hR y.1 hy.1 y.2 hy.2)

set_option linter.unusedSectionVars false in
theorem coordinate_zero
    (ψ : Chart)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (ℓ : ℝ) (z : Point) :
    coordinate ψ S T eL eR ℓ z 0 =
      preglue (fun _ ↦ 0) (fun w ↦ S.coordinateTube ψ (w,0)) (fun w ↦ T.coordinateTube ψ (w,0)) ℓ z := by
  simp only [coordinate,map_zero,preglue,sub_zero,zero_add]

set_option linter.unusedSectionVars false in
/-- The two splice cutoffs have sum one. If each shifted zero Jacobian is
near the identity, so is their actual convex interpolation. -/
theorem norm_movingFrame_sub_id_le
    (ψ : Chart)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (ℓ : ℝ) (z : Point) {ε : ℝ}
    (hL : ‖(fibreJacobian ψ S T ℓ z).1.comp eL.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ ≤ ε)
    (hR : ‖(fibreJacobian ψ S T ℓ z).2.comp eR.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ ≤ ε) :
    ‖movingFrame ψ S T eL eR ℓ z - ContinuousLinearMap.id ℝ E‖ ≤ ε := by
  let a := pregluingCutoff z.1
  let b := pregluingCutoff (-z.1)
  have hab : a + b = 1 := by dsimp [a,b]; rw [StripGluing.cutoff_neg]; ring
  have ha : 0 ≤ a := pregluingCutoff_nonneg _
  have hb : 0 ≤ b := pregluingCutoff_nonneg _
  let D := fibreJacobian ψ S T ℓ z
  let K := (D.1.comp eL.toContinuousLinearMap,D.2.comp eR.toContinuousLinearMap)
  let J := ContinuousLinearMap.id ℝ E
  have h : a • K.1 + b • K.2 - J = a • (K.1 - J) + b • (K.2 - J) := by
    rw [smul_sub,smul_sub]
    have hJ : a • J + b • J = J := by rw [← add_smul,hab,one_smul]
    calc
      _ = a • K.1 + b • K.2 - (a • J + b • J) := by rw [hJ]
      _ = _ := by abel
  change ‖a • K.1 + b • K.2 - J‖ ≤ ε
  rw [h]
  calc
    _ ≤ a * ‖K.1 - J‖ + b * ‖K.2 - J‖ := by
      exact (norm_add_le _ _).trans_eq (by rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb])
    _ ≤ a * ε + b * ε := add_le_add (mul_le_mul_of_nonneg_left hL ha) (mul_le_mul_of_nonneg_left hR hb)
    _ = ε := by rw [← add_mul,hab,one_mul]

set_option linter.unusedSectionVars false in
/-- The actual limiting frame may depend on transverse time. Pointwise
comparison is to that same supplied physical frame, not an artificial
identity normalization. -/
theorem norm_movingFrame_sub_model_le
    (ψ : Chart)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (ℓ : ℝ) (z : Point) (model : E →L[ℝ] E) {ε : ℝ}
    (hL : ‖(fibreJacobian ψ S T ℓ z).1.comp eL.toContinuousLinearMap - model‖ ≤ ε)
    (hR : ‖(fibreJacobian ψ S T ℓ z).2.comp eR.toContinuousLinearMap - model‖ ≤ ε) :
    ‖movingFrame ψ S T eL eR ℓ z - model‖ ≤ ε := by
  let a := pregluingCutoff z.1
  let b := pregluingCutoff (-z.1)
  have hab : a + b = 1 := by dsimp [a,b]; rw [StripGluing.cutoff_neg]; ring
  have ha : 0 ≤ a := pregluingCutoff_nonneg _
  have hb : 0 ≤ b := pregluingCutoff_nonneg _
  let D := fibreJacobian ψ S T ℓ z
  let K := (D.1.comp eL.toContinuousLinearMap,D.2.comp eR.toContinuousLinearMap)
  let J := model
  have h : a • K.1 + b • K.2 - J = a • (K.1 - J) + b • (K.2 - J) := by
    rw [smul_sub,smul_sub]
    have hJ : a • J + b • J = J := by rw [← add_smul,hab,one_smul]
    calc
      _ = a • K.1 + b • K.2 - (a • J + b • J) := by rw [hJ]
      _ = _ := by abel
  change ‖a • K.1 + b • K.2 - J‖ ≤ ε
  rw [h]
  calc
    _ ≤ a * ‖K.1 - J‖ + b * ‖K.2 - J‖ := by
      exact (norm_add_le _ _).trans_eq (by rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb])
    _ ≤ a * ε + b * ε := add_le_add (mul_le_mul_of_nonneg_left hL ha) (mul_le_mul_of_nonneg_left hR hb)
    _ = ε := by rw [← add_mul,hab,one_mul]

set_option linter.unusedSectionVars false in
/-- The fibre derivative of the genuine nonlinear splice is exactly the
interpolated frame, even at either strip edge. -/
theorem hasFDerivAt_coordinate_zero
    (ψ : Chart)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (ℓ : ℝ) {z : Point} (hz : z ∈ closedStrip)
    (hL : S.tube ((z + (ℓ,0)),0) ∈ ψ.source)
    (hR : T.tube ((z - (ℓ,0)),0) ∈ ψ.source) :
    HasFDerivAt (coordinate ψ S T eL eR ℓ z)
      (movingFrame ψ S T eL eR ℓ z) 0 := by
  let U := S
  let V := T
  let K := fibreJacobian ψ S T ℓ z
  let B := movingFrame ψ S T eL eR ℓ z
  have hzL : (z + (ℓ,0)) ∈ closedStrip := by
    change (z + (ℓ,0)).2 ∈ Icc (0 : ℝ) 1
    rw [Prod.snd_add,add_zero]
    exact hz
  have hzR : (z - (ℓ,0)) ∈ closedStrip := by
    change (z - (ℓ,0)).2 ∈ Icc (0 : ℝ) 1
    rw [Prod.snd_sub,sub_zero]
    exact hz
  let kL := U.coordinateTubeFibreEquiv ψ (z + (ℓ,0)) 0 (mem_ball_self U.radius_pos) hL
  let kR := V.coordinateTubeFibreEquiv ψ (z - (ℓ,0)) 0 (mem_ball_self V.radius_pos) hR
  have hDL := U.hasFDerivAt_coordinateTube_fibre ψ hzL (mem_ball_self U.radius_pos) hL
  have hDR := V.hasFDerivAt_coordinateTube_fibre ψ hzR (mem_ball_self V.radius_pos) hR
  have hKL : K.1 = kL.toContinuousLinearMap := hDL.fderiv
  have hKR : K.2 = kR.toContinuousLinearMap := hDR.fderiv
  let A₀ := K.1.inverse.comp B
  let A₁ := K.2.inverse.comp B
  have hC₀ : kL.toContinuousLinearMap.comp A₀ = B := by
    simp only [A₀,hKL,ContinuousLinearMap.inverse_equiv,← ContinuousLinearMap.comp_assoc]
    ext1 x
    exact kL.apply_symm_apply (B x)
  have hC₁ : kR.toContinuousLinearMap.comp A₁ = B := by
    simp only [A₁,hKR,ContinuousLinearMap.inverse_equiv,← ContinuousLinearMap.comp_assoc]
    ext1 x
    exact kR.apply_symm_apply (B x)
  have h₀ : HasFDerivAt (fun x ↦ S.coordinateTube ψ ((z + (ℓ,0)),A₀ x)) B 0 := by
    rw [← hC₀]
    have hd : HasFDerivAt (fun x : E ↦ U.coordinateTube ψ (z + (ℓ,0),x))
        kL.toContinuousLinearMap (A₀ 0) := by
      simpa only [map_zero] using hDL
    exact hd.comp 0 A₀.hasFDerivAt
  have h₁ : HasFDerivAt (fun x ↦ T.coordinateTube ψ ((z - (ℓ,0)),A₁ x)) B 0 := by
    rw [← hC₁]
    have hd : HasFDerivAt (fun x : E ↦ V.coordinateTube ψ (z - (ℓ,0),x))
        kR.toContinuousLinearMap (A₁ 0) := by
      simpa only [map_zero] using hDR
    exact hd.comp 0 A₁.hasFDerivAt
  have h := (h₀.const_smul (pregluingCutoff z.1)).add (h₁.const_smul (pregluingCutoff (-z.1)))
  have he : pregluingCutoff z.1 + pregluingCutoff (-z.1) = 1 := by rw [StripGluing.cutoff_neg]; ring
  rw [← add_smul,he,one_smul] at h
  exact h

set_option linter.unusedSectionVars false in
/-- In the stationary chart, the entire fibre splice preserves a common
linear trace plane for which both actual nonlinear charts have the trace. -/
theorem coordinate_mem_plane
    (ψ : Chart)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (ℓ : ℝ) (z : Point) (x : E)
    (B : Submodule ℝ E)
    (hL : S.coordinateTube ψ ((z + (ℓ,0)),(fibreJacobian ψ S T ℓ z).1.inverse
      (movingFrame ψ S T eL eR ℓ z x)) ∈ B)
    (hR : T.coordinateTube ψ ((z - (ℓ,0)),(fibreJacobian ψ S T ℓ z).2.inverse
      (movingFrame ψ S T eL eR ℓ z x)) ∈ B) :
    coordinate ψ S T eL eR ℓ z x ∈ B :=
  B.add_mem (B.smul_mem _ hL) (B.smul_mem _ hR)

set_option linter.unusedSectionVars false in
/-- The direct nonlinear spatial splice has exactly the original
physical Darboux preglue as zero section. This identity is on the actual
closed strip, including both curved traces and the unchanged exteriors. -/
theorem tube_zero_eq_chartPreglue
    (ψ : Chart) (S : SpatialStripTube I (M := M) δ P)
    (T : SpatialStripTube I (M := M) δ Q) (eL eR : E ≃L[ℝ] E)
    (ℓ : ℝ) (u v : Point → M)
    (hS : ∀ z ∈ closedStrip, S.tube (z,0) = u z)
    (hT : ∀ z ∈ closedStrip, T.tube (z,0) = v z)
    {z : Point} (hz : z ∈ closedStrip) :
    tube ψ S T eL eR ℓ (z,0) =
      StripGluing.chartPreglue ψ.toOpenPartialHomeomorph u v ℓ z := by
  have hzL : z + (ℓ,0) ∈ closedStrip := by
    change (z + (ℓ,0)).2 ∈ Icc (0 : ℝ) 1
    simpa only [Prod.snd_add,add_zero] using (show z.2 ∈ Icc (0 : ℝ) 1 from hz)
  have hzR : z - (ℓ,0) ∈ closedStrip := by
    change (z - (ℓ,0)).2 ∈ Icc (0 : ℝ) 1
    simpa only [Prod.snd_sub,sub_zero] using (show z.2 ∈ Icc (0 : ℝ) 1 from hz)
  by_cases hl : z.1 ≤ -1
  · rw [tube_left ψ S T eL eR ℓ 0 hl,
      StripGluing.chartPreglue_left _ _ _ hl,map_zero,hS _ hzL]
  · by_cases hr : 1 ≤ z.1
    · rw [tube_right ψ S T eL eR ℓ 0 hr,
        StripGluing.chartPreglue_right _ _ _ hr,map_zero,hT _ hzR]
    · simp only [tube,hl,hr,↓reduceIte,coordinate_zero,
        StripGluing.chartPreglue,preglue,SpatialStripTube.coordinateTube,
        Function.comp_apply,hS _ hzL,hT _ hzR,sub_zero,zero_add]
      rfl

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice
