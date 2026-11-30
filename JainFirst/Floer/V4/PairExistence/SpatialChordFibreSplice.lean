module

public import JainFirst.Floer.V4.PairExistence.SpatialTubeUndoHamiltonian
public import JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition
public import JainFirst.Floer.V4.PairExistence.ChordFlowPreglueResidual
public import JainFirst.GluingSpliceComparison
import all JainFirst.Analysis.SpatialChartMixedDifferential
import all JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition
import all JainFirst.GluingSpliceComparison

/-! Splice the actual nonlinear component fibres after aligning their
zero-displacement derivatives in the common stationary chord chart. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti TauCeti.Floer
open JainFirst.Analysis
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open JainFirst.Floer JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 120000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {δ : ℝ} {P : Bool → ℝ → Submodule ℝ E}

local notation "Point" => (ℝ × ℝ)
local notation "Chart" => PartialDiffeomorph I 𝓘(ℝ,E) M E ∞

omit [IsManifold I ∞ M] in
/-- A spatial fibre can also be differentiated at the two actual edges.
Only its base point is held fixed. The derivative is the same native frame. -/
theorem hasFDerivAt_coordinateTube_fibre
    (T : SpatialStripTube I (M := M) δ P) (ψ : Chart) {z : Point} (_hz : z ∈ closedStrip)
    {x : E} (hx : x ∈ ball 0 T.radius) (hy : T.tube (z,x) ∈ ψ.source) :
    HasFDerivAt (fun v : E ↦ T.coordinateTube ψ (z,v))
      (T.coordinateTubeFibreEquiv ψ z x hx hy).toContinuousLinearMap x := by
  let f (v : E) := T.tube (z,v)
  have hArgs : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Point × E) ∞ (fun v : E ↦ (z,v)) :=
    (contDiff_const.prodMk contDiff_id).contMDiff
  have hF : ContMDiffOn 𝓘(ℝ,E) I ∞ f (ball 0 T.radius) :=
    T.tube_smooth.comp hArgs.contMDiffOn (fun _ hv ↦ ⟨_hz,hv⟩)
  have hf := (hF x hx).contMDiffAt (isOpen_ball.mem_nhds hx)
  have hψ := (ψ.contMDiffOn (f x) hy).contMDiffAt (ψ.open_source.mem_nhds hy)
  have hD : DifferentiableAt ℝ (ψ ∘ f) x := (hψ.comp x hf).contDiffAt.differentiableAt (by simp)
  have hd : (T.tube_frame z x hx).symm.toContinuousLinearMap = mfderiv 𝓘(ℝ,E) I f x :=
    ContinuousLinearMap.ext (T.tube_frame_symm z x hx)
  have hread : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ ∘ f) x = fderiv ℝ (ψ ∘ f) x := by
    rw [mfderiv_eq_fderiv]
    exact ContinuousLinearMap.ext fun _ ↦ rfl
  have h := hread.symm.trans (mfderiv_comp x (hψ.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)))
  erw [← partialChartFrame_toContinuousLinearMap ψ (T.tube (z,x)) hy,← hd] at h
  change HasFDerivAt (ψ ∘ f)
    ((partialChartFrame ψ (T.tube (z,x)) hy).toContinuousLinearMap.comp
      (T.tube_frame z x hx).symm.toContinuousLinearMap) x
  rw [← h]
  exact hD.hasFDerivAt

end JainFirst.NativeInterface.V2.SpatialStripTube

namespace JainFirst.Floer.V4

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 120000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M]
  {σ : SmoothTwoForm I M} {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E}

local notation "Point" => (ℝ × ℝ)
local notation "Chart" => PartialDiffeomorph I 𝓘(ℝ,E) M E ∞
local notation "Endo" => (E →L[ℝ] E)

/-- The actual zero-displacement fibre Jacobians of the inverse-flow
component tubes in the chosen stationary chord chart. -/
@[expose] def chordFibreJacobian
    (A : StripData (I := I) σ) (hσ : σ.IsNondegenerate) (ψ : Chart)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (ℓ : ℝ) (z : Point) : Endo × Endo :=
  (chartFibreFDeriv ((S.undoHamiltonian A hσ).coordinateTube ψ) (z + (ℓ,0)) 0,
    chartFibreFDeriv ((T.undoHamiltonian A hσ).coordinateTube ψ) (z - (ℓ,0)) 0)

/-- The frame used in the spliced neck, computed from the two component
fibre Jacobians. -/
@[expose] def chordSplicedFibreJacobian
    (A : StripData (I := I) σ) (hσ : σ.IsNondegenerate) (ψ : Chart)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (ℓ : ℝ) (z : Point) : Endo :=
  pregluingCutoff z.1 • ((chordFibreJacobian A hσ ψ S T ℓ z).1.comp eL.toContinuousLinearMap) +
    pregluingCutoff (-z.1) • ((chordFibreJacobian A hσ ψ S T ℓ z).2.comp eR.toContinuousLinearMap)

/-- Read both actual nonlinear component fibres in the common chord chart.
The displacement is transported by the exact differentiated chart maps. -/
@[expose] def chordSplicedCoordinate
    (A : StripData (I := I) σ) (hσ : σ.IsNondegenerate) (ψ : Chart)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (ℓ : ℝ) (z : Point) (x : E) : E :=
  let K := chordFibreJacobian A hσ ψ S T ℓ z
  let y := chordSplicedFibreJacobian A hσ ψ S T eL eR ℓ z x
  pregluingCutoff z.1 • (S.undoHamiltonian A hσ).coordinateTube ψ ((z + (ℓ,0)),K.1.inverse y) +
    pregluingCutoff (-z.1) • (T.undoHamiltonian A hσ).coordinateTube ψ ((z - (ℓ,0)),K.2.inverse y)

/-- Undoing the Hamiltonian on each component, splicing, and flowing forward
gives a physical displacement of the actual preglued map. -/
@[expose] def chordFlowSplicedTube
    (A : StripData (I := I) σ) (hσ : σ.IsNondegenerate) (ψ : Chart)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (ℓ : ℝ) (w : Point × E) : M :=
  if w.1.1 ≤ -1 then S.tube (w.1 + (ℓ,0),eL w.2) else
    if 1 ≤ w.1.1 then T.tube (w.1 - (ℓ,0),eR w.2) else
      chordFlowChartTube A ψ (w.1.2,chordSplicedCoordinate A hσ ψ S T eL eR ℓ w.1 w.2)

@[simp] theorem chordFlowSplicedTube_left
    (A : StripData (I := I) σ) (hσ : σ.IsNondegenerate) (ψ : Chart)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (ℓ : ℝ) {z : Point} (x : E) (hz : z.1 ≤ -1) :
    chordFlowSplicedTube A hσ ψ S T eL eR ℓ (z,x) = S.tube (z + (ℓ,0),eL x) := by
  simp only [chordFlowSplicedTube,ite_eq_left hz]

@[simp] theorem chordFlowSplicedTube_right
    (A : StripData (I := I) σ) (hσ : σ.IsNondegenerate) (ψ : Chart)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (ℓ : ℝ) {z : Point} (x : E) (hz : 1 ≤ z.1) :
    chordFlowSplicedTube A hσ ψ S T eL eR ℓ (z,x) = T.tube (z - (ℓ,0),eR x) := by
  have hz' : ¬ z.1 ≤ -1 := by linarith
  simp only [chordFlowSplicedTube,ite_eq_right hz',ite_eq_left hz]

theorem chordSplicedCoordinate_zero
    (A : StripData (I := I) σ) (hσ : σ.IsNondegenerate) (ψ : Chart)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (ℓ : ℝ) (z : Point) :
    chordSplicedCoordinate A hσ ψ S T eL eR ℓ z 0 =
      preglue (fun _ ↦ 0) (fun w ↦ (S.undoHamiltonian A hσ).coordinateTube ψ (w,0)) (fun w ↦ (T.undoHamiltonian A hσ).coordinateTube ψ (w,0)) ℓ z := by
  simp only [chordSplicedCoordinate,map_zero,preglue,sub_zero,zero_add]

/-- The two splice cutoffs have sum one. If each shifted zero Jacobian is
near the identity, so is their actual convex interpolation. -/
theorem norm_chordSplicedFibreJacobian_sub_id_le
    (A : StripData (I := I) σ) (hσ : σ.IsNondegenerate) (ψ : Chart)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (ℓ : ℝ) (z : Point) {ε : ℝ}
    (hL : ‖(chordFibreJacobian A hσ ψ S T ℓ z).1.comp eL.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ ≤ ε)
    (hR : ‖(chordFibreJacobian A hσ ψ S T ℓ z).2.comp eR.toContinuousLinearMap - ContinuousLinearMap.id ℝ E‖ ≤ ε) :
    ‖chordSplicedFibreJacobian A hσ ψ S T eL eR ℓ z - ContinuousLinearMap.id ℝ E‖ ≤ ε := by
  let a := pregluingCutoff z.1
  let b := pregluingCutoff (-z.1)
  have hab : a + b = 1 := by dsimp [a,b]; rw [StripGluing.cutoff_neg]; ring
  have ha : 0 ≤ a := pregluingCutoff_nonneg _
  have hb : 0 ≤ b := pregluingCutoff_nonneg _
  let D := chordFibreJacobian A hσ ψ S T ℓ z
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

/-- The fibre derivative of the genuine nonlinear splice is exactly the
interpolated frame, even at either strip edge. -/
theorem hasFDerivAt_chordSplicedCoordinate_zero
    (A : StripData (I := I) σ) (hσ : σ.IsNondegenerate) (ψ : Chart)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (ℓ : ℝ) {z : Point} (hz : z ∈ closedStrip)
    (hL : (S.undoHamiltonian A hσ).tube ((z + (ℓ,0)),0) ∈ ψ.source)
    (hR : (T.undoHamiltonian A hσ).tube ((z - (ℓ,0)),0) ∈ ψ.source) :
    HasFDerivAt (chordSplicedCoordinate A hσ ψ S T eL eR ℓ z)
      (chordSplicedFibreJacobian A hσ ψ S T eL eR ℓ z) 0 := by
  let U := S.undoHamiltonian A hσ
  let V := T.undoHamiltonian A hσ
  let K := chordFibreJacobian A hσ ψ S T ℓ z
  let B := chordSplicedFibreJacobian A hσ ψ S T eL eR ℓ z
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
  have h₀ : HasFDerivAt (fun x ↦ (S.undoHamiltonian A hσ).coordinateTube ψ ((z + (ℓ,0)),A₀ x)) B 0 := by
    rw [← hC₀]
    have hd : HasFDerivAt (fun x : E ↦ U.coordinateTube ψ (z + (ℓ,0),x))
        kL.toContinuousLinearMap (A₀ 0) := by
      simpa only [map_zero] using hDL
    exact hd.comp 0 A₀.hasFDerivAt
  have h₁ : HasFDerivAt (fun x ↦ (T.undoHamiltonian A hσ).coordinateTube ψ ((z - (ℓ,0)),A₁ x)) B 0 := by
    rw [← hC₁]
    have hd : HasFDerivAt (fun x : E ↦ V.coordinateTube ψ (z - (ℓ,0),x))
        kR.toContinuousLinearMap (A₁ 0) := by
      simpa only [map_zero] using hDR
    exact hd.comp 0 A₁.hasFDerivAt
  have h := (h₀.const_smul (pregluingCutoff z.1)).add (h₁.const_smul (pregluingCutoff (-z.1)))
  have he : pregluingCutoff z.1 + pregluingCutoff (-z.1) = 1 := by rw [StripGluing.cutoff_neg]; ring
  rw [← add_smul,he,one_smul] at h
  exact h

/-- In the stationary chart, the entire fibre splice preserves a common
linear trace plane for which both actual nonlinear charts have the trace. -/
theorem chordSplicedCoordinate_mem_plane
    (A : StripData (I := I) σ) (hσ : σ.IsNondegenerate) (ψ : Chart)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (ℓ : ℝ) (z : Point) (x : E)
    (B : Submodule ℝ E)
    (hL : (S.undoHamiltonian A hσ).coordinateTube ψ ((z + (ℓ,0)),(chordFibreJacobian A hσ ψ S T ℓ z).1.inverse
      (chordSplicedFibreJacobian A hσ ψ S T eL eR ℓ z x)) ∈ B)
    (hR : (T.undoHamiltonian A hσ).coordinateTube ψ ((z - (ℓ,0)),(chordFibreJacobian A hσ ψ S T ℓ z).2.inverse
      (chordSplicedFibreJacobian A hσ ψ S T eL eR ℓ z x)) ∈ B) :
    chordSplicedCoordinate A hσ ψ S T eL eR ℓ z x ∈ B :=
  B.add_mem (B.smul_mem _ hL) (B.smul_mem _ hR)

end JainFirst.Floer.V4
