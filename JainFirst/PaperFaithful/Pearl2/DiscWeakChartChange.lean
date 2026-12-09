module

public import JainFirst.BoundaryBootstrapRemoval
public import TauCeti.Analysis.Complex.CauchyRiemann.Weak.TargetChange
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-! The homogeneous weak disc equation in two smooth target charts
represents the same geometric equation, including on a half-disc. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem chartTransition_intertwines (J : SmoothAlmostComplexStructure I M)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (χ : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞)
    {m : M} (hψ : m ∈ ψ.source) (hχ : m ∈ χ.source) :
    let T := (ψ.symm.trans χ : V → W)
    (J.chartPushforward χ.toOpenPartialHomeomorph (χ m)).comp (fderiv ℝ T (ψ m)) =
      (fderiv ℝ T (ψ m)).comp (J.chartPushforward ψ.toOpenPartialHomeomorph (ψ m)) := by
  let T := ψ.symm.trans χ
  have hψm := ψ.mdifferentiableAt (by simp) hψ
  have hψs := ψ.symm.mdifferentiableAt (by simp) (ψ.map_source hψ)
  have hχm := χ.mdifferentiableAt (by simp) hχ
  have hχs := χ.symm.mdifferentiableAt (by simp) (χ.map_source hχ)
  have hm : ψ.symm.toPartialEquiv (ψ.toPartialEquiv m) = m := ψ.left_inv hψ
  let A : E →L[ℝ] V := mfderiv I 𝓘(ℝ, V) ψ m
  let Ainv : V →L[ℝ] E := mfderiv 𝓘(ℝ, V) I ψ.symm (ψ m)
  let B : E →L[ℝ] W := mfderiv I 𝓘(ℝ, W) χ m
  let C : V →L[ℝ] W := fderiv ℝ T (ψ m)
  let Cψ := J.chartPushforward ψ.toOpenPartialHomeomorph (ψ m)
  let Cχ := J.chartPushforward χ.toOpenPartialHomeomorph (χ m)
  let Jm : E →L[ℝ] E := J.toEndomorphism m
  have hAt : MDifferentiableAt I 𝓘(ℝ, W) χ (ψ.symm.toPartialEquiv (ψ.toPartialEquiv m)) :=
    hm.symm ▸ hχm
  have hCC : C = B.comp Ainv := by
    have h := mfderiv_comp (ψ m) hAt hψs
    rw [← PartialDiffeomorph.coe_trans, mfderiv_eq_fderiv] at h
    change C = (mfderiv I 𝓘(ℝ, W) χ (ψ.symm.toPartialEquiv (ψ.toPartialEquiv m)) :
      E →L[ℝ] W).comp Ainv at h
    rwa [hm] at h
  have hleft (v : E) : C (A v) = B v := by
    rw [hCC, ContinuousLinearMap.comp_apply]
    exact congrArg B (ψ.mfderiv_symm_apply_mfderiv_apply (by simp) hψ v)
  have hright (w : V) : A (Ainv w) = w := by
    have h := ψ.mfderiv_apply_mfderiv_symm_apply (by simp) (ψ.map_source hψ) w
    change (mfderiv I 𝓘(ℝ, V) ψ (ψ.symm.toPartialEquiv (ψ.toPartialEquiv m)) :
      E →L[ℝ] V) (Ainv w) = w at h
    rwa [hm] at h
  have hA (v : E) : Cψ (A v) = A (Jm v) := by
    have h := (J.toContMDiff ⊤).mfderiv_comp_toEndomorphism ψ.toOpenPartialHomeomorph hψ hψm hψs
    simp only [SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply,
      SmoothAlmostComplexStructure.toContMDiff_chartPushforward,
      PartialDiffeomorph.toFun'_toOpenPartialHomeomorph] at h
    change A.comp Jm = Cψ.comp A at h
    exact congrArg (fun L : E →L[ℝ] V ↦ L v) h.symm
  have hB (v : E) : Cχ (B v) = B (Jm v) := by
    have h := (J.toContMDiff ⊤).mfderiv_comp_toEndomorphism χ.toOpenPartialHomeomorph hχ hχm hχs
    simp only [SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply,
      SmoothAlmostComplexStructure.toContMDiff_chartPushforward,
      PartialDiffeomorph.toFun'_toOpenPartialHomeomorph] at h
    change B.comp Jm = Cχ.comp B at h
    exact congrArg (fun L : E →L[ℝ] W ↦ L v) h.symm
  apply ContinuousLinearMap.ext
  intro w
  let v := Ainv w
  have hv : A v = w := hright w
  change Cχ (C w) = C (Cψ w)
  calc
    _ = Cχ (B v) := by rw [← hv, hleft]
    _ = B (Jm v) := hB v
    _ = C (A (Jm v)) := (hleft _).symm
    _ = C (Cψ (A v)) := congrArg C (hA v).symm
    _ = _ := congrArg (C ∘ Cψ) hv

/-- The actual homogeneous equation in a chart can be moved to a second
chart wherever both charts contain the physical image. -/
theorem weakDiscEquation_changeTargetChart [CompleteSpace W] (J : SmoothAlmostComplexStructure I M)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) (χ : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞)
    {p : ℝ≥0∞} {S : Set ℂ} {u : ℂ → M} (hψ : MapsTo u S ψ.source) (hχ : MapsTo u S χ.source)
    (hw : IsWeakCauchyRiemannOn p S (fun _ ↦ J.chartPushforward ψ.toOpenPartialHomeomorph)
      (fun _ _ ↦ 0) (ψ ∘ u)) :
    IsWeakCauchyRiemannOn p S (fun _ ↦ J.chartPushforward χ.toOpenPartialHomeomorph)
      (fun _ _ ↦ 0) (χ ∘ u) := by
  let T := ψ.symm.trans χ
  have hT (z : ℂ) (hz : z ∈ S) : ψ (u z) ∈ T.source := by
    rw [PartialDiffeomorph.trans_source]
    refine ⟨ψ.map_source (hψ hz), ?_⟩
    change ψ.symm.toPartialEquiv (ψ.toPartialEquiv (u z)) ∈ χ.source
    have h : ψ.symm.toPartialEquiv (ψ.toPartialEquiv (u z)) = u z := ψ.left_inv (hψ hz)
    rw [h]
    exact hχ hz
  have hTeq (z : ℂ) (hz : z ∈ S) : T (ψ (u z)) = χ (u z) := by
    exact congrArg χ (ψ.left_inv (hψ hz))
  have ht := contMDiffOn_iff_contDiffOn.1 (T.contMDiffOn.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp))
  refine (hw.contDiffOn_comp_of_intertwine
    (J' := fun _ ↦ J.chartPushforward χ.toOpenPartialHomeomorph) (η' := fun _ _ ↦ 0)
    T.open_source ht hT ?_ (Eventually.of_forall fun _ ↦ (map_zero _).symm)).congr hTeq
  filter_upwards [ae_restrict_mem measurableSet_interior] with z hz
  change (J.chartPushforward χ.toOpenPartialHomeomorph (T (ψ (u z)))).comp
    (fderiv ℝ T (ψ (u z))) = _
  rw [hTeq z (interior_subset hz)]
  exact chartTransition_intertwines J ψ χ (hψ (interior_subset hz)) (hχ (interior_subset hz))

end JainFirst.Floer
