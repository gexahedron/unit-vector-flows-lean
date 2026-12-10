module

public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformTube
import all JainFirst.Pairwise.CobordismFixedBoundaryRetraction

/-!
# Retaining the full nonlinear frame law of the uniform continuation tubes

The existing uniform-tube existence theorem retains the value and first fibre
jet at zero.  The common recipe used in its proof has a stronger exact law:
its readout depends on the frame and the fibre value only through their
physical displacement.  This file exposes that law on every fibre value and
repeats the existing geometric constructor with the law in its conclusion.
No statement about continuity in the neck parameter is assumed or asserted.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative exists_compact_fiberDerivative_radius)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

section Naturality

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The complete nonlinear readout depends on a frame and a fibre value only
through the physical displacement.  Time and centre position are retained. -/
def FullFibreReadoutNatural
    (readout : CobordismFixedBoundaryFeatures E W × E → W) : Prop :=
  ∀ (f g : CobordismFixedBoundaryFeatures E W) (v w : E),
    f.1 = g.1 → f.2.1 = g.2.1 → f.2.2 v = g.2.2 w →
      readout (f, v) = readout (g, w)

/-- Both boundary bends of the actual ambient tube read the same physical
displacement; this equality holds on the whole fibre, including nonzero values. -/
theorem ambientTube_eq_of_displacement_eq (ρ₀ ρ₁ : W → W)
    (f g : CobordismFixedBoundaryFeatures E W) (v w : E)
    (ht : f.1 = g.1) (hx : f.2.1 = g.2.1) (hd : f.2.2 v = g.2.2 w) :
    cobordismFixedBoundaryAmbientTube ρ₀ ρ₁ (f, v) =
      cobordismFixedBoundaryAmbientTube ρ₀ ρ₁ (g, w) := by
  simp only [cobordismFixedBoundaryAmbientTube, ht, hx, hd]

/-- The target retraction preserves the whole-fibre displacement law. -/
theorem fullFibreReadoutNatural_retracted (ρ ρ₀ ρ₁ : W → W) :
    FullFibreReadoutNatural (ρ ∘ cobordismFixedBoundaryAmbientTube (E := E) ρ₀ ρ₁) := by
  intro f g v w ht hx hd
  exact congrArg ρ (ambientTube_eq_of_displacement_eq ρ₀ ρ₁ f g v w ht hx hd)

/-- A change of fibre coordinates is exact whenever its frame composition is
exact.  It is not inferred from agreement of derivatives at zero. -/
theorem FullFibreReadoutNatural.change_frame
    {readout : CobordismFixedBoundaryFeatures E W × E → W}
    (h : FullFibreReadoutNatural readout) (t : ℝ) (x : W)
    (A B : E →L[ℝ] W) (g : E →L[ℝ] E) (hcomp : A.comp g = B) (v : E) :
    readout ((t, x, A), g v) = readout ((t, x, B), v) := by
  apply h (t, x, A) (t, x, B) (g v) v rfl rfl
  exact congrArg (fun L : E →L[ℝ] W ↦ L v) hcomp

end Naturality

section Geometry

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- The existing uniform native tube constructor with its full nonlinear
physical-displacement law retained.  The radius, readout, actual target and
both boundary retractions are still chosen once before every centre/frame. -/
theorem exists_uniformCompactNativeTube_natural
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ M) (j₁ : SmoothEmbedding I₁ I ∞ N₁ M)
    {KF : Set (CobordismFixedBoundaryFeatures E W)} (hKF : IsCompact KF)
    (hKFact : ∀ f ∈ KF, ActualFrameFeature i f)
    {Λ : ℝ} (hΛ : ∀ f ∈ KF, ‖f.2.2‖ ≤ Λ)
    {K₀ K₁ : Set W} (hK₀ : IsCompact K₀) (hK₀i : K₀ ⊆ range (i ∘ j₀))
    (hK₁ : IsCompact K₁) (hK₁i : K₁ ⊆ range (i ∘ j₁)) [Nonempty M] [Nonempty N₀] [Nonempty N₁] :
    ∃ (r : ℝ) (readout : CobordismFixedBoundaryFeatures E W × E → W),
      0 < r ∧ ContDiff ℝ ∞ readout ∧ FullFibreReadoutNatural readout ∧
      (∀ f ∈ KF, fiberDerivative readout (f, 0) = f.2.2 ∧ readout (f, 0) = f.2.1) ∧
      ∀ (center : C(Square, M)) (A : C(Square, E →L[ℝ] W))
        (e : ∀ q, E ≃L[ℝ] TangentSpace I (center q))
        (_hA : ∀ q v, A q v = mfderiv I 𝓘(ℝ, W) i (center q) (e q v))
        (_hF : ∀ q, cobordismFixedBoundaryFeature i center A q ∈ KF)
        (_h₀ : ∀ s, i (center (s, chordStart)) ∈ K₀)
        (_h₁ : ∀ s, i (center (s, chordFinish)) ∈ K₁),
        ∃ T : CobordismFixedBoundaryCompactTube i j₀ j₁ center A,
          T.radius = r ∧ T.smoothReadout = readout := by
  let e₀ := compAmbientEmbedding i j₀
  let e₁ := compAmbientEmbedding i j₁
  have he₀ : ⇑e₀ = i ∘ j₀ := coe_compAmbientEmbedding i j₀
  have he₁ : ⇑e₁ = i ∘ j₁ := coe_compAmbientEmbedding i j₁
  -- the compact set of positions
  let KX : Set W := (fun f : CobordismFixedBoundaryFeatures E W ↦ f.2.1) '' KF
  have hKX : IsCompact KX := hKF.image (continuous_fst.comp continuous_snd)
  have hKXi : KX ⊆ range i := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨x, hx, -⟩ := hKFact f hf
    exact ⟨x, hx⟩
  obtain ⟨U, r, ρ, hU, hX, hr, hir, hρ, hρr⟩ :=
    exists_cobordismFixedBoundary_ambientRetraction_readout i hKX hKXi
  obtain ⟨U₀, r₀, ρ₀, hU₀, hx₀, _, hir₀, hρ₀, hρr₀⟩ :=
    exists_cobordismFixedBoundary_ambientRetraction_readout e₀ hK₀ (he₀ ▸ hK₀i)
  obtain ⟨U₁, r₁, ρ₁, hU₁, hx₁, _, hir₁, hρ₁, hρr₁⟩ :=
    exists_cobordismFixedBoundary_ambientRetraction_readout e₁ hK₁ (he₁ ▸ hK₁i)
  let C := cobordismFixedBoundaryAmbientTube (E := E) ρ₀ ρ₁
  have hC : ContDiff ℝ ∞ C := contDiff_cobordismFixedBoundaryAmbientTube hρ₀ hρ₁
  let F : CobordismFixedBoundaryFeatures E W × E → W := ρ ∘ C
  have hF : ContDiff ℝ ∞ F := hρ.comp hC
  -- the uniform radius keeping the ambient tube in the retraction domain
  obtain ⟨d, hd, hcU⟩ := exists_uniformBall_of_compact hKF hC.continuous hU
    (fun f hf ↦ by
      change cobordismFixedBoundaryAmbientTube ρ₀ ρ₁ (f, 0) ∈ U
      rw [cobordismFixedBoundaryAmbientTube_zero]
      exact hX ⟨f, hf, rfl⟩)
  -- the uniform radius keeping the affine boundary displacements in the side domains
  obtain ⟨ε₀, hε₀, hth₀⟩ := hK₀.exists_thickening_subset_open hU₀ hx₀
  obtain ⟨ε₁, hε₁, hth₁⟩ := hK₁.exists_thickening_subset_open hU₁ hx₁
  let Λ' := max Λ 0 + 1
  have hΛ' : 0 < Λ' := by positivity
  let d₀ := ε₀ / Λ'
  let d₁ := ε₁ / Λ'
  have hd₀ : 0 < d₀ := div_pos hε₀ hΛ'
  have hd₁ : 0 < d₁ := div_pos hε₁ hΛ'
  have hAff {K' U' : Set W} {ε : ℝ} (hth : thickening ε K' ⊆ U') {x : W} (hx : x ∈ K')
      {L : E →L[ℝ] W} (hL : ‖L‖ ≤ Λ) {v : E} (hv : v ∈ ball (0 : E) (ε / Λ')) :
      x + L v ∈ U' := by
    apply hth
    refine mem_thickening_iff.mpr ⟨x, hx, ?_⟩
    rw [dist_eq_norm, add_sub_cancel_left]
    have hv' : ‖v‖ < ε / Λ' := by simpa using hv
    calc ‖L v‖ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
      _ ≤ Λ' * ‖v‖ := mul_le_mul_of_nonneg_right
          (hL.trans ((le_max_left Λ 0).trans (le_add_of_nonneg_right zero_le_one)))
          (norm_nonneg v)
      _ < Λ' * (ε / Λ') := mul_lt_mul_of_pos_left hv' hΛ'
      _ = ε := by field_simp
  -- the fibre derivative at the centre of every actual feature is its matrix
  have hD (f : CobordismFixedBoundaryFeatures E W) (hf : f ∈ KF) :
      fiberDerivative F (f, 0) = f.2.2 := by
    obtain ⟨x, hx, e, he⟩ := hKFact f hf
    have hg := hasFDerivAt_cobordismFixedBoundaryAmbientTube_zero (E := E) hρ₀ hρ₁ f
    change HasFDerivAt (fun v : E ↦ C (f, v)) f.2.2 0 at hg
    have hzero : C (f, 0) = f.2.1 := cobordismFixedBoundaryAmbientTube_zero ρ₀ ρ₁ f
    have hdρ := (hρ.differentiable (by simp) (C (f, 0))).hasFDerivAt
    have hcomp := hdρ.comp (0 : E) hg
    have heq : (fderiv ℝ ρ (C (f, 0))).comp f.2.2 = f.2.2 := by
      ext v
      rw [ContinuousLinearMap.comp_apply, hzero, he, ← hx]
      exact cobordismFixedBoundary_ambientRetraction_tangent i hU r hir ρ hρ hρr
        (hx ▸ hX ⟨f, hf, rfl⟩) (e v)
    rw [heq] at hcomp
    exact (hasFDerivAt_fiberDerivative F (hF.differentiable (by simp) (f, 0))).unique hcomp
  have hInj (f : CobordismFixedBoundaryFeatures E W) (hf : f ∈ KF) : Injective f.2.2 := by
    obtain ⟨x, -, e, he⟩ := hKFact f hf
    intro v w h
    apply e.injective
    apply i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) x
    rwa [← he, ← he]
  obtain ⟨b, hb, C₀, -, hquant⟩ := exists_compact_fiberDerivative_radius F hKF hF
    (fun f hf ↦ by rw [hD f hf]; exact hInj f hf)
  let rad := min b (min d (min d₀ d₁))
  have hrad : 0 < rad := lt_min hb (lt_min hd (lt_min hd₀ hd₁))
  have hbd : rad ≤ b := min_le_left _ _
  have hdd : rad ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hdd₀ : rad ≤ d₀ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdd₁ : rad ≤ d₁ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨rad, F, hrad, hF, fullFibreReadoutNatural_retracted ρ ρ₀ ρ₁,
    fun f hf ↦ ⟨hD f hf, ?_⟩, fun center A e hA hFeat hB₀ hB₁ ↦ ?_⟩
  · obtain ⟨x, hx, -⟩ := hKFact f hf
    have hz : C (f, 0) = f.2.1 := cobordismFixedBoundaryAmbientTube_zero ρ₀ ρ₁ f
    change ρ (C (f, 0)) = f.2.1
    rw [hz, hρr (hX ⟨f, hf, rfl⟩)]
    change i (r f.2.1) = f.2.1
    rw [← hx, hir]
  let X : C(Square, W) := ⟨i ∘ center, i.contMDiff.continuous.comp center.continuous⟩
  let X₀ : C(ChordInterval, W) :=
    ⟨fun q ↦ X (q, chordStart), X.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let X₁ : C(ChordInterval, W) :=
    ⟨fun q ↦ X (q, chordFinish), X.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let feature := cobordismFixedBoundaryFeature i center A
  have hX' (q : Square) : X q ∈ U := hX ⟨feature q, hFeat q, rfl⟩
  let c : Square × E → W := fun p ↦ C (feature p.1, p.2)
  have hc : Continuous c :=
    hC.continuous.comp ((feature.continuous.comp continuous_fst).prodMk continuous_snd)
  have hzero (q : Square) : c (q, 0) = X q := cobordismFixedBoundaryAmbientTube_zero _ _ _
  let aff₀ : ChordInterval × E → W := fun p ↦ X₀ p.1 + A (p.1, chordStart) p.2
  let aff₁ : ChordInterval × E → W := fun p ↦ X₁ p.1 + A (p.1, chordFinish) p.2
  have hAnorm (q : Square) : ‖A q‖ ≤ Λ := hΛ (feature q) (hFeat q)
  have ha₀U (q : ChordInterval) (v : E) (hv : v ∈ ball (0 : E) rad) : aff₀ (q, v) ∈ U₀ :=
    hAff hth₀ (hB₀ q) (hAnorm _) (ball_subset_ball hdd₀ hv)
  have ha₁U (q : ChordInterval) (v : E) (hv : v ∈ ball (0 : E) rad) : aff₁ (q, v) ∈ U₁ :=
    hAff hth₁ (hB₁ q) (hAnorm _) (ball_subset_ball hdd₁ hv)
  have hrc (q : Square) (v : E) (hv : v ∈ ball 0 rad) : c (q, v) ∈ U :=
    hcU (feature q) (hFeat q) v (ball_subset_ball hdd hv)
  let tube : Square × E → M := r ∘ c
  have hfR (q : Square) (v : E) (hv : v ∈ ball 0 rad) : i (tube (q, v)) = F (feature q, v) :=
    (hρr (hrc q v hv)).symm
  refine ⟨{
    radius := rad
    radius_pos := hrad
    tube := tube
    smoothReadout := F
    readout_smooth := hF
    tube_continuous := hr.continuousOn.comp hc.continuousOn (fun p hp ↦ hrc p.1 p.2 hp.2)
    fiber_smooth := ?_
    physical_smooth := ?_
    center_eq := fun q ↦ by change r (c (q, 0)) = _; rw [hzero]; exact hir _
    exact_readout := hfR
    center_deriv := fun q ↦ hD (feature q) (hFeat q)
    fiber_injective := ?_
    readout_deriv_injective := ?_
    lower_exact := ?_
    upper_exact := ?_
  }, rfl, rfl⟩
  · intro q
    have hqc : ContDiff ℝ ∞ (fun v : E ↦ c (q, v)) := by
      change ContDiff ℝ ∞ (C ∘ fun v : E ↦ (feature q, v))
      exact hC.comp ((contDiff_const (c := feature q)).prodMk contDiff_id)
    exact hr.comp hqc.contDiffOn.contMDiffOn (fun v hv ↦ hrc q v hv)
  · intro hAs hu
    have ht : ContDiffOn ℝ ∞ (fun w : Point ↦ (chordParameter w.2).val) closedStrip := by
      refine contDiff_snd.contDiffOn.congr fun w hw ↦ ?_
      exact congrArg Subtype.val (projIcc_of_mem zero_le_one hw)
    have hx : ContDiffOn ℝ ∞ (i ∘ stripMap center) closedStrip :=
      (i.contMDiff.comp_contMDiffOn hu).contDiffOn
    have hg : ContDiffOn ℝ ∞ (fun w : Point ↦ feature (stripParameter w.1, chordParameter w.2))
        closedStrip := ht.prodMk (hx.prodMk hAs)
    have hm : MapsTo (Prod.fst : Point × E → Point) (closedStrip ×ˢ ball 0 rad) closedStrip :=
      fun _ hw ↦ hw.1
    have hq : ContDiffOn ℝ ∞
        (fun p : Point × E ↦ (feature (stripParameter p.1.1, chordParameter p.1.2), p.2))
        (closedStrip ×ˢ ball 0 rad) :=
      (hg.comp contDiff_fst.contDiffOn hm).prodMk contDiff_snd.contDiffOn
    exact hr.comp (hC.comp_contDiffOn hq).contMDiffOn
      (fun p hp ↦ hrc (stripParameter p.1.1, chordParameter p.1.2) p.2 hp.2)
  · intro q v hv w hw heq
    exact (hquant (feature q) (hFeat q)).1 (ball_subset_ball hbd hv)
      (ball_subset_ball hbd hw) ((hfR q v hv).symm.trans ((congrArg i heq).trans (hfR q w hw)))
  · intro q v hv
    let L := fiberDerivative F (feature q, v)
    intro w w' heq
    have hn := ((hquant (feature q) (hFeat q)).2 v (ball_subset_ball hbd hv) (w - w')).2
    have hz : L (w - w') = 0 := by rw [map_sub, heq, sub_self]
    change ‖w - w'‖ ≤ C₀ * ‖L (w - w')‖ at hn
    rw [hz, norm_zero, mul_zero] at hn
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hn)
  · rintro q v hv x hx ⟨w, hw⟩
    have hxc : X₀ q = e₀ x := ((congrFun he₀ x).trans (congrArg i hx)).symm
    rw [← he₀] at hw
    have hxU : e₀ x ∈ U₀ := hxc ▸ hx₀ (hB₀ q)
    have hfix : ρ₀ (X₀ q) = X₀ q := by
      rw [hxc, hρr₀ hxU]
      change e₀ (r₀ (e₀ x)) = e₀ x
      rw [hir₀]
    have hTan : fderiv ℝ ρ₀ (X₀ q) (A (q, chordStart) v) = A (q, chordStart) v := by
      rw [hxc, hw]
      exact cobordismFixedBoundary_ambientRetraction_tangent e₀ hU₀ r₀ hir₀ ρ₀ hρ₀ hρr₀ hxU w
    have hC₀eq : c ((q, chordStart), v) = ρ₀ (aff₀ (q, v)) :=
      cobordismFixedBoundaryAmbientTube_lower _ _ _ _ _ hfix hTan
    refine ⟨r₀ (aff₀ (q, v)), ?_⟩
    change _ = r (c ((q, chordStart), v))
    rw [hC₀eq, hρr₀ (ha₀U q v hv)]
    change _ = r (e₀ (r₀ (aff₀ (q, v))))
    rw [he₀]
    exact (hir _).symm
  · rintro q v hv x hx ⟨w, hw⟩
    have hxc : X₁ q = e₁ x := ((congrFun he₁ x).trans (congrArg i hx)).symm
    rw [← he₁] at hw
    have hxU : e₁ x ∈ U₁ := hxc ▸ hx₁ (hB₁ q)
    have hfix : ρ₁ (X₁ q) = X₁ q := by
      rw [hxc, hρr₁ hxU]
      change e₁ (r₁ (e₁ x)) = e₁ x
      rw [hir₁]
    have hTan : fderiv ℝ ρ₁ (X₁ q) (A (q, chordFinish) v) = A (q, chordFinish) v := by
      rw [hxc, hw]
      exact cobordismFixedBoundary_ambientRetraction_tangent e₁ hU₁ r₁ hir₁ ρ₁ hρ₁ hρr₁ hxU w
    have hC₁eq : c ((q, chordFinish), v) = ρ₁ (aff₁ (q, v)) :=
      cobordismFixedBoundaryAmbientTube_upper _ _ _ _ _ hfix hTan
    refine ⟨r₁ (aff₁ (q, v)), ?_⟩
    change _ = r (c ((q, chordFinish), v))
    rw [hC₁eq, hρr₁ (ha₁U q v hv)]
    change _ = r (e₁ (r₁ (aff₁ (q, v))))
    rw [he₁]
    exact (hir _).symm


end Geometry

end JainFirst.Unconditional.ContinuationEquationContinuity
