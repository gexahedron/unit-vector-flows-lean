module

public import JainFirst.Pairwise.CobordismFixedBoundaryNativeProjection
public import JainFirst.Analysis.CompactFiberFirstJet
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-!
# Uniform inverse coordinates of the unchanged continuation tubes

The compact parameter set is fixed before the neck length. The inverse reads the
literal smooth ambient readout, and native point recovery is proved separately
from inversion of its projected displacement. No weighted-state existence is an
input of either theorem.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationNearbyCoordinates

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

variable {Z E W : Type}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- A compact family of genuine injective vertical differentials has a single
smooth displacement inverse. This theorem only inverts the projected ambient
displacement; the native equality is supplied by `exists_uniformNativeRecovery`.
The positive source radius may be prescribed before any member is selected. -/
theorem exists_uniformDisplacementInverse
    (F : Z × E → W) (hF : ContDiff ℝ ∞ F)
    {K : Set Z} (hK : IsCompact K)
    (hInj : ∀ a ∈ K, Injective (fiberDerivative F (a, 0)))
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ (U : Set Z) (Q : Z × W → E) (ρ : ℝ),
      IsOpen U ∧ K ⊆ U ∧ 0 < ρ ∧
      ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : W) ρ) ∧
      (∀ a ∈ K, Q (a, 0) = 0) ∧
      ∀ a ∈ K, ∀ b ∈ ball (0 : W) ρ,
        Q (a, b) ∈ ball (0 : E) r₀ ∧
        cobordismFixedBoundary_smoothLeftInverse (fiberDerivative F (a, 0))
            (F (a, Q (a, b)) - F (a, 0)) =
          cobordismFixedBoundary_smoothLeftInverse (fiberDerivative F (a, 0)) b := by
  let A (a : Z) := fiberDerivative F (a, 0)
  have hA : ContDiff ℝ ∞ A := by
    exact (((contDiff_infty_iff_fderiv.1 hF).2.clm_comp contDiff_const).comp
      (contDiff_id.prodMk contDiff_const))
  let U₀ : Set Z := {a | Injective (A a)}
  have hU₀ : IsOpen U₀ :=
    isOpen_cobordismFixedBoundary_injectiveOperator.preimage hA.continuous
  have hKU₀ : K ⊆ U₀ := hInj
  let L (a : Z) : W →L[ℝ] E := cobordismFixedBoundary_smoothLeftInverse (A a)
  have hL : ContDiffOn ℝ ∞ L U₀ :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp hA.contDiffOn
      (fun _ ha ↦ ha)
  let R (p : Z × W) : Z × E := (p.1, L p.1 p.2)
  have hR : ContDiffOn ℝ ∞ R (U₀ ×ˢ univ) :=
    contDiff_fst.contDiffOn.prodMk
      ((hL.comp contDiff_fst.contDiffOn
        (fun (p : Z × W) (hp : p ∈ U₀ ×ˢ (univ : Set W)) ↦ hp.1)).clm_apply
        contDiff_snd.contDiffOn)
  let d (p : Z × E) : W := F p - F (p.1, 0)
  have hd : ContDiff ℝ ∞ d := hF.sub (hF.comp (contDiff_fst.prodMk contDiff_const))
  let H (p : Z × E) : E := L p.1 (d p)
  have hH : ContDiffOn ℝ ∞ H (U₀ ×ˢ univ) :=
    (hL.comp contDiff_fst.contDiffOn
      (fun (p : Z × E) (hp : p ∈ U₀ ×ˢ (univ : Set E)) ↦ hp.1)).clm_apply hd.contDiffOn
  have hzero (a : Z) : H (a, 0) = 0 := by simp [H, d]
  have hD (a : Z) (ha : a ∈ K) : fiberDerivative H (a, 0) = 1 := by
    have hF₀ := hasFDerivAt_fiberDerivative F (p := (a, 0))
      (hF.differentiable (by simp) _)
    have haux : HasFDerivAt (fun v : E ↦ H (a, v)) ((L a).comp (A a)) 0 :=
      (L a).hasFDerivAt.comp 0 (hF₀.sub_const (F (a, 0)))
    have hh := hasFDerivAt_fiberDerivative H (p := (a, 0))
      ((hH.contDiffAt ((hU₀.prod isOpen_univ).mem_nhds
        ⟨hKU₀ ha, mem_univ _⟩)).differentiableAt (by simp))
    rw [hh.unique haux]
    exact ContinuousLinearMap.ext
      (cobordismFixedBoundary_smoothLeftInverse_left (A a) (hInj a ha))
  obtain ⟨e, _, _, _, _, _, _, hsrc, hsmall, he, hsmooth⟩ :=
    exists_compact_fibreCoordinateInverse H hK (hU₀.prod isOpen_univ) hH
      (fun _ hp ↦ ⟨hKU₀ hp.1, mem_univ _⟩) hzero hD hr₀
  let B := (U₀ ×ˢ univ) ∩ R ⁻¹' e.target
  have hB : IsOpen B :=
    hR.continuousOn.isOpen_inter_preimage (hU₀.prod isOpen_univ) e.open_target
  have hBK : K ×ˢ ({0} : Set W) ⊆ B := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    have hb' : b = 0 := hb
    subst b
    have hs : (a, (0 : E)) ∈ e.source := hsrc ⟨ha, mem_singleton _⟩
    have ht := e.map_source hs
    rw [he, hzero] at ht
    exact ⟨⟨hKU₀ ha, mem_univ _⟩, by simpa [R] using ht⟩
  obtain ⟨U, V, hU, hV, hKU, h0V, hUV⟩ :=
    generalized_tube_lemma hK isCompact_singleton hB hBK
  obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.1 (hV.mem_nhds (h0V rfl))
  have hUB : U ×ˢ ball (0 : W) ρ ⊆ B := fun _ hp ↦ hUV ⟨hp.1, hρV hp.2⟩
  let Q (p : Z × W) : E := (e.symm (R p)).2
  have hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : W) ρ) :=
    (hsmooth.comp (hR.mono (hUB.trans inter_subset_left))
      (fun _ hp ↦ (hUB hp).2)).snd
  refine ⟨U, Q, ρ, hU, hKU, hρ, hQ, ?_, ?_⟩
  · intro a ha
    have hs : (a, (0 : E)) ∈ e.source := hsrc ⟨ha, mem_singleton _⟩
    have hh := e.left_inv hs
    rw [he, hzero] at hh
    simpa [Q, R] using congrArg Prod.snd hh
  · intro a ha b hb
    let x := e.symm (R (a, b))
    have ht : R (a, b) ∈ e.target := (hUB ⟨hKU ha, hb⟩).2
    have hs : x ∈ e.source := e.map_target ht
    have hx : (x.1, H x) = R (a, b) := (he x).symm.trans (e.right_inv ht)
    have hfst : x.1 = a := congrArg Prod.fst hx
    have hx' : x = (a, Q (a, b)) := Prod.ext hfst rfl
    have hv : Q (a, b) ∈ ball (0 : E) r₀ := by
      have hh := (hsmall hs).2.2
      rwa [hx'] at hh
    refine ⟨hv, ?_⟩
    have hp := congrArg Prod.snd hx
    rw [hx'] at hp
    exact hp

variable {H M : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Exact inverse coordinates for every native tube in a compact readout family.
The geometric hypothesis is solely the actual center and tangent differential
of the same readout. The constants are chosen before a feature, a tube and a
nearby native point. The conclusion recovers that point in the unchanged tube. -/
theorem exists_uniformNativeRecovery
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W)
    (F : Z × E → W) (hF : ContDiff ℝ ∞ F)
    {K : Set Z} (hK : IsCompact K)
    (hActual : ∀ a ∈ K, ∃ x : M, F (a, 0) = i x ∧
      ∃ e : E ≃L[ℝ] TangentSpace I x,
        fiberDerivative F (a, 0) =
          (mfderiv I 𝓘(ℝ, W) i x).comp e.toContinuousLinearMap)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ (U : Set Z) (Q : Z × W → E) (ρ C : ℝ),
      IsOpen U ∧ K ⊆ U ∧ 0 < ρ ∧ 0 < C ∧
      ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : W) ρ) ∧
      (∀ a ∈ K, Q (a, 0) = 0) ∧
      (∀ a ∈ K, ∀ b ∈ ball (0 : W) ρ, ‖Q (a, b)‖ ≤ C * ‖b‖) ∧
      ∀ a ∈ K, ∀ (T : E → M) (x y : M), F (a, 0) = i x →
        (∀ v ∈ ball (0 : E) r₀, F (a, v) = i (T v)) →
        i y - i x ∈ ball (0 : W) ρ →
        Q (a, i y - i x) ∈ ball (0 : E) r₀ ∧
          T (Q (a, i y - i x)) = y := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let A (a : Z) := fiberDerivative F (a, 0)
  have hA : ContDiff ℝ ∞ A := by
    exact (((contDiff_infty_iff_fderiv.1 hF).2.clm_comp contDiff_const).comp
      (contDiff_id.prodMk contDiff_const))
  have hInj : ∀ a ∈ K, Injective (A a) := by
    intro a ha
    obtain ⟨x, _, e, he⟩ := hActual a ha
    change Injective (fiberDerivative F (a, 0))
    rw [he]
    exact (i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) x).comp e.injective
  let c (a : K) : M := (hActual a a.property).choose
  have hc (a : K) : F (a, 0) = i (c a) := (hActual a a.property).choose_spec.1
  have hcCont : Continuous c := i.isSmoothEmbedding.isEmbedding.isInducing.continuous_iff.2 (by
    have heq : i ∘ c = fun a : K ↦ F (a, 0) := funext fun a ↦ (hc a).symm
    rw [heq]
    exact hF.continuous.comp (continuous_subtype_val.prodMk continuous_const))
  let L (a : Z) : W →L[ℝ] E := cobordismFixedBoundary_smoothLeftInverse (A a)
  have hLCont : Continuous (fun a : K ↦ L a) :=
    (contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp hA.contDiffOn
      (fun _ ha ↦ hInj _ ha)).continuousOn.comp_continuous continuous_subtype_val
        (fun a ↦ a.property)
  have hP (a : K) : Injective ((L a).comp (mfderiv I 𝓘(ℝ, W) i (c a))) := by
    obtain ⟨e, he⟩ := (hActual a a.property).choose_spec.2
    have hl := cobordismFixedBoundary_smoothLeftInverse_left (A a) (hInj a a.property)
    intro v w hvw
    have he' (v : TangentSpace I (c a)) :
        A a (e.symm v) = mfderiv I 𝓘(ℝ, W) i (c a) v := by
      have hh := DFunLike.congr_fun he (e.symm v)
      change A a (e.symm v) =
        mfderiv I 𝓘(ℝ, W) i (c a) (e (e.symm v)) at hh
      simpa only [e.apply_symm_apply] using hh
    have hh : L a (A a (e.symm v)) = L a (A a (e.symm w)) := by
      rw [he', he']
      exact hvw
    rw [hl, hl] at hh
    exact e.symm.injective hh
  obtain ⟨ε, hε, huniq⟩ := exists_cobordismFixedBoundary_uniformNativeProjection
    i ⟨c, hcCont⟩ ⟨fun a ↦ L a, hLCont⟩ hP
  obtain ⟨U, Q, σ, hU, hKU, hσ, hQ, hzero, hproj⟩ :=
    exists_uniformDisplacementInverse F hF hK hInj hr₀
  let B : Set (K × W) := univ ×ˢ ball (0 : W) σ
  have hB : IsOpen B := isOpen_univ.prod isOpen_ball
  let v (p : K × W) : E := Q (p.1, p.2)
  have hv : ContinuousOn v B := hQ.continuousOn.comp
    (continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd).continuousOn
    (fun p hp ↦ ⟨hKU p.1.property, hp.2⟩)
  let d (p : K × W) : W := F (p.1, v p) - F (p.1, 0)
  have hd : ContinuousOn d B :=
    (hF.continuous.comp_continuousOn
      ((continuous_subtype_val.comp continuous_fst).continuousOn.prodMk hv)).sub
        (hF.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          continuous_const)).continuousOn
  let N := B ∩ d ⁻¹' ball (0 : W) ε
  have hN : IsOpen N := hd.isOpen_inter_preimage hB isOpen_ball
  have hN₀ : (univ : Set K) ×ˢ ({0} : Set W) ⊆ N := by
    rintro ⟨a, b⟩ ⟨_, hb⟩
    have hb' : b = 0 := hb
    subst b
    have hzero' : v (a, 0) = 0 := hzero a a.property
    refine ⟨⟨mem_univ _, mem_ball_self hσ⟩, ?_⟩
    change F (a, v (a, 0)) - F (a, 0) ∈ ball (0 : W) ε
    rw [hzero', sub_self]
    exact mem_ball_self hε
  obtain ⟨X, Y, _, hY, hX, h0Y, hXY⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hN hN₀
  obtain ⟨η, hη, hηY⟩ := Metric.mem_nhds_iff.1 (hY.mem_nhds (h0Y rfl))
  obtain ⟨C, hC, hbound⟩ := exists_fiberDifference_firstJet_bound
    Q U hU hσ hQ K hK hKU (r := σ / 2) (A := 0)
      (by positivity) (by linarith) le_rfl
  let ρ := min η (min (σ / 2) ε)
  have hρ : 0 < ρ := lt_min hη (lt_min (by positivity) hε)
  have hρhalf : ρ ≤ σ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρσ : ρ ≤ σ := hρhalf.trans (by linarith)
  have hρε : ρ ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨U, Q, ρ, C, hU, hKU, hρ, hC,
    hQ.mono (prod_mono Subset.rfl (ball_subset_ball hρσ)), hzero, ?_, ?_⟩
  · intro a ha b hb
    have hh := hbound a ha b ((mem_ball_zero_iff.1 hb).le.trans hρhalf)
      0 0 (by simp)
    rw [hzero a ha, sub_zero, norm_zero, add_zero] at hh
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans hh
  · intro a ha T x y hcenter hTube hy
    let aa : K := ⟨a, ha⟩
    let b := i y - i x
    have hxc : x = c aa := i.isSmoothEmbedding.isEmbedding.injective
      (hcenter.symm.trans (hc aa))
    have hnb : (aa, b) ∈ N := hXY
      ⟨hX (mem_univ _), hηY (ball_subset_ball (min_le_left _ _) hy)⟩
    obtain ⟨hvR, hp⟩ := hproj a ha b (ball_subset_ball hρσ hy)
    refine ⟨hvR, ?_⟩
    have hclose : i (T (Q (a, b))) - i (c aa) ∈ ball (0 : W) ε := by
      rw [← hTube _ hvR, ← hc aa]
      exact hnb.2
    apply huniq aa _ y hclose
    · change i y - i (c aa) ∈ ball (0 : W) ε
      rw [← hxc]
      exact ball_subset_ball hρε hy
    · change L a (i (T (Q (a, b)))) = L a (i y)
      rw [hTube _ hvR, hcenter] at hp
      dsimp only [b] at hp
      rw [map_sub, map_sub] at hp
      exact sub_left_inj.1 hp

end JainFirst.Unconditional.ContinuationNearbyCoordinates
