module

public import JainFirst.Floer.V4.PairExistence.CompactFibreCoordinateInverse
public import JainFirst.Floer.V4.PairExistence.SphereProductHemisphereChart
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSymplecticFrame
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficients
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm

/-! Genuine inverse displacement coordinates on a uniform ambient neighborhood
of the actual compactified graph strip. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel D
local notation "A" => (D → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ι" => sphereProductInclusion D
local notation "dι" => mfderiv Iₛ 𝓘(ℝ, A) ι
local notation "F" => roundGraphSpatialAmbient G φ u
local notation "a" => roundGraphSpatialFeatures G φ u T
local notation "dom" => roundGraphSpatialCoefficientDomain G φ u
local notation "F₀" => (fun z : Features ↦ F (z, 0))

private theorem roundGraphRecovery_center (s : Square) : F (a s, 0) = ι (u.map s) := by
  rw [congrFun (roundGraphSpatialAmbient_eq_compactTube G φ u T s) 0,
    Function.comp_apply, roundGraphSpatialCompactTube_zero]

private theorem roundGraphRecovery_domain (s : Square) : (a s, 0) ∈ dom := by
  refine ⟨roundGraphSpatialFiberDerivative_center_injective G φ u T s, ?_⟩
  rw [roundGraphRecovery_center G φ u T s]
  exact sphereProductInclusion_mem_ambientOpen D _

private def roundGraphRecoveryRead (z : Features) : A →L[ℝ] Fibre :=
  (roundGraphSpatialRead G φ u (z, 0)).comp (sphereProductRadialProjection D (F₀ z))

private theorem contDiffOn_roundGraphRecoveryRead :
    ContDiffOn ℝ ∞ (fun q : Features × A ↦ roundGraphRecoveryRead G φ u q.1 q.2)
      (((fun z : Features ↦ (z, (0 : Fibre))) ⁻¹' dom) ×ˢ univ) := by
  let B := ((fun z : Features ↦ (z, (0 : Fibre))) ⁻¹' dom) ×ˢ (univ : Set A)
  have h₀ : ContDiff ℝ ∞ (fun p : Features × A ↦ (p.1, (0 : Fibre))) :=
    contDiff_fst.prodMk contDiff_const
  have hR := (contDiffOn_roundGraphSpatialRead G φ u).comp h₀.contDiffOn
    (show MapsTo _ B dom from fun _ hp ↦ hp.1)
  have hP : ContDiff ℝ ∞ (fun p : Features × A ↦ sphereProductRadialProjection D (F₀ p.1) p.2) :=
    (contDiff_sphereProductRadialProjection_apply D).comp
      (((contDiff_roundGraphSpatialAmbient G φ u).comp h₀).prodMk contDiff_snd)
  exact hR.clm_apply hP.contDiffOn

private theorem roundGraphRecovery_readDeriv (s : Square) (v : Fibre) :
    roundGraphRecoveryRead G φ u (a s) (fiberDerivative F (a s, 0) v) = v := by
  have he := roundGraphSpatialVertical_eq_centreFrame G φ u T s v
  change roundGraphSpatialRead G φ u (a s, 0)
    (sphereProductRadialProjection D (F (a s, 0)) (fiberDerivative F (a s, 0) v)) = v
  rw [roundGraphRecovery_center G φ u T s, he,
    sphereProductRadialProjection_mfderiv D,
    ← he, roundGraphSpatialRead_apply G φ u _ (roundGraphRecovery_domain G φ u T s)]

private theorem roundGraphRecovery_read_eq_of_projected (s : Square) (b c : A)
    (h : roundGraphRecoveryRead G φ u (a s) b = roundGraphRecoveryRead G φ u (a s) c) :
    sphereProductRadialProjection D (ι (u.map s)) b =
      sphereProductRadialProjection D (ι (u.map s)) c := by
  obtain ⟨v, hv⟩ := exists_sphereProductRadialProjection_preimage D (u.map s) b
  obtain ⟨w, hw⟩ := exists_sphereProductRadialProjection_preimage D (u.map s) c
  let e := roundGraphSpatialCentreFrame G φ u T s
  have hl (ξ : TangentSpace Iₛ (u.map s)) :
      roundGraphSpatialRead G φ u (a s, 0) (dι (u.map s) ξ) = e.symm ξ := by
    have hb := roundGraphSpatialVertical_eq_centreFrame G φ u T s (e.symm ξ)
    rw [show roundGraphSpatialCentreFrame G φ u T s (e.symm ξ) = ξ from e.apply_symm_apply ξ] at hb
    rw [← hb, roundGraphSpatialRead_apply G φ u _ (roundGraphRecovery_domain G φ u T s)]
  have hp := h
  simp only [roundGraphRecoveryRead, ContinuousLinearMap.comp_apply,
    roundGraphRecovery_center G φ u T s, ← hv, ← hw, hl] at hp
  rw [← hv, ← hw, e.symm.injective hp]

/-- A single smooth finite-feature displacement function recovers the actual compact graph
tube on an ambient neighborhood of the entire closed centre square. -/
theorem exists_roundGraphSpatialRecovery {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ (ρ : ℝ) (U : Set Features) (Q : Features × A → Fibre),
      0 < ρ ∧ IsOpen U ∧ range a ⊆ U ∧ ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : A) ρ) ∧
      (∀ s : Square, Q (a s, 0) = 0) ∧
      ∀ (s : Square) (y : P), ‖ι y - ι (u.map s)‖ < ρ →
        let x := Q (a s, ι y - ι (u.map s))
        x ∈ ball (0 : Fibre) r₀ ∧ roundGraphSpatialCompactTube G φ u T (s, x) = y := by
  let K := range a
  have hK : IsCompact K := isCompact_range (roundGraphSpatialFeatures G φ u T).continuous
  let U₀ := (fun z : Features ↦ (z, (0 : Fibre))) ⁻¹' dom
  have hU₀ : IsOpen U₀ := (isOpen_roundGraphSpatialCoefficientDomain G φ u).preimage
    (continuous_id.prodMk continuous_const)
  have hKU₀ : K ⊆ U₀ := by rintro _ ⟨s, rfl⟩; exact roundGraphRecovery_domain G φ u T s
  let H (p : Features × Fibre) : Fibre := roundGraphRecoveryRead G φ u p.1 (F p - F₀ p.1)
  have hH : ContDiffOn ℝ ∞ H (U₀ ×ˢ univ) := by
    apply (contDiffOn_roundGraphRecoveryRead G φ u).comp
      (contDiff_fst.prodMk ((contDiff_roundGraphSpatialAmbient G φ u).sub
        ((contDiff_roundGraphSpatialAmbient G φ u).comp
          (contDiff_fst.prodMk contDiff_const)))).contDiffOn
    exact fun p hp ↦ ⟨hp.1, mem_univ _⟩
  have hzero : ∀ z : Features, H (z, 0) = 0 := by intro z; simp [H]
  have hId : ∀ z ∈ K, fiberDerivative H (z, 0) = 1 := by
    rintro _ ⟨s, rfl⟩
    have hD := hasFDerivAt_fiberDerivative F (p := (a s, 0))
      ((contDiff_roundGraphSpatialAmbient G φ u).differentiable (by simp) (a s, 0))
    have hD₀ : HasFDerivAt (fun x : Fibre ↦ F (a s, x) - F (a s, 0)) (fiberDerivative F (a s, 0)) 0 :=
      hD.sub_const (F (a s, 0))
    have hH' : HasFDerivAt (fun x : Fibre ↦ H (a s, x))
        ((roundGraphRecoveryRead G φ u (a s)).comp (fiberDerivative F (a s, 0))) 0 := by
      change HasFDerivAt (roundGraphRecoveryRead G φ u (a s) ∘
        fun x : Fibre ↦ F (a s, x) - F (a s, 0)) _ 0
      exact (roundGraphRecoveryRead G φ u (a s)).hasFDerivAt.comp 0 hD₀
    have hW' : (a s, (0 : Fibre)) ∈ U₀ ×ˢ (univ : Set Fibre) :=
      ⟨hKU₀ (mem_range_self s), mem_univ _⟩
    have hD' := hasFDerivAt_fiberDerivative H (p := (a s, 0))
      ((hH.contDiffAt ((hU₀.prod isOpen_univ).mem_nhds hW')).differentiableAt (by simp))
    rw [hD'.unique hH']
    apply ContinuousLinearMap.ext
    intro v
    exact roundGraphRecovery_readDeriv G φ u T s v
  have hNearOpen : IsOpen {p : Features × Fibre | ‖F p - F₀ p.1‖ < 1} :=
    isOpen_lt ((contDiff_roundGraphSpatialAmbient G φ u).continuous.sub
      ((contDiff_roundGraphSpatialAmbient G φ u).continuous.comp
        (continuous_fst.prodMk continuous_const))).norm continuous_const
  have hNearCenter : K ×ˢ ({0} : Set Fibre) ⊆ {p : Features × Fibre | ‖F p - F₀ p.1‖ < 1} := by
    rintro ⟨z, x⟩ hx
    have he : x = 0 := hx.2
    simp [he]
  obtain ⟨U₁, W₁, _, hW₁, hKU₁, hW₁₀, hUW⟩ :=
    generalized_tube_lemma hK isCompact_singleton hNearOpen hNearCenter
  obtain ⟨r₁, hr₁, hr₁W⟩ := Metric.mem_nhds_iff.1 (hW₁.mem_nhds (hW₁₀ rfl))
  let r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  obtain ⟨e, W, σ, hσ, _, hKW, hWe, hKe, heS, he, heSmooth⟩ :=
    exists_compact_fibreCoordinateInverse H hK (hU₀.prod isOpen_univ) hH
      (fun _ hp ↦ ⟨hKU₀ hp.1, mem_univ _⟩) hzero hId hr
  let R (p : Features × A) : Features × Fibre := (p.1, roundGraphRecoveryRead G φ u p.1 p.2)
  have hR : ContDiffOn ℝ ∞ R (U₀ ×ˢ univ) :=
    contDiff_fst.contDiffOn.prodMk (contDiffOn_roundGraphRecoveryRead G φ u)
  let Z := (U₀ ×ˢ univ) ∩ R ⁻¹' e.target
  have hZ : IsOpen Z := hR.continuousOn.isOpen_inter_preimage (hU₀.prod isOpen_univ) e.open_target
  have hKZ : K ×ˢ ({0} : Set A) ⊆ Z := by
    rintro ⟨z, x⟩ hz
    have hx : x = 0 := hz.2
    subst x
    exact ⟨⟨hKU₀ hz.1, mem_univ _⟩,
      show R (z, 0) ∈ e.target by simpa [R] using hWe ⟨hKW hz.1, mem_ball_self hσ⟩⟩
  obtain ⟨U, U', hU, hU', hKU, h0U', hUU'⟩ := generalized_tube_lemma hK isCompact_singleton hZ hKZ
  obtain ⟨ρ', hρ', hρU'⟩ := Metric.mem_nhds_iff.1 (hU'.mem_nhds (h0U' rfl))
  let ρ := min 1 ρ'
  have hρ : 0 < ρ := lt_min one_pos hρ'
  let Q (p : Features × A) := (e.symm (R p)).2
  have hUZ : U ×ˢ ball (0 : A) ρ ⊆ Z := fun _ hp ↦ hUU'
    ⟨hp.1, hρU' ((ball_subset_ball (min_le_right _ _) : ball (0 : A) ρ ⊆ ball 0 ρ') hp.2)⟩
  have hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : A) ρ) :=
    (heSmooth.comp (hR.mono (hUZ.trans inter_subset_left)) (fun _ hp ↦ (hUZ hp).2)).snd
  refine ⟨ρ, U, Q, hρ, hU, hKU, hQ, ?_, ?_⟩
  · intro s
    have hsK : a s ∈ K := mem_range_self s
    have hsrc := he (a s, 0)
    rw [hzero] at hsrc
    have hmem : (a s, (0 : Fibre)) ∈ K ×ˢ ({0} : Set Fibre) := ⟨hsK, mem_singleton _⟩
    have hleft := e.left_inv (hKe hmem)
    rw [hsrc] at hleft
    exact congrArg Prod.snd (show e.symm (R (a s, 0)) = (a s, 0) by simpa [R] using hleft)
  · intro s y hy
    let b := ι y - ι (u.map s)
    let x := Q (a s, b)
    have hsK : a s ∈ K := mem_range_self s
    have hz : (a s, b) ∈ Z := hUZ ⟨hKU hsK, mem_ball_zero_iff.2 hy⟩
    have hc := e.right_inv hz.2
    have hq := he (e.symm (R (a s, b)))
    rw [hq] at hc
    have hf : (e.symm (R (a s, b))).1 = a s := congrArg Prod.fst hc
    have hform : e.symm (R (a s, b)) = (a s, x) := Prod.ext hf rfl
    rw [hform] at hc
    have hx := (heS (e.map_target hz.2)).2.2
    rw [hform] at hx
    have hxr₀ := (ball_subset_ball (min_le_left _ _) : ball (0 : Fibre) r ⊆ ball 0 r₀) hx
    refine ⟨hxr₀, ?_⟩
    let y' := roundGraphSpatialCompactTube G φ u T (s, x)
    have hy' : F (a s, x) = ι y' := congrFun (roundGraphSpatialAmbient_eq_compactTube G φ u T s) x
    have hsNear := hUW (show (a s, x) ∈ U₁ ×ˢ W₁ from ⟨hKU₁ hsK,
      hr₁W ((ball_subset_ball (min_le_right _ _) : ball (0 : Fibre) r ⊆ ball 0 r₁) hx)⟩)
    change ‖F (a s, x) - F (a s, 0)‖ < 1 at hsNear
    rw [hy', roundGraphRecovery_center G φ u T s] at hsNear
    have hsub : roundGraphRecoveryRead G φ u (a s) (F (a s, x) - F (a s, 0)) =
        roundGraphRecoveryRead G φ u (a s) b := congrArg Prod.snd hc
    rw [hy', roundGraphRecovery_center G φ u T s] at hsub
    have hrec : roundGraphRecoveryRead G φ u (a s) (ι y') =
        roundGraphRecoveryRead G φ u (a s) (ι y) := by
      exact (sub_left_inj.mp (by simpa only [b, map_sub] using hsub))
    apply sphereProduct_eq_of_radialProjection_eq D (u.map s) y' y
    · intro d
      have h := (norm_le_pi_norm (ι y' - ι (u.map s)) d).trans_lt hsNear
      exact h
    · intro d
      have h := (norm_le_pi_norm (ι y - ι (u.map s)) d).trans_lt (hy.trans_le (min_le_left _ _))
      exact h
    · exact roundGraphRecovery_read_eq_of_projected G φ u T s _ _ hrec

end JainFirst.Floer.V4
