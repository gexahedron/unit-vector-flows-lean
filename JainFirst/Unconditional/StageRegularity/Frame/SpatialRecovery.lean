module

public import JainFirst.Floer.V4.PairExistence.CompactFibreCoordinateInverse
public import JainFirst.Floer.V4.PairExistence.SphereProductHemisphereChart
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialSymplecticFrame
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm

/-!
# Inverse displacement coordinates around a mixed-stage compatible core (package T1)

Mixed-stage analogue of `exists_roundGraphSpatialRecovery`
(`Floer/V4/PairExistence/RoundGraphSpatialRecovery.lean`), for an arbitrary compatible core
`m : MixedStageCompatibleCoreMap G stage` of any stage and any rotation transport `T` of its
straightened map: one smooth finite-feature function `Q` recovers the canonical compact tube
`mixedStageCompatibleCoreSpatialCompactTube G φ axes m T` on a uniform ambient neighbourhood of the
whole closed centre square. The proof is the template's, with the mixed coefficient files
(`MixedStageCompatibleCoreSpatial{Tube,CoefficientDomain,Coefficients,SymplecticFrame}`).
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageRegularity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000

variable {V E : Type} [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {stage : Finset E} (m : MixedStageCompatibleCoreMap G stage)
  (T : StripProductTransport (m.straightened axes))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel D
local notation "A" => (D → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ι" => sphereProductInclusion D
local notation "dι" => mfderiv Iₛ 𝓘(ℝ, A) ι
local notation "F" => mixedStageCompatibleCoreSpatialAmbient G φ axes m
local notation "κ" => mixedStageCompatibleCoreSpatialFeatures G axes m T
local notation "dom" => mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes m
local notation "F₀" => (fun z : Features ↦ F (z, 0))

private theorem mixedRecovery_center (q : Square) : F (κ q, 0) = ι (m.map q) := by
  rw [congrFun (mixedStageCompatibleCoreSpatialAmbient_eq_compactTube G φ axes m T q) 0,
    Function.comp_apply, mixedStageCompatibleCoreSpatialCompactTube_zero]

private theorem mixedRecovery_domain (q : Square) : (κ q, 0) ∈ dom := by
  refine ⟨mixedStageCompatibleCoreSpatialFiberDerivative_center_injective G φ axes m T q, ?_⟩
  rw [mixedRecovery_center G φ axes m T q]
  exact sphereProductInclusion_mem_ambientOpen D _

private def mixedRecoveryRead (z : Features) : A →L[ℝ] Fibre :=
  (mixedStageCompatibleCoreSpatialRead G φ axes m (z, 0)).comp
    (sphereProductRadialProjection D (F₀ z))

private theorem contDiffOn_mixedRecoveryRead :
    ContDiffOn ℝ ∞ (fun q : Features × A ↦ mixedRecoveryRead G φ axes m q.1 q.2)
      (((fun z : Features ↦ (z, (0 : Fibre))) ⁻¹' dom) ×ˢ univ) := by
  let B := ((fun z : Features ↦ (z, (0 : Fibre))) ⁻¹' dom) ×ˢ (univ : Set A)
  have h₀ : ContDiff ℝ ∞ (fun p : Features × A ↦ (p.1, (0 : Fibre))) :=
    contDiff_fst.prodMk contDiff_const
  have hR := (contDiffOn_mixedStageCompatibleCoreSpatialRead G φ axes m).comp h₀.contDiffOn
    (show MapsTo _ B dom from fun _ hp ↦ hp.1)
  have hP : ContDiff ℝ ∞ (fun p : Features × A ↦ sphereProductRadialProjection D (F₀ p.1) p.2) :=
    (contDiff_sphereProductRadialProjection_apply D).comp
      (((contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes m).comp h₀).prodMk contDiff_snd)
  exact hR.clm_apply hP.contDiffOn

private theorem mixedRecovery_readDeriv (q : Square) (v : Fibre) :
    mixedRecoveryRead G φ axes m (κ q) (fiberDerivative F (κ q, 0) v) = v := by
  have he := mixedStageCompatibleCoreSpatialVertical_eq_centreFrame G φ axes m T q v
  change mixedStageCompatibleCoreSpatialRead G φ axes m (κ q, 0)
    (sphereProductRadialProjection D (F (κ q, 0)) (fiberDerivative F (κ q, 0) v)) = v
  rw [mixedRecovery_center G φ axes m T q, he,
    sphereProductRadialProjection_mfderiv D,
    ← he, mixedStageCompatibleCoreSpatialRead_apply G φ axes m _
      (mixedRecovery_domain G φ axes m T q)]

private theorem mixedRecovery_read_eq_of_projected (q : Square) (b c : A)
    (h : mixedRecoveryRead G φ axes m (κ q) b = mixedRecoveryRead G φ axes m (κ q) c) :
    sphereProductRadialProjection D (ι (m.map q)) b =
      sphereProductRadialProjection D (ι (m.map q)) c := by
  obtain ⟨v, hv⟩ := exists_sphereProductRadialProjection_preimage D (m.map q) b
  obtain ⟨w, hw⟩ := exists_sphereProductRadialProjection_preimage D (m.map q) c
  let e := mixedStageCompatibleCoreSpatialCentreFrame G axes m T q
  have hl (ξ : TangentSpace Iₛ (m.map q)) :
      mixedStageCompatibleCoreSpatialRead G φ axes m (κ q, 0) (dι (m.map q) ξ) = e.symm ξ := by
    have hb := mixedStageCompatibleCoreSpatialVertical_eq_centreFrame G φ axes m T q (e.symm ξ)
    rw [show mixedStageCompatibleCoreSpatialCentreFrame G axes m T q (e.symm ξ) = ξ from
      e.apply_symm_apply ξ] at hb
    rw [← hb, mixedStageCompatibleCoreSpatialRead_apply G φ axes m _
      (mixedRecovery_domain G φ axes m T q)]
  have hp := h
  simp only [mixedRecoveryRead, ContinuousLinearMap.comp_apply,
    mixedRecovery_center G φ axes m T q, ← hv, ← hw, hl] at hp
  rw [← hv, ← hw, e.symm.injective hp]

/-- **Recovery.** A single smooth finite-feature displacement function `Q` recovers the canonical
compact tube of the compatible core `m` and the transport `T` on an ambient neighbourhood of the
entire closed centre square: `Q` vanishes at the centre features, and for every point `y` of the
sphere product within `ρ` of `m.map q` the displacement `Q (κ q, ι y - ι (m.map q))` lies in the
ball of radius `r₀` and is carried by the compact tube back to `y`. -/
theorem exists_mixedStageCompatibleCoreSpatialRecovery {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ (ρ : ℝ) (U : Set Features) (Q : Features × A → Fibre),
      0 < ρ ∧ IsOpen U ∧ range κ ⊆ U ∧ ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : A) ρ) ∧
      (∀ q : Square, Q (κ q, 0) = 0) ∧
      ∀ (q : Square) (y : P), ‖ι y - ι (m.map q)‖ < ρ →
        let x := Q (κ q, ι y - ι (m.map q))
        x ∈ ball (0 : Fibre) r₀ ∧ mixedStageCompatibleCoreSpatialCompactTube G φ axes m T (q, x) = y := by
  let K := range κ
  have hK : IsCompact K := isCompact_range (mixedStageCompatibleCoreSpatialFeatures G axes m T).continuous
  let U₀ := (fun z : Features ↦ (z, (0 : Fibre))) ⁻¹' dom
  have hU₀ : IsOpen U₀ := (isOpen_mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes m).preimage
    (continuous_id.prodMk continuous_const)
  have hKU₀ : K ⊆ U₀ := by rintro _ ⟨q, rfl⟩; exact mixedRecovery_domain G φ axes m T q
  let H (p : Features × Fibre) : Fibre := mixedRecoveryRead G φ axes m p.1 (F p - F₀ p.1)
  have hH : ContDiffOn ℝ ∞ H (U₀ ×ˢ univ) := by
    apply (contDiffOn_mixedRecoveryRead G φ axes m).comp
      (contDiff_fst.prodMk ((contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes m).sub
        ((contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes m).comp
          (contDiff_fst.prodMk contDiff_const)))).contDiffOn
    exact fun p hp ↦ ⟨hp.1, mem_univ _⟩
  have hzero : ∀ z : Features, H (z, 0) = 0 := by intro z; simp [H]
  have hId : ∀ z ∈ K, fiberDerivative H (z, 0) = 1 := by
    rintro _ ⟨q, rfl⟩
    have hD := hasFDerivAt_fiberDerivative F (p := (κ q, 0))
      ((contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes m).differentiable (by simp) (κ q, 0))
    have hD₀ : HasFDerivAt (fun x : Fibre ↦ F (κ q, x) - F (κ q, 0))
        (fiberDerivative F (κ q, 0)) 0 :=
      hD.sub_const (F (κ q, 0))
    have hH' : HasFDerivAt (fun x : Fibre ↦ H (κ q, x))
        ((mixedRecoveryRead G φ axes m (κ q)).comp (fiberDerivative F (κ q, 0))) 0 := by
      change HasFDerivAt (mixedRecoveryRead G φ axes m (κ q) ∘
        fun x : Fibre ↦ F (κ q, x) - F (κ q, 0)) _ 0
      exact (mixedRecoveryRead G φ axes m (κ q)).hasFDerivAt.comp 0 hD₀
    have hW' : (κ q, (0 : Fibre)) ∈ U₀ ×ˢ (univ : Set Fibre) :=
      ⟨hKU₀ (mem_range_self q), mem_univ _⟩
    have hD' := hasFDerivAt_fiberDerivative H (p := (κ q, 0))
      ((hH.contDiffAt ((hU₀.prod isOpen_univ).mem_nhds hW')).differentiableAt (by simp))
    rw [hD'.unique hH']
    apply ContinuousLinearMap.ext
    intro v
    exact mixedRecovery_readDeriv G φ axes m T q v
  have hNearOpen : IsOpen {p : Features × Fibre | ‖F p - F₀ p.1‖ < 1} :=
    isOpen_lt ((contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes m).continuous.sub
      ((contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes m).continuous.comp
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
  let R (p : Features × A) : Features × Fibre := (p.1, mixedRecoveryRead G φ axes m p.1 p.2)
  have hR : ContDiffOn ℝ ∞ R (U₀ ×ˢ univ) :=
    contDiff_fst.contDiffOn.prodMk (contDiffOn_mixedRecoveryRead G φ axes m)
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
  · intro q
    have hsK : κ q ∈ K := mem_range_self q
    have hsrc := he (κ q, 0)
    rw [hzero] at hsrc
    have hmem : (κ q, (0 : Fibre)) ∈ K ×ˢ ({0} : Set Fibre) := ⟨hsK, mem_singleton _⟩
    have hleft := e.left_inv (hKe hmem)
    rw [hsrc] at hleft
    exact congrArg Prod.snd (show e.symm (R (κ q, 0)) = (κ q, 0) by simpa [R] using hleft)
  · intro q y hy
    let b := ι y - ι (m.map q)
    let x := Q (κ q, b)
    have hsK : κ q ∈ K := mem_range_self q
    have hz : (κ q, b) ∈ Z := hUZ ⟨hKU hsK, mem_ball_zero_iff.2 hy⟩
    have hc := e.right_inv hz.2
    have hq := he (e.symm (R (κ q, b)))
    rw [hq] at hc
    have hf : (e.symm (R (κ q, b))).1 = κ q := congrArg Prod.fst hc
    have hform : e.symm (R (κ q, b)) = (κ q, x) := Prod.ext hf rfl
    rw [hform] at hc
    have hx := (heS (e.map_target hz.2)).2.2
    rw [hform] at hx
    have hxr₀ := (ball_subset_ball (min_le_left _ _) : ball (0 : Fibre) r ⊆ ball 0 r₀) hx
    refine ⟨hxr₀, ?_⟩
    let y' := mixedStageCompatibleCoreSpatialCompactTube G φ axes m T (q, x)
    have hy' : F (κ q, x) = ι y' :=
      congrFun (mixedStageCompatibleCoreSpatialAmbient_eq_compactTube G φ axes m T q) x
    have hsNear := hUW (show (κ q, x) ∈ U₁ ×ˢ W₁ from ⟨hKU₁ hsK,
      hr₁W ((ball_subset_ball (min_le_right _ _) : ball (0 : Fibre) r ⊆ ball 0 r₁) hx)⟩)
    change ‖F (κ q, x) - F (κ q, 0)‖ < 1 at hsNear
    rw [hy', mixedRecovery_center G φ axes m T q] at hsNear
    have hsub : mixedRecoveryRead G φ axes m (κ q) (F (κ q, x) - F (κ q, 0)) =
        mixedRecoveryRead G φ axes m (κ q) b := congrArg Prod.snd hc
    rw [hy', mixedRecovery_center G φ axes m T q] at hsub
    have hrec : mixedRecoveryRead G φ axes m (κ q) (ι y') =
        mixedRecoveryRead G φ axes m (κ q) (ι y) := by
      exact (sub_left_inj.mp (by simpa only [b, map_sub] using hsub))
    apply sphereProduct_eq_of_radialProjection_eq D (m.map q) y' y
    · intro d
      have h := (norm_le_pi_norm (ι y' - ι (m.map q)) d).trans_lt hsNear
      exact h
    · intro d
      have h := (norm_le_pi_norm (ι y - ι (m.map q)) d).trans_lt (hy.trans_le (min_le_left _ _))
      exact h
    · exact mixedRecovery_read_eq_of_projected G φ axes m T q _ _ hrec

end JainFirst.Unconditional.StageRegularity
