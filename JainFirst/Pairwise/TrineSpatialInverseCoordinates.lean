module

public import JainFirst.Pairwise.TrineSpatialResidualCoefficients
public import JainFirst.Floer.V4.PairExistence.CompactFibreCoordinateInverse
public import JainFirst.Floer.V4.PairExistence.SphereProductHemisphereChart
import all JainFirst.Pairwise.TrineSpatialCompactTubeFormula
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm

/-!
# Inverse displacement coordinates for the actual trine strip tube

The original three-sphere tube has one smooth inverse readout on a
uniform ambient neighbourhood of its entire compactified centre.
The inverse returns the exact native displacement and the exact map.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

local notation "P" => TrineProduct
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "Fibre" => TrineArcFibre
local notation "A" => (Fin 3 → Vec3)
local notation "Features" => TrineSpatialFeatures
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ι" => trineSpatialInclusion
local notation "dι" => mfderiv Iπ 𝓘(ℝ, A) (sphereProductInclusion (Fin 3))

variable (f : C(Square, P)) (T : StripProductTransport (trineSpatialIndexedMap f))
local notation "F" => trineSpatialResidualAmbient f
local notation "a" => trineSpatialFeatures f T
local notation "dom" => trineSpatialResidualDomain f
local notation "F₀" => (fun z : Features ↦ F (z, 0))

private theorem trineInverse_center (s : Square) : F (a s, 0) = ι (f s) := by
  rw [trineSpatialResidualAmbient_eq_compactTube f T s 0, trineSpatialCompactTube_zero]

private theorem trineInverse_domain (s : Square) : (a s, 0) ∈ dom := by
  refine ⟨trineSpatialResidualVertical_injective_center f T s, ?_⟩
  rw [trineInverse_center f T s]
  exact trineSpatialInclusion_mem_ambientOpen _

private def trineInverseRead (z : Features) : A →L[ℝ] Fibre :=
  (trineSpatialResidualRead f (z, 0)).comp (sphereProductRadialProjection (Fin 3) (F₀ z))

private theorem contDiffOn_trineInverseRead :
    ContDiffOn ℝ ∞ (fun q : Features × A ↦ trineInverseRead f q.1 q.2)
      (((fun z : Features ↦ (z, (0 : Fibre))) ⁻¹' dom) ×ˢ univ) := by
  let B := ((fun z : Features ↦ (z, (0 : Fibre))) ⁻¹' dom) ×ˢ (univ : Set A)
  have h₀ : ContDiff ℝ ∞ (fun p : Features × A ↦ (p.1, (0 : Fibre))) :=
    contDiff_fst.prodMk contDiff_const
  have hR := (contDiffOn_trineSpatialResidualRead f).comp h₀.contDiffOn
    (show MapsTo _ B dom from fun _ hp ↦ hp.1)
  have hP : ContDiff ℝ ∞ (fun p : Features × A ↦ sphereProductRadialProjection (Fin 3) (F₀ p.1) p.2) :=
    (contDiff_sphereProductRadialProjection_apply (Fin 3)).comp
      (((contDiff_trineSpatialResidualAmbient f).comp h₀).prodMk contDiff_snd)
  exact hR.clm_apply hP.contDiffOn

private theorem trineInverse_vertical_indexed (s : Square) (v : Fibre) :
    fiberDerivative F (a s, 0) v =
      dι (toPi (f s)) (T.tangentFromModel s (trineSpatialFibreEquiv v)) := by
  funext i
  apply WithLp.ofLp_injective (p := 2)
  rw [trineSpatialResidualVertical_eq_indexed, map_zero,
    trineSpatialFiberDerivative_zero, sphereProductInclusion_mfderiv_apply]
  rfl

private theorem trineInverse_readDeriv (s : Square) (v : Fibre) :
    trineInverseRead f (a s) (fiberDerivative F (a s, 0) v) = v := by
  have he := trineInverse_vertical_indexed f T s v
  change trineSpatialResidualRead f (a s, 0)
    (sphereProductRadialProjection (Fin 3) (F (a s, 0))
      (fiberDerivative F (a s, 0) v)) = v
  rw [trineInverse_center f T s, he,
    show ι (f s) = sphereProductInclusion (Fin 3) (toPi (f s)) from rfl,
    sphereProductRadialProjection_mfderiv, ← he,
    trineSpatialResidualRead_apply f _ (trineInverse_domain f T s)]

private theorem trineInverse_read_eq_of_projected (s : Square) (b c : A)
    (h : trineInverseRead f (a s) b = trineInverseRead f (a s) c) :
    sphereProductRadialProjection (Fin 3) (ι (f s)) b =
      sphereProductRadialProjection (Fin 3) (ι (f s)) c := by
  obtain ⟨v, hv⟩ := exists_sphereProductRadialProjection_preimage (Fin 3) (toPi (f s)) b
  obtain ⟨w, hw⟩ := exists_sphereProductRadialProjection_preimage (Fin 3) (toPi (f s)) c
  let e := trineSpatialFibreEquiv.trans (T.tangentFromModel s)
  have hl (ξ : TangentSpace Iπ (toPi (f s))) :
      trineSpatialResidualRead f (a s, 0) (dι (toPi (f s)) ξ) = e.symm ξ := by
    have hb := trineInverse_vertical_indexed f T s (e.symm ξ)
    change fiberDerivative F (a s, 0) (e.symm ξ) = dι (toPi (f s)) (e (e.symm ξ)) at hb
    rw [e.apply_symm_apply] at hb
    rw [← hb, trineSpatialResidualRead_apply f _ (trineInverse_domain f T s)]
  have hp := h
  simp only [trineInverseRead, ContinuousLinearMap.comp_apply, trineInverse_center f T s] at hp
  change trineSpatialResidualRead f (a s, 0)
      (sphereProductRadialProjection (Fin 3) (sphereProductInclusion (Fin 3) (toPi (f s))) b) =
    trineSpatialResidualRead f (a s, 0)
      (sphereProductRadialProjection (Fin 3) (sphereProductInclusion (Fin 3) (toPi (f s))) c) at hp
  rw [← hv, ← hw, hl, hl] at hp
  change sphereProductRadialProjection (Fin 3) (sphereProductInclusion (Fin 3) (toPi (f s))) b =
    sphereProductRadialProjection (Fin 3) (sphereProductInclusion (Fin 3) (toPi (f s))) c
  rw [← hv, ← hw, e.symm.injective hp]

/-- A single smooth finite-feature displacement function recovers the actual compact trine
tube on an ambient neighborhood of the entire closed centre square. -/
theorem exists_trineSpatialInverseCoordinates {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ (ρ : ℝ) (U : Set Features) (Q : Features × A → Fibre),
      0 < ρ ∧ IsOpen U ∧ range a ⊆ U ∧ ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : A) ρ) ∧
      (∀ s : Square, Q (a s, 0) = 0) ∧
      ∀ (s : Square) (y : P), ‖ι y - ι (f s)‖ < ρ →
        let x := Q (a s, ι y - ι (f s))
        x ∈ ball (0 : Fibre) r₀ ∧ trineSpatialCompactTube f T (s, x) = y := by
  let K := range a
  have hK : IsCompact K := isCompact_range (trineSpatialFeatures f T).continuous
  let U₀ := (fun z : Features ↦ (z, (0 : Fibre))) ⁻¹' dom
  have hU₀ : IsOpen U₀ := (isOpen_trineSpatialResidualDomain f).preimage
    (continuous_id.prodMk continuous_const)
  have hKU₀ : K ⊆ U₀ := by rintro _ ⟨s, rfl⟩; exact trineInverse_domain f T s
  let H (p : Features × Fibre) : Fibre := trineInverseRead f p.1 (F p - F₀ p.1)
  have hH : ContDiffOn ℝ ∞ H (U₀ ×ˢ univ) := by
    apply (contDiffOn_trineInverseRead f).comp
      (contDiff_fst.prodMk ((contDiff_trineSpatialResidualAmbient f).sub
        ((contDiff_trineSpatialResidualAmbient f).comp
          (contDiff_fst.prodMk contDiff_const)))).contDiffOn
    exact fun p hp ↦ ⟨hp.1, mem_univ _⟩
  have hzero : ∀ z : Features, H (z, 0) = 0 := by intro z; simp [H]
  have hId : ∀ z ∈ K, fiberDerivative H (z, 0) = 1 := by
    rintro _ ⟨s, rfl⟩
    have hD := hasFDerivAt_fiberDerivative F (p := (a s, 0))
      ((contDiff_trineSpatialResidualAmbient f).differentiable (by simp) (a s, 0))
    have hD₀ : HasFDerivAt (fun x : Fibre ↦ F (a s, x) - F (a s, 0)) (fiberDerivative F (a s, 0)) 0 :=
      hD.sub_const (F (a s, 0))
    have hH' : HasFDerivAt (fun x : Fibre ↦ H (a s, x))
        ((trineInverseRead f (a s)).comp (fiberDerivative F (a s, 0))) 0 := by
      change HasFDerivAt (trineInverseRead f (a s) ∘
        fun x : Fibre ↦ F (a s, x) - F (a s, 0)) _ 0
      exact (trineInverseRead f (a s)).hasFDerivAt.comp 0 hD₀
    have hW' : (a s, (0 : Fibre)) ∈ U₀ ×ˢ (univ : Set Fibre) :=
      ⟨hKU₀ (mem_range_self s), mem_univ _⟩
    have hD' := hasFDerivAt_fiberDerivative H (p := (a s, 0))
      ((hH.contDiffAt ((hU₀.prod isOpen_univ).mem_nhds hW')).differentiableAt (by simp))
    rw [hD'.unique hH']
    apply ContinuousLinearMap.ext
    intro v
    exact trineInverse_readDeriv f T s v
  have hNearOpen : IsOpen {p : Features × Fibre | ‖F p - F₀ p.1‖ < 1} :=
    isOpen_lt ((contDiff_trineSpatialResidualAmbient f).continuous.sub
      ((contDiff_trineSpatialResidualAmbient f).continuous.comp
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
  let R (p : Features × A) : Features × Fibre := (p.1, trineInverseRead f p.1 p.2)
  have hR : ContDiffOn ℝ ∞ R (U₀ ×ˢ univ) :=
    contDiff_fst.contDiffOn.prodMk (contDiffOn_trineInverseRead f)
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
    let b := ι y - ι (f s)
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
    let y' := trineSpatialCompactTube f T (s, x)
    have hy' : F (a s, x) = ι y' := trineSpatialResidualAmbient_eq_compactTube f T s x
    have hsNear := hUW (show (a s, x) ∈ U₁ ×ˢ W₁ from ⟨hKU₁ hsK,
      hr₁W ((ball_subset_ball (min_le_right _ _) : ball (0 : Fibre) r ⊆ ball 0 r₁) hx)⟩)
    change ‖F (a s, x) - F (a s, 0)‖ < 1 at hsNear
    rw [hy', trineInverse_center f T s] at hsNear
    have hsub : trineInverseRead f (a s) (F (a s, x) - F (a s, 0)) =
        trineInverseRead f (a s) b := congrArg Prod.snd hc
    rw [hy', trineInverse_center f T s] at hsub
    have hrec : trineInverseRead f (a s) (ι y') =
        trineInverseRead f (a s) (ι y) := by
      exact (sub_left_inj.mp (by simpa only [b, map_sub] using hsub))
    apply coordinateDiffeomorph.symm.injective
    apply sphereProduct_eq_of_radialProjection_eq (Fin 3) (toPi (f s)) (toPi y') (toPi y)
    · intro d
      have h := (norm_le_pi_norm (ι y' - ι (f s)) d).trans_lt hsNear
      exact h
    · intro d
      have h := (norm_le_pi_norm (ι y - ι (f s)) d).trans_lt (hy.trans_le (min_le_left _ _))
      exact h
    · exact trineInverse_read_eq_of_projected f T s _ _ hrec

end JainFirst.Pairwise.TrineAmbient
