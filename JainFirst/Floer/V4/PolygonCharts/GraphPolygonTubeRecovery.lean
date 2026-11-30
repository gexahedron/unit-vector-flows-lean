module

public import JainFirst.NativeInterface.V2.GraphPolygonAmbientCoefficientGuard
public import JainFirst.Floer.V4.PairExistence.CompactFibreCoordinateInverse
public import JainFirst.Floer.V4.PairExistence.SphereProductHemisphereChart
import all JainFirst.Floer.V4.PolygonCharts.GraphPolygonTubeUniform
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! Smooth local inversion of the actual graph polygon tube, uniformly over its
compact family of rotation and side-weight parameters. -/

public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2450000

variable {V E ι : Type} [Fintype E] [Fintype ι]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : ι → Option V2.Label)
  (x : Dart E → UnitSphere)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Raw" => (D → Vec3)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel D
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "Features" => ((ι → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ))
local notation "Parameters" => ((ι → Icc (0 : ℝ) 1) × (D → SO₃))
local notation "f" => graphPolygonTransportAmbient G φ labels x
local notation "f₀" => (fun a : Features ↦ f (a, (0 : Fibre)))
local notation "α" => (graphPolygonRotationParameters : C(Parameters, Features))
local notation "tube" => graphPolygonRotatedTube G φ labels x
local notation "incl" => sphereProductInclusion D
local notation "Guard" => graphPolygonAmbientCoefficientGuard G φ labels x
local notation "dI" => mfderiv Iₛ 𝓘(ℝ, Raw) incl

private def graphPolygonRecoveryRead (a : Features) : Raw →L[ℝ] Fibre :=
  (graphPolygonAmbientRead G φ labels x (a, 0)).comp (sphereProductRadialProjection D (f₀ a))

private theorem contDiffOn_graphPolygonRecoveryRead {U : Set Features}
    (hU : U ×ˢ ({0} : Set Fibre) ⊆ Guard) :
    ContDiffOn ℝ ∞ (fun q : Features × Raw ↦ graphPolygonRecoveryRead G φ labels x q.1 q.2)
      (U ×ˢ univ) := by
  have hEmbed : ContDiff ℝ ∞ (fun p : Features × Raw ↦ (p.1, (0 : Fibre))) :=
    contDiff_fst.prodMk contDiff_const
  have hR := (contDiffOn_graphPolygonAmbientRead G φ labels x).comp hEmbed.contDiffOn
    (show MapsTo _ (U ×ˢ (univ : Set Raw)) Guard from
      fun _ hp ↦ hU ⟨hp.1, mem_singleton _⟩)
  have hProj : ContDiff ℝ ∞
      (fun p : Features × Raw ↦ sphereProductRadialProjection D (f₀ p.1) p.2) :=
    (contDiff_sphereProductRadialProjection_apply D).comp
      (((contDiff_graphPolygonTransportAmbient G φ labels x).comp hEmbed).prodMk contDiff_snd)
  exact hR.clm_apply hProj.contDiffOn

private theorem graphPolygonRecoveryRead_derivative (q : Parameters)
    (hGuard : (α q, (0 : Fibre)) ∈ Guard) (v : Fibre) :
    graphPolygonRecoveryRead G φ labels x (α q) (fiberDerivative f (α q, 0) v) = v := by
  have hc : f₀ (α q) = incl (tube q 0) :=
    congrFun (graphPolygonTransportAmbient_eq_rotatedTube G φ labels x q) 0
  have hd := DFunLike.congr_fun (graphPolygonAmbientVertical_eq_native G φ labels x q 0) v
  change fiberDerivative f (α q, 0) v =
    dI (tube q 0) (mfderiv 𝓘(ℝ, Fibre) Iₛ (tube q) 0 v) at hd
  change graphPolygonAmbientRead G φ labels x (α q, 0)
    (sphereProductRadialProjection D (f₀ (α q)) (fiberDerivative f (α q, 0) v)) = v
  rw [hc, hd, sphereProductRadialProjection_mfderiv D, ← hd,
    graphPolygonAmbientRead_apply G φ labels x hGuard]

private theorem graphPolygonRecoveryRead_projection (q : Parameters)
    (hGuard : (α q, (0 : Fibre)) ∈ Guard)
    (e : Fibre ≃L[ℝ] TangentSpace Iₛ (tube q 0))
    (he : e.toContinuousLinearMap = mfderiv 𝓘(ℝ, Fibre) Iₛ (tube q) 0)
    {b c : Raw}
    (h : graphPolygonRecoveryRead G φ labels x (α q) b =
      graphPolygonRecoveryRead G φ labels x (α q) c) :
    sphereProductRadialProjection D (incl (tube q 0)) b =
      sphereProductRadialProjection D (incl (tube q 0)) c := by
  have hc : f₀ (α q) = incl (tube q 0) :=
    congrFun (graphPolygonTransportAmbient_eq_rotatedTube G φ labels x q) 0
  obtain ⟨v, hv⟩ := exists_sphereProductRadialProjection_preimage D (tube q 0) b
  obtain ⟨w, hw⟩ := exists_sphereProductRadialProjection_preimage D (tube q 0) c
  have hl (k : TangentSpace Iₛ (tube q 0)) :
      graphPolygonAmbientRead G φ labels x (α q, 0) (dI (tube q 0) k) = e.symm k := by
    have hd := DFunLike.congr_fun (graphPolygonAmbientVertical_eq_native G φ labels x q 0) (e.symm k)
    change fiberDerivative f (α q, 0) (e.symm k) =
      dI (tube q 0) (mfderiv 𝓘(ℝ, Fibre) Iₛ (tube q) 0 (e.symm k)) at hd
    rw [← he, ContinuousLinearEquiv.coe_coe] at hd
    have hk := congrArg (fun a : TangentSpace Iₛ (tube q 0) ↦ dI (tube q 0) a)
      (e.apply_symm_apply k)
    exact (congrArg (graphPolygonAmbientRead G φ labels x (α q, 0)) (hd.trans hk).symm).trans
      (graphPolygonAmbientRead_apply G φ labels x hGuard _)
  simp only [graphPolygonRecoveryRead, ContinuousLinearMap.comp_apply, hc, ← hv, ← hw, hl] at h
  rw [← hv, ← hw, e.symm.injective h]

/-- One smooth displacement inverse recovers every nearby actual sphere-product
point over the entire physical family of fibres. -/
theorem exists_graphPolygonRotatedTube_recovery {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ (ρ : ℝ) (U : Set Features) (Q : Features × Raw → Fibre),
      0 < ρ ∧ IsOpen U ∧ range α ⊆ U ∧ ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Raw) ρ) ∧
      (∀ q : Parameters, Q (α q, 0) = 0) ∧
      ∀ (q : Parameters) (y : P), ‖incl y - incl (tube q 0)‖ < ρ →
        let v := Q (α q, incl y - incl (tube q 0))
        v ∈ ball (0 : Fibre) r₀ ∧ tube q v = y := by
  let : CompactSpace SO₃ := compactSpace_roundRotations
  let : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.1 isCompact_Icc
  let K := range α
  have hK : IsCompact K := isCompact_range (α).continuous
  obtain ⟨U₀, R, hU₀, hR, hKU₀, hUG⟩ := exists_graphPolygonAmbientCoefficientGuard G φ labels x
  have hU0G : U₀ ×ˢ ({0} : Set Fibre) ⊆ Guard :=
    (Set.prod_mono Subset.rfl (singleton_subset_iff.2 (mem_ball_self hR))).trans hUG
  have hGuard (q : Parameters) : (α q, (0 : Fibre)) ∈ Guard :=
    hU0G ⟨hKU₀ (mem_range_self _), mem_singleton _⟩
  let read := graphPolygonRecoveryRead G φ labels x
  have hRead := contDiffOn_graphPolygonRecoveryRead G φ labels x hU0G
  have hF := contDiff_graphPolygonTransportAmbient G φ labels x
  let H (p : Features × Fibre) := read p.1 (f p - f₀ p.1)
  have hH : ContDiffOn ℝ ∞ H (U₀ ×ˢ univ) := by
    apply hRead.comp (contDiff_fst.prodMk
      (hF.sub (hF.comp (contDiff_fst.prodMk contDiff_const)))).contDiffOn
    exact fun _ hp ↦ ⟨hp.1, mem_univ _⟩
  have hZero (a : Features) : H (a, 0) = 0 := by simp [H]
  have hId : ∀ a ∈ K, fiberDerivative H (a, 0) = 1 := by
    rintro _ ⟨q, rfl⟩
    have hD := hasFDerivAt_fiberDerivative f (p := (α q, 0))
      (hF.differentiable (by simp) (α q, 0))
    have hd : HasFDerivAt (fun v : Fibre ↦ f (α q, v) - f₀ (α q))
        (fiberDerivative f (α q, 0)) 0 := hD.sub_const _
    have hL : HasFDerivAt (fun v : Fibre ↦ H (α q, v))
        ((read (α q)).comp (fiberDerivative f (α q, 0))) 0 :=
      (read (α q)).hasFDerivAt.comp 0 hd
    have hMem : (α q, (0 : Fibre)) ∈ U₀ ×ˢ (univ : Set Fibre) := ⟨hKU₀ (mem_range_self _), trivial⟩
    have hH' := hasFDerivAt_fiberDerivative H (p := (α q, 0))
      ((hH.contDiffAt ((hU₀.prod isOpen_univ).mem_nhds hMem)).differentiableAt (by simp))
    rw [hH'.unique hL]
    apply ContinuousLinearMap.ext
    exact graphPolygonRecoveryRead_derivative G φ labels x q (hGuard q)
  have hNearOpen : IsOpen {p : Features × Fibre | ‖f p - f₀ p.1‖ < 1} :=
    isOpen_lt (hF.continuous.sub (hF.continuous.comp
      (continuous_fst.prodMk continuous_const))).norm continuous_const
  have hNearCenter : K ×ˢ ({0} : Set Fibre) ⊆ {p : Features × Fibre | ‖f p - f₀ p.1‖ < 1} := by
    rintro ⟨a, v⟩ hv
    have he : v = 0 := hv.2
    simp [he]
  obtain ⟨U₁, W₁, _, hW₁, hKU₁, h0W₁, hUW⟩ :=
    generalized_tube_lemma hK isCompact_singleton hNearOpen hNearCenter
  obtain ⟨r₁, hr₁, hrW⟩ := Metric.mem_nhds_iff.1 (hW₁.mem_nhds (h0W₁ rfl))
  let r := min r₀ r₁
  obtain ⟨e, W, σ, hσ, _, hKW, hWe, hKe, heSrc, he, heSmooth⟩ :=
    exists_compact_fibreCoordinateInverse H hK (hU₀.prod isOpen_univ) hH
      (fun _ hp ↦ ⟨hKU₀ hp.1, trivial⟩) hZero hId (lt_min hr₀ hr₁)
  let R₀ (p : Features × Raw) : Features × Fibre := (p.1, read p.1 p.2)
  have hR₀ : ContDiffOn ℝ ∞ R₀ (U₀ ×ˢ univ) := contDiff_fst.contDiffOn.prodMk hRead
  let Z := (U₀ ×ˢ univ) ∩ R₀ ⁻¹' e.target
  have hZ : IsOpen Z := hR₀.continuousOn.isOpen_inter_preimage (hU₀.prod isOpen_univ) e.open_target
  have hKZ : K ×ˢ ({0} : Set Raw) ⊆ Z := by
    rintro ⟨a, v⟩ hv
    have he₀ : v = 0 := hv.2
    subst v
    exact ⟨⟨hKU₀ hv.1, trivial⟩,
      show R₀ (a, 0) ∈ e.target by simpa [R₀] using hWe ⟨hKW hv.1, mem_ball_self hσ⟩⟩
  obtain ⟨U, B, hU, hB, hKU, h0B, hUB⟩ := generalized_tube_lemma hK isCompact_singleton hZ hKZ
  obtain ⟨ρ', hρ', hρB⟩ := Metric.mem_nhds_iff.1 (hB.mem_nhds (h0B rfl))
  let ρ := min 1 ρ'
  have hρ : 0 < ρ := lt_min one_pos hρ'
  let Q (p : Features × Raw) := (e.symm (R₀ p)).2
  have hUZ : U ×ˢ ball (0 : Raw) ρ ⊆ Z := fun _ hp ↦ hUB
    ⟨hp.1, hρB ((ball_subset_ball (min_le_right _ _) : ball (0 : Raw) ρ ⊆ ball 0 ρ') hp.2)⟩
  have hQS : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Raw) ρ) :=
    (heSmooth.comp (hR₀.mono (hUZ.trans inter_subset_left)) (fun _ hp ↦ (hUZ hp).2)).snd
  obtain ⟨r', _, hr', _, _, e', he', _⟩ := exists_graphPolygonRotatedTube_radius G φ labels x
  refine ⟨ρ, U, Q, hρ, hU, hKU, hQS, ?_, ?_⟩
  · intro q
    have hmem : (α q, (0 : Fibre)) ∈ K ×ˢ ({0} : Set Fibre) := ⟨mem_range_self _, rfl⟩
    have hleft := e.left_inv (hKe hmem)
    rw [he, hZero] at hleft
    exact congrArg Prod.snd
      (show e.symm (R₀ (α q, 0)) = (α q, 0) by simpa [R₀] using hleft)
  · intro q y hy
    let p := tube q 0
    let b := incl y - incl p
    let v := Q (α q, b)
    have hqK : α q ∈ K := mem_range_self _
    have hz : (α q, b) ∈ Z := hUZ ⟨hKU hqK, mem_ball_zero_iff.2 hy⟩
    have hc := e.right_inv hz.2
    rw [he] at hc
    have hf : (e.symm (R₀ (α q, b))).1 = α q := congrArg Prod.fst hc
    have hform : e.symm (R₀ (α q, b)) = (α q, v) := Prod.ext hf rfl
    rw [hform] at hc
    have hv : v ∈ ball (0 : Fibre) r := by
      have h := (heSrc (e.map_target hz.2)).2.2
      rwa [hform] at h
    have hc₀ : f₀ (α q) = incl p :=
      congrFun (graphPolygonTransportAmbient_eq_rotatedTube G φ labels x q) 0
    let y' := tube q v
    have hy' : f (α q, v) = incl y' :=
      congrFun (graphPolygonTransportAmbient_eq_rotatedTube G φ labels x q) v
    have hNear := hUW (show (α q, v) ∈ U₁ ×ˢ W₁ from ⟨hKU₁ hqK,
      hrW ((ball_subset_ball (min_le_right _ _) : ball (0 : Fibre) r ⊆ ball 0 r₁) hv)⟩)
    change ‖f (α q, v) - f₀ (α q)‖ < 1 at hNear
    rw [hy', hc₀] at hNear
    have hSub : read (α q) (f (α q, v) - f₀ (α q)) = read (α q) b := congrArg Prod.snd hc
    rw [hy', hc₀] at hSub
    have hEq : read (α q) (incl y') = read (α q) (incl y) :=
      sub_left_inj.mp (by simpa only [b, map_sub] using hSub)
    refine ⟨(ball_subset_ball (min_le_left _ _) : ball (0 : Fibre) r ⊆ ball 0 r₀) hv, ?_⟩
    apply sphereProduct_eq_of_radialProjection_eq D p y' y
    · intro d
      exact (norm_le_pi_norm (incl y' - incl p) d).trans_lt hNear
    · intro d
      exact (norm_le_pi_norm (incl y - incl p) d).trans_lt (hy.trans_le (min_le_left _ _))
    · exact graphPolygonRecoveryRead_projection G φ labels x q (hGuard q)
        (e' q 0 (mem_ball_self hr')) (he' q 0 (mem_ball_self hr')) hEq

namespace GraphPolygonReferenceField

open Floer

/-- The inverse coordinates use the exact tube and real reference point
on the entire punctured closed polygon. -/
theorem exists_tube_recovery {n : ℕ} {d : PolygonDomain n} {u : ℂ → P}
    (labels : Fin (n + 1) → Option V2.Label) (A : GraphPolygonReferenceField d u)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ (ρ : ℝ) (U : Set ((Fin (n + 1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ)))
      (Q : ((Fin (n + 1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ)) × Raw → Fibre),
      0 < ρ ∧ IsOpen U ∧ range A.features ⊆ U ∧ ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Raw) ρ) ∧
      (∀ w, Q (A.features w, 0) = 0) ∧
      ∀ w ∈ d.surface, ∀ y : P, ‖incl y - incl (u w)‖ < ρ →
        let v := Q (A.features w, incl y - incl (u w))
        v ∈ ball (0 : Fibre) r₀ ∧ A.tube G φ labels (w, v) = y := by
  obtain ⟨ρ, U, Q, hρ, hU, hRange, hQ, hZero, hRec⟩ :=
    exists_graphPolygonRotatedTube_recovery G φ labels (u 0) hr₀
  refine ⟨ρ, U, Q, hρ, hU, A.features_range_subset.trans hRange, hQ,
    fun w ↦ hZero (A.parameters w), ?_⟩
  intro w hw y hy
  have h : ‖incl y - incl (A.tube G φ labels (w, 0))‖ < ρ →
      let v := Q (A.features w, incl y - incl (A.tube G φ labels (w, 0)))
      v ∈ ball (0 : Fibre) r₀ ∧ A.tube G φ labels (w, v) = y := hRec (A.parameters w) y
  rw [A.tube_zero G φ labels hw] at h
  exact h hy

end GraphPolygonReferenceField
end JainFirst.Floer.V4
