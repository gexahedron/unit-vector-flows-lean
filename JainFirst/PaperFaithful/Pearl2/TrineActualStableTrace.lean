module

public import JainFirst.PaperFaithful.Pearl2.TrineStableNormalExtension
public import JainFirst.PaperFaithful.Pearl2.TrineBoundaryTraceJets
public import JainFirst.PaperFaithful.Pearl2.DiscJetsInSmoothChart
import all JainFirst.PaperFaithful.Pearl2.DiscJetsInSmoothChart
import all JainFirst.PaperFaithful.Pearl2.TrineOrdinaryProductFirstCount
import all JainFirst.DiscLinearizationTriangle
import all JainFirst.Floer.Disc

/-! The actual second evaluation along the normalized boundary has
the necessary moving stable-cell scalar convergence and localization. -/

public noncomputable section

open Complex Filter Function Manifold Metric Projectivization Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V5.Morse3
open scoped ContDiff LinearAlgebra.Projectivization Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.Incidence

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

local notation "V" => TrineComplexCoordinates
local notation "Iₚ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "P" => ℙ ℝ (Fin 4 → ℝ)

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- The true boundary evaluation followed by the actual moved projective coordinate. -/
def movedDiscBoundary (e : T × P → P) (t : T) (u : Disc triangleModel triangle) (w : Circle) : P :=
  e (t, projectiveTrineHomeomorph.symm (u.eval ⟨w, mem_sphere_zero_iff_norm.2 w.norm_coe⟩))

/-- The actual normal function evaluated on the normalized source angle. -/
def movedDiscBoundaryNormal (e : T × P → P) (t : T) (u : Disc triangleModel triangle) (θ : ℝ) : ℝ :=
  affineChart (3 : Fin 4) (movedDiscBoundary e t u (Circle.exp θ)) (0 : Fin 3)

omit [NormedAddCommGroup T] [NormedSpace ℝ T] in
private theorem affineTrace_mapsTo_of_smoothExtension (i : Fin 3) (E : T × V → P)
    (e : T × P → P)
    (hE : ∀ t (p : TrineLevel), p.val ∈ (axialAffineChart i).source →
      E (t, axialAffineChart i p.val) = e (t, projectiveTrineHomeomorph.symm p))
    (t : T) (u : Disc triangleModel triangle) (hu : MapsTo u closedDisc (axialAffineChart i).source)
    (w : Circle) : E (t, axialAffineChart i (u w)) = movedDiscBoundary e t u w := by
  let m : discBoundary := ⟨w, mem_sphere_zero_iff_norm.2 w.norm_coe⟩
  simpa only [movedDiscBoundary, Disc.eval, m] using hE t (u.eval m)
    (show (u.eval m).val ∈ (axialAffineChart i).source from
      hu (sphere_subset_closedBall m.property))

omit [NormedSpace ℝ T] in
private theorem affineReferenceTrace_read (i : Fin 3) (E : T × V → P) (e : T × P → P)
    (he₀ : ∀ p, e (0, p) = p)
    (hE : ∀ t (p : TrineLevel), p.val ∈ (axialAffineChart i).source →
      E (t, axialAffineChart i p.val) = e (t, projectiveTrineHomeomorph.symm p))
    (w : Circle) : E (0, triangleDiscCoordinates i w) = projectiveTrineHomeomorph.symm (axialBoundary i w) := by
  rw [← axialAffineChart_axialDisc i w,
    affineTrace_mapsTo_of_smoothExtension i E e hE 0 (axialDisc i).map.val
      (fun _ _ ↦ axialDisc_mem_axialAffineChart i _), movedDiscBoundary, he₀, axialBoundary_eval]

/-- The moving actual cut remains near the axial antipode. Compactness
of the physical boundary makes the result uniform over the whole circle. -/
theorem eventually_movedDiscBoundary_in_any_antipode_neighbourhood (i : Fin 3)
    (e : T × P → P) (he : ContMDiff (𝓘(ℝ, T).prod Iₚ) Iₚ ∞ e) (he₀ : ∀ p, e (0, p) = p)
    (t : ℕ → T) (ht : Tendsto t atTop (𝓝 0)) (u : ℕ → Disc triangleModel triangle)
    (hu : ∀ᶠ n in atTop, MapsTo (u n) closedDisc (axialAffineChart i).source)
    (hc : TendstoUniformlyOn (fun n ↦ axialAffineChart i ∘ u n) (triangleDiscCoordinates i) atTop closedDisc)
    {W : Set Circle} (hW : IsOpen W) (hantipode : (-1 : Circle) ∈ W) :
    ∀ᶠ n in atTop, ∀ w, ShearStableOne (movedDiscBoundary e (t n) (u n) w) → w ∈ W := by
  obtain ⟨U, hU, hAx, E, hES, hE⟩ := exists_extended_movedProjectiveEvaluation i e he
  let S := (univ ×ˢ U) ∩ E ⁻¹' affineOpen (0 : Fin 4)
  have hS : IsOpen S := hES.continuousOn.isOpen_inter_preimage (isOpen_univ.prod hU) (isOpen_affineOpen (0 : Fin 4))
  let f (n : ℕ) (w : Circle) := (t n, axialAffineChart i (u n w))
  let g (w : Circle) := ((0 : T), triangleDiscCoordinates i w)
  have hK : IsCompact Wᶜ := hW.isClosed_compl.isCompact
  have hf : TendstoUniformlyOn f g atTop Wᶜ := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 ht ε hε,
      Metric.tendstoUniformlyOn_iff.1 hc ε hε] with n hn hcn w hw
    change dist ((0 : T), triangleDiscCoordinates i w) (t n, axialAffineChart i (u n w)) < ε
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa only [dist_comm] using hn, hcn w (sphere_subset_closedBall w.property)⟩
  have hg : Continuous g := continuous_const.prodMk
    ((differentiable_triangleDiscCoordinates i).continuous.comp continuous_subtype_val)
  have hmap : MapsTo g Wᶜ S := by
    intro w hw
    refine ⟨⟨mem_univ _, hAx w⟩, ?_⟩
    change E (0, triangleDiscCoordinates i w) ∈ affineOpen (0 : Fin 4)
    rw [affineReferenceTrace_read i E e he₀ hE]
    by_contra hh
    exact hw ((axialBoundary_not_mem_affineOpen_zero_iff i w).1 hh ▸ hantipode)
  filter_upwards [hu, eventually_mapsTo_of_uniform_on_compact hK hS hg.continuousOn hmap hf]
    with n hn hm w hw
  by_contra hw'
  exact (pulledCut_closedHyperplane _ hw) (by
    have h := (hm hw').2
    change E (t n, axialAffineChart i (u n w)) ∈ affineOpen (0 : Fin 4) at h
    rwa [affineTrace_mapsTo_of_smoothExtension i E e hE (t n) (u n) hn w] at h)

/-- Along a fixed angular neighbourhood, the true second evaluation
converges with its real normal derivative at the moving input cell. -/
theorem movedDiscBoundaryNormal_tendsto_C1 (i : Fin 3)
    (e : T × P → P) (he : ContMDiff (𝓘(ℝ, T).prod Iₚ) Iₚ ∞ e) (he₀ : ∀ p, e (0, p) = p)
    (t : ℕ → T) (ht : Tendsto t atTop (𝓝 0)) (u : ℕ → Disc triangleModel triangle)
    (hu : ∀ᶠ n in atTop, MapsTo (u n) closedDisc (axialAffineChart i).source)
    (hjets : ∀ j, TendstoUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ j (axialAffineChart i ∘ u n) closedDisc)
      (iteratedFDerivWithin ℝ j (triangleDiscCoordinates i) closedDisc) atTop closedDisc) :
    ∃ r > 0, let K := Icc (Real.pi - r) (Real.pi + r)
      let f₀ := movedDiscBoundaryNormal e 0 (axialDisc i).map.val
      let f (n : ℕ) := movedDiscBoundaryNormal e (t n) (u n)
      ContDiffAt ℝ ∞ f₀ Real.pi ∧
      (∀ θ ∈ K, DifferentiableAt ℝ f₀ θ) ∧
      (∀ᶠ n in atTop, ∀ θ ∈ K, DifferentiableAt ℝ (f n) θ ∧
        movedDiscBoundary e (t n) (u n) (Circle.exp θ) ∈ stableOneNormalNeighbourhood) ∧
      TendstoUniformlyOn f f₀ atTop K ∧
      TendstoUniformlyOn (fun n ↦ deriv (f n)) (deriv f₀) atTop K := by
  obtain ⟨U, hU, hAx, E, hES, hE⟩ := exists_extended_movedProjectiveEvaluation i e he
  let W := (univ ×ˢ U) ∩ E ⁻¹' stableOneNormalNeighbourhood
  let F (x : T × V) := affineChart (3 : Fin 4) (E x) (0 : Fin 3)
  obtain ⟨hW, hF⟩ := contDiffOn_extended_movedAffineNormal hU hES
  let B (n : ℕ) (θ : ℝ) := (t n, (axialAffineChart i ∘ u n) (boundaryPhase θ))
  let B₀ (θ : ℝ) := ((0 : T), triangleDiscCoordinates i (boundaryPhase θ))
  have hB₀ : ContDiff ℝ ∞ B₀ := contDiff_const.prodMk
    (((differentiable_triangleDiscCoordinates i).contDiff.restrict_scalars ℝ).comp contDiff_boundaryPhase)
  have hB₀W : B₀ Real.pi ∈ W := by
    refine ⟨⟨mem_univ _, hAx _⟩, ?_⟩
    change E (0, triangleDiscCoordinates i (Circle.exp Real.pi : ℂ)) ∈ stableOneNormalNeighbourhood
    rw [affineReferenceTrace_read i E e he₀ hE, phase_pi]
    exact axialBoundary_antipode_mem_normalNeighbourhood i
  obtain ⟨r₀, hr₀, hK₀⟩ := Metric.mem_nhds_iff.1
    (hB₀.continuous.continuousAt (hW.mem_nhds hB₀W))
  let r := r₀ / 2
  have hr : 0 < r := by positivity
  let K := Icc (Real.pi - r) (Real.pi + r)
  have hK : IsCompact K := isCompact_Icc
  have hBMap : MapsTo B₀ K W := by
    intro θ hθ
    apply hK₀
    rw [mem_ball, Real.dist_eq]
    have hlo : Real.pi - r ≤ θ := hθ.1
    have hhi : θ ≤ Real.pi + r := hθ.2
    have hdist : |θ - Real.pi| ≤ r := abs_le.2 ⟨by linarith only [hlo], by linarith only [hhi]⟩
    exact hdist.trans_lt (half_lt_self hr₀)
  have hphys : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (axialAffineChart i ∘ u n) closedDisc :=
    hu.mono fun n hn ↦ contMDiffOn_iff_contDiffOn.1 ((axialAffineChart i).contMDiffOn.comp (u n).smooth hn)
  obtain ⟨hBC, -, hBJ⟩ := boundaryTrace_tendstoUniformlyOn_jets t ht (fun n ↦ axialAffineChart i ∘ u n)
    (triangleDiscCoordinates i) hphys
    ((differentiable_triangleDiscCoordinates i).contDiff.restrict_scalars ℝ).contDiffOn hjets K hK
  have hBJ' (j : ℕ) : TendstoUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ j (B n) univ)
      (iteratedFDerivWithin ℝ j B₀ univ) atTop K := by
    simpa only [iteratedFDerivWithin_univ] using hBJ j
  have hBV : TendstoUniformlyOn B B₀ atTop K := by
    simpa only [Metric.tendstoUniformlyOn_iff, dist_iteratedFDerivWithin_zero] using hBJ' 0
  have hBM := eventually_mapsTo_of_uniform_on_compact hK hW hB₀.continuous.continuousOn hBMap hBV
  have hLJ (j : ℕ) := tendstoUniformlyOn_iteratedFDerivWithin_comp_fixed uniqueDiffOn_univ hK
    (subset_univ _) hW hF hB₀.contDiffOn hBMap hBM
    (hBC.mono fun _ hc x hx ↦ hc.contDiffAt.contDiffWithinAt) hBJ' j
  have hread (n : ℕ) (hn : MapsTo (u n) closedDisc (axialAffineChart i).source) :
      F ∘ B n = movedDiscBoundaryNormal e (t n) (u n) := by
    funext θ
    exact congrArg (fun p : P ↦ affineChart (3 : Fin 4) p (0 : Fin 3))
      (affineTrace_mapsTo_of_smoothExtension i E e hE (t n) (u n) hn (Circle.exp θ))
  have hread₀ : F ∘ B₀ = movedDiscBoundaryNormal e 0 (axialDisc i).map.val := by
    funext θ
    change affineChart (3 : Fin 4) (E (0, triangleDiscCoordinates i (boundaryPhase θ))) _ = _
    rw [← axialAffineChart_axialDisc i (boundaryPhase θ)]
    exact congrArg (fun p : P ↦ affineChart (3 : Fin 4) p (0 : Fin 3))
      (affineTrace_mapsTo_of_smoothExtension i E e hE 0 (axialDisc i).map.val
        (fun _ _ ↦ axialDisc_mem_axialAffineChart i _) (Circle.exp θ))
  have hCZ (θ : ℝ) (hθ : B₀ θ ∈ W) : ContDiffAt ℝ ∞ (F ∘ B₀) θ :=
    (hF.contDiffAt (hW.mem_nhds hθ)).comp θ hB₀.contDiffAt
  have hCV (θ : ℝ) (n : ℕ) (hC : ContDiff ℝ ∞ (B n)) (hθ : B n θ ∈ W) :
      ContDiffAt ℝ ∞ (F ∘ B n) θ := (hF.contDiffAt (hW.mem_nhds hθ)).comp θ hC.contDiffAt
  refine ⟨r, hr, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hread₀]
    exact hCZ _ hB₀W
  · intro θ hθ
    rw [← hread₀]
    exact (hCZ _ (hBMap hθ)).differentiableAt (by simp)
  · filter_upwards [hu, hBC, hBM] with n hn hc hm θ hθ
    refine ⟨?_, ?_⟩
    · rw [← hread n hn]
      exact (hCV θ n hc (hm hθ)).differentiableAt (by simp)
    · rw [← affineTrace_mapsTo_of_smoothExtension i E e hE (t n) (u n) hn (Circle.exp θ)]
      exact (hm hθ).2
  · have hV : TendstoUniformlyOn (fun n ↦ F ∘ B n) (F ∘ B₀) atTop K := by
      simpa only [Metric.tendstoUniformlyOn_iff, dist_iteratedFDerivWithin_zero] using hLJ 0
    rw [← hread₀]
    exact hV.congr (hu.mono fun n hn ↦ fun _ _ ↦ congrFun (hread n hn) _)
  · let L := continuousMultilinearCurryFin1 ℝ ℝ ℝ
    let A := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
    have hh := A.uniformContinuous.comp_tendstoUniformlyOn
      (L.isometry.uniformContinuous.comp_tendstoUniformlyOn (hLJ 1))
    have hDeriv (f : ℝ → ℝ) (z : ℝ) : A (L (iteratedFDerivWithin ℝ 1 f univ z)) = deriv f z := by
      simp only [A, L, ContinuousLinearMap.apply_apply, continuousMultilinearCurryFin1_apply,
        iteratedFDerivWithin_univ, iteratedFDeriv_one_apply]
      rw [Fin.snoc_zero]
      exact fderiv_apply_one_eq_deriv
    rw [← hread₀]
    refine (hh.congr (hu.mono fun n hn z _ ↦ ?_)).congr_right (fun z _ ↦ hDeriv _ z)
    change A (L (iteratedFDerivWithin ℝ 1 (F ∘ B n) univ z)) = deriv _ z
    rw [hDeriv, hread n hn]

end JainFirst.PaperFaithful.Pearl2.Incidence
