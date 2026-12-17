module

public import JainFirst.LagrangianBoundaryFamilyEnergy
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Analysis.Calculus.ContDiff.TendstoAt
import TauCeti.Analysis.RCLike.OperatorNorm
import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.MeanValue
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Estimates uniform along a convergent sequence of coordinate fields

The convergent sequence and its limit are indexed by the one-point compactification of
the natural numbers. This lets the compact-family boundary estimate use joint continuity
of the spatial derivatives, without a smooth parameter manifold.
-/

public noncomputable section

open Complex ContinuousLinearMap Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff InnerProductSpace OnePoint Topology

namespace JainFirst

private theorem continuousOn_onePoint_family {V W : Type*} [TopologicalSpace V]
    [TopologicalSpace W] {K : Set V} {f : ℕ → V → W} {g : V → W}
    (hf : ∀ n, ∀ x ∈ K, ContinuousAt (f n) x)
    (hg : ∀ x ∈ K, ContinuousAt g x)
    (h : ∀ x ∈ K, Tendsto (uncurry f) (atTop ×ˢ 𝓝 x) (𝓝 (g x))) :
    ContinuousOn (fun p : OnePoint ℕ × V ↦ p.1.elim (g p.2) (fun n ↦ f n p.2))
      (univ ×ˢ K) := by
  rintro ⟨n, x⟩ ⟨-, hx⟩
  apply ContinuousAt.continuousWithinAt
  induction n using OnePoint.rec with
  | infty =>
    rw [ContinuousAt, nhds_prod_eq, OnePoint.nhds_infty_eq, sup_prod, tendsto_sup,
      coclosedCompact_eq_cocompact, cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    constructor
    · rw [← map_id (f := 𝓝 x), prod_map_map_eq, tendsto_map'_iff]
      exact h x hx
    · rw [pure_prod, tendsto_map'_iff]
      exact hg x hx
  | coe n =>
    rw [ContinuousAt, nhds_prod_eq, OnePoint.nhds_coe_eq, nhds_discrete, map_pure,
      pure_prod, tendsto_map'_iff]
    exact hf n x hx

section Boundary

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Uniform half-disc mean-value constants for an arbitrary convergent sequence of adapted
coordinate fields. The coordinate windows may vary with the index and contain a common compact
image set. The almost complex fields converge in spatial C² and the forms in spatial C⁰. -/
theorem exists_uniform_boundary_meanValue_of_tendstoContDiffAt
    {K : Set V} {W : OnePoint ℕ → Set V} {L : Submodule ℝ V} (hK : IsCompact K)
    (hW : ∀ p, IsOpen (W p)) (hKW : ∀ p, K ⊆ W p)
    {A : OnePoint ℕ → V → V →L[ℝ] V} {σ : OnePoint ℕ → V → V →L[ℝ] V →L[ℝ] ℝ}
    (hA : ∀ p, ContDiffOn ℝ 2 (A p) (W p))
    (hconv : ∀ x ∈ K, TendstoContDiffAt ℝ 2 (fun n : ℕ ↦ A n) (A ∞) atTop x)
    (hσ : ∀ p, ContinuousOn (σ p) (W p))
    (hσconv : ∀ x ∈ K, TendstoContDiffAt ℝ 0 (fun n : ℕ ↦ σ n) (σ ∞) atTop x)
    (hpos : ∀ p, ∀ x ∈ K, ∀ v ≠ 0, 0 < σ p x v (A p x v))
    (hJsq : ∀ p, ∀ x ∈ K, ∀ v, A p x (A p x v) = -v)
    (hJL : ∀ p, ∀ x ∈ (L : Set V) ∩ W p, ∀ v ∈ L, ∀ w ∈ L, ⟪v, A p x w⟫_ℝ = 0) :
    ∃ δ > 0, ∃ B > 0, ∀ ⦃p : OnePoint ℕ⦄ ⦃u : ℂ → V⦄ ⦃x z : ℂ⦄ ⦃r R ρ : ℝ⦄,
      x.im = 0 → 0 ≤ z.im → 0 < ρ → r < R → ball z ρ ⊆ ball x r →
      ContDiffOn ℝ 3 u (boundaryHalfPlane ∩ ball x R) →
      (∀ y ∈ boundaryHalfPlane ∩ ball x r,
        fderivWithin ℝ u boundaryHalfPlane y I =
          A p (u y) (fderivWithin ℝ u boundaryHalfPlane y (1 : ℂ))) →
      (∀ y ∈ ball x r, y.im = 0 → u y ∈ L) →
      MapsTo u (boundaryHalfPlane ∩ ball x r) K →
      let D := fderivWithin ℝ u boundaryHalfPlane
      let e y := σ p (u y) (D y 1) (A p (u y) (D y 1))
      let S := boundaryHalfPlane ∩ ball x r
      IntegrableOn e S → (∫ y in S, e y) < δ →
        Real.pi * ρ ^ 2 * ‖D z‖ ^ 2 ≤ B * ∫ y in S, e y := by
  have hc (p : OnePoint ℕ) (x : V) (hx : x ∈ K) : ContDiffAt ℝ 2 (A p) x :=
    (hA p).contDiffAt ((hW p).mem_nhds (hKW p hx))
  have hA₀ : ContinuousOn (uncurry A) (univ ×ˢ K) := by
    apply (continuousOn_onePoint_family (fun n x hx ↦ (hc n x hx).continuousAt)
      (fun x hx ↦ (hc ∞ x hx).continuousAt) (fun x hx ↦ (hconv x hx).tendsto)).congr
    rintro ⟨p, x⟩ -
    induction p using OnePoint.rec <;> rfl
  have hA₁ : ContinuousOn (fun q : OnePoint ℕ × V ↦ fderiv ℝ (A q.1) q.2) (univ ×ˢ K) := by
    apply (continuousOn_onePoint_family
      (fun n x hx ↦ (hc n x hx).continuousAt_fderiv (by norm_num))
      (fun x hx ↦ (hc ∞ x hx).continuousAt_fderiv (by norm_num))
      (fun x hx ↦ (hconv x hx).tendsto_fderiv (by norm_num))).congr
    rintro ⟨p, x⟩ -
    induction p using OnePoint.rec <;> rfl
  have hA₂ : ContinuousOn (fun q : OnePoint ℕ × V ↦ iteratedFDeriv ℝ 2 (A q.1) q.2)
      (univ ×ˢ K) := by
    apply (continuousOn_onePoint_family
      (fun n x hx ↦ (hc n x hx).continuousAt_iteratedFDeriv (by norm_num))
      (fun x hx ↦ (hc ∞ x hx).continuousAt_iteratedFDeriv (by norm_num))
      (fun x hx ↦ (hconv x hx).tendsto_iteratedFDeriv (by norm_num))).congr
    rintro ⟨p, x⟩ -
    induction p using OnePoint.rec <;> rfl
  have hcσ (p : OnePoint ℕ) (x : V) (hx : x ∈ K) : ContinuousAt (σ p) x :=
    (hσ p).continuousAt ((hW p).mem_nhds (hKW p hx))
  have hσ' : ContinuousOn (uncurry σ) (univ ×ˢ K) := by
    apply (continuousOn_onePoint_family (fun n x hx ↦ hcσ n x hx)
      (hcσ ∞) (fun x hx ↦ (hσconv x hx).tendsto)).congr
    rintro ⟨p, x⟩ -
    induction p using OnePoint.rec <;> rfl
  obtain ⟨δ, hδ, B, hB, hmean⟩ := exists_uniform_boundary_meanValue_of_compact_family
    isCompact_univ hK (fun p _ ↦ hW p) (fun p _ ↦ hKW p) (fun p _ ↦ hA p)
    hA₀ hA₁ hA₂ hσ' (fun p hp ↦ hpos p.1 p.2 hp.2) (fun p _ ↦ hJsq p)
    (fun p _ ↦ hJL p)
  refine ⟨δ, hδ, B, hB, ?_⟩
  intro p u x z r R ρ
  exact @hmean p u x z r R ρ (mem_univ p)

end Boundary

section CoordinateChange

variable {E F G X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem tendstoContDiffAt_fderiv {ι : Type*} {l : Filter ι} {k : ℕ}
    {f : ι → E → F} {f₀ : E → F} {x : E}
    (hf : TendstoContDiffAt ℝ (k + 1) f f₀ l x) :
    TendstoContDiffAt ℝ k (fun n ↦ fderiv ℝ (f n)) (fderiv ℝ f₀) l x := by
  rw [tendstoContDiffAt_iff]
  intro j hj
  let C := continuousMultilinearCurryRightEquiv' ℝ j E F
  have hc (g : E → F) (y : E) :
      C (iteratedFDeriv ℝ (j + 1) g y) = iteratedFDeriv ℝ j (fderiv ℝ g) y := by
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
    exact C.apply_symm_apply _
  simpa only [Function.comp_def, hc] using
    (C.continuous.tendsto _).comp (hf.tendsto_iteratedFDeriv (Nat.add_le_add_right hj 1))

private theorem tendstoContDiffAt_clm_comp {ι : Type*} {l : Filter ι} {x : X}
    {f : ι → X → F →L[ℝ] G} {f₀ : X → F →L[ℝ] G}
    {g : ι → X → E →L[ℝ] F} {g₀ : X → E →L[ℝ] F}
    (hf : TendstoContDiffAt ℝ 2 f f₀ l x) (hg : TendstoContDiffAt ℝ 2 g g₀ l x)
    (hfd : ∀ᶠ p in l ×ˢ 𝓝 x, ContDiffAt ℝ 2 (f p.1) p.2)
    (hgd : ∀ᶠ p in l ×ˢ 𝓝 x, ContDiffAt ℝ 2 (g p.1) p.2)
    (hf₀ : ContDiffAt ℝ 2 f₀ x) (hg₀ : ContDiffAt ℝ 2 g₀ x) :
    TendstoContDiffAt ℝ 2 (fun n y ↦ (f n y).comp (g n y))
      (fun y ↦ (f₀ y).comp (g₀ y)) l x := by
  let C : (F →L[ℝ] G) × (E →L[ℝ] F) → E →L[ℝ] G := fun p ↦ p.1.comp p.2
  have hc : ContDiff ℝ 2 C := contDiff_fst.clm_comp contDiff_snd
  exact hc.contDiffAt.tendstoContDiffAt_const.comp (hf.prodMk hg hfd hgd hf₀ hg₀)
    (Eventually.of_forall fun _ ↦ hc.contDiffAt)
    ((hfd.and hgd).mono fun _ h ↦ h.1.prodMk h.2) hc.contDiffAt (hf₀.prodMk hg₀)

/-- Spatial C³ convergence of the forward and inverse coordinate maps and spatial C²
convergence of a field imply spatial C² convergence of its pushforward formula. The
regularity hypotheses are imposed along the coordinate graphs, so the maps can be
defined on varying open coordinate windows. -/
theorem tendstoContDiffAt_conjugatedCoordinateField {ι : Type*} {l : Filter ι} {x : F}
    {f : ι → E → F} {f₀ : E → F} {g : ι → F → E} {g₀ : F → E}
    {A : ι → E → E →L[ℝ] E} {A₀ : E → E →L[ℝ] E}
    (hf : TendstoContDiffAt ℝ 3 f f₀ l (g₀ x))
    (hg : TendstoContDiffAt ℝ 3 g g₀ l x)
    (hA : TendstoContDiffAt ℝ 2 A A₀ l (g₀ x))
    (hfd : ∀ᶠ p in l ×ˢ 𝓝 x, ContDiffAt ℝ 3 (f p.1) (g p.1 p.2))
    (hgd : ∀ᶠ p in l ×ˢ 𝓝 x, ContDiffAt ℝ 3 (g p.1) p.2)
    (hAd : ∀ᶠ p in l ×ˢ 𝓝 x, ContDiffAt ℝ 2 (A p.1) (g p.1 p.2))
    (hf₀ : ContDiffAt ℝ 3 f₀ (g₀ x)) (hg₀ : ContDiffAt ℝ 3 g₀ x)
    (hA₀ : ContDiffAt ℝ 2 A₀ (g₀ x)) :
    TendstoContDiffAt ℝ 2
      (fun n y ↦ (fderiv ℝ (f n) (g n y)).comp ((A n (g n y)).comp (fderiv ℝ (g n) y)))
      (fun y ↦ (fderiv ℝ f₀ (g₀ y)).comp ((A₀ (g₀ y)).comp (fderiv ℝ g₀ y))) l x := by
  have hg₂ := hg.of_le (show 2 ≤ 3 by decide)
  have hgd₂ := hgd.mono fun _ h ↦ h.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num)
  have hg₀₂ := hg₀.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num)
  have hfd' := hfd.mono fun _ h ↦ h.fderiv_right (m := 2) (by norm_num)
  have hf₀' := hf₀.fderiv_right (m := 2) (by norm_num)
  have hgd' := hgd.mono fun _ h ↦ h.fderiv_right (m := 2) (by norm_num)
  have hg₀' := hg₀.fderiv_right (m := 2) (by norm_num)
  have hAg := hA.comp hg₂ hAd hgd₂ hA₀ hg₀₂
  have hAgd := (hAd.and hgd₂).mono fun p h ↦ h.1.comp p.2 h.2
  have hAg₀ := hA₀.comp x hg₀₂
  have hB := tendstoContDiffAt_clm_comp hAg (tendstoContDiffAt_fderiv hg)
    hAgd hgd' hAg₀ hg₀'
  have hBd := (hAgd.and hgd').mono fun _ h ↦ h.1.clm_comp h.2
  exact tendstoContDiffAt_clm_comp
    ((tendstoContDiffAt_fderiv hf).comp hg₂ hfd' hgd₂ hf₀' hg₀₂) hB
    ((hfd'.and hgd₂).mono fun p h ↦ h.1.comp p.2 h.2) hBd
    (hf₀'.comp x hg₀₂) (hAg₀.clm_comp hg₀')

end CoordinateChange

end JainFirst
