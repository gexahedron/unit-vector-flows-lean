module

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import TauCeti.Geometry.Symplectic.Floer.Compactness.Basic
import TauCeti.Geometry.Symplectic.Floer.DerivativeConvergence

/-!
# Interior convergence for varying almost complex structures

Adjoin a constant parameter coordinate and its imaginary partner to each solution. The
resulting sequence solves a single equation on a product, where the pinned interior
derivative convergence theorem applies.
-/

public noncomputable section

open Complex ContinuousLinearMap Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Topology

namespace JainFirst

section Derivative

variable {P V : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Interior derivative convergence for coordinate fields which are jointly (C^1) in the
parameter and the target point. The common bounds on compact subsets apply to the full first
derivative. The limit solves the equation for the limit parameter. -/
theorem tendstoLocallyUniformlyOn_fderiv_of_jointlyContDiff_jHolomorphic
    {W : Set (P × V)} (hW : IsOpen W) {A : P → V → V →L[ℝ] V}
    (hA : ContDiffOn ℝ 1 (uncurry A) W)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {p : ℕ → P} {p₀ : P} (hp : Tendsto p atTop (𝓝 p₀))
    {u : ℕ → ℂ → V} {v : ℂ → V} (hvW : ∀ z ∈ Ω, (p₀, v z) ∈ W)
    (hu : ∀ n, ContDiffOn ℝ ∞ (u n) Ω)
    (hsq : ∀ n, ∀ z ∈ Ω, ∀ w, A (p n) (u n z) (A (p n) (u n z) w) = -w)
    (hCR : ∀ n, ∀ z ∈ Ω, fderiv ℝ (u n) z Complex.I = A (p n) (u n z) (fderiv ℝ (u n) z 1))
    (hbd : ∀ K, IsCompact K → K ⊆ Ω → ∃ B, ∀ n, ∀ z ∈ K, ‖fderiv ℝ (u n) z‖ ≤ B)
    (hlim : ∀ z ∈ Ω, Tendsto (fun n ↦ u n z) atTop (𝓝 (v z))) :
    ContDiffOn ℝ 1 v Ω ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ v) atTop Ω ∧
      ∀ z ∈ Ω, fderiv ℝ v z Complex.I = A p₀ (v z) (fderiv ℝ v z 1) := by
  let T := (P × P) × V
  let ℓ : T →L[ℝ] P × P := ContinuousLinearMap.fst ℝ _ _
  let r : T →L[ℝ] V := ContinuousLinearMap.snd ℝ _ _
  let j : P × P →L[ℝ] P × P :=
    (-ContinuousLinearMap.snd ℝ P P).prod (ContinuousLinearMap.fst ℝ P P)
  let i₁ : P × P →L[ℝ] T := ContinuousLinearMap.inl ℝ _ _
  let i₂ : V →L[ℝ] T := ContinuousLinearMap.inr ℝ _ _
  let χ : ℂ × T →L[ℝ] P × V :=
    (((ContinuousLinearMap.fst ℝ P P).comp ℓ).prod r).comp (ContinuousLinearMap.snd ℝ ℂ T)
  let J (q : ℂ × T) : T →L[ℝ] T :=
    i₁.comp (j.comp ℓ) + i₂.comp ((uncurry A (χ q)).comp r)
  let g (n : ℕ) (z : ℂ) : T := ((p n, 0), u n z)
  let w (z : ℂ) : T := ((p₀, 0), v z)
  have hχ (z : ℂ) (a b : P) (x : V) : χ (z, ((a, b), x)) = (a, x) := rfl
  have hJ (q : ℂ × T) (a b : P) (x : V) :
      J q ((a, b), x) = ((-b, a), uncurry A (χ q) x) := by
    change ((-b, a), 0) + (0, uncurry A (χ q) x) = _
    simp
  have hA' : ContDiffOn ℝ 1 (fun q ↦ uncurry A (χ q)) (χ ⁻¹' W) :=
    hA.comp χ.contDiff.contDiffOn (mapsTo_preimage χ W)
  have hJ' : ContDiffOn ℝ 1 J (χ ⁻¹' W) :=
    contDiffOn_const.add (contDiffOn_const.clm_comp (hA'.clm_comp contDiffOn_const))
  have hg (n : ℕ) : ContDiffOn ℝ ∞ (g n) Ω := contDiffOn_const.prodMk (hu n)
  have hgD (n : ℕ) (z : ℂ) (hz : z ∈ Ω) :
      fderiv ℝ (g n) z = i₂.comp (fderiv ℝ (u n) z) := by
    have hd := (hu n).contDiffAt (hΩ.mem_nhds hz) |>.differentiableAt (by simp)
    have hd := ((hasFDerivAt_const (𝕜 := ℝ) (p n, (0 : P)) z).prodMk hd.hasFDerivAt).fderiv
    change fderiv ℝ (g n) z = _ at hd
    rw [hd]
    ext ξ <;> rfl
  have hJsq (n : ℕ) (z : ℂ) (hz : z ∈ Ω) (ξ : T) :
      J (z, g n z) (J (z, g n z) ξ) = -ξ := by
    obtain ⟨⟨a, b⟩, x⟩ := ξ
    simp only [g, hJ, hχ, uncurry_apply_pair, hsq n z hz]
    rfl
  have hCR' (n : ℕ) (z : ℂ) (hz : z ∈ Ω) :
      fderiv ℝ (g n) z Complex.I = J (z, g n z) (fderiv ℝ (g n) z 1) := by
    simp only [hgD n z hz, ContinuousLinearMap.comp_apply]
    change ((0, 0), fderiv ℝ (u n) z Complex.I) =
      J (z, ((p n, 0), u n z)) ((0, 0), fderiv ℝ (u n) z 1)
    rw [hJ, hχ]
    simp only [uncurry_apply_pair, neg_zero, hCR n z hz]
  have hbd' (K : Set ℂ) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
      ∃ B, ∀ n, ∀ z ∈ K, ‖fderiv ℝ (g n) z‖ ≤ B := by
    obtain ⟨B, hB⟩ := hbd K hK hKΩ
    exact ⟨‖i₂‖ * B, fun n z hz ↦ (hgD n z (hKΩ hz)).symm ▸
      (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (hB n z hz) (norm_nonneg _))⟩
  have hlim' (z : ℂ) (hz : z ∈ Ω) : Tendsto (fun n ↦ g n z) atTop (𝓝 (w z)) :=
    (hp.prodMk_nhds tendsto_const_nhds).prodMk_nhds (hlim z hz)
  obtain ⟨hw, hlimD, hF⟩ := Floer.tendstoLocallyUniformlyOn_fderiv_of_floer
    (X := 0) (hW.preimage χ.continuous) hJ' contDiffOn_const hΩ
    (fun z hz ↦ show χ (z, w z) ∈ W from by simpa only [w, hχ] using hvW z hz)
    hg hJsq (fun n z hz ↦ by simpa using hCR' n z hz) hbd' hlim'
  have hv : ContDiffOn ℝ 1 v Ω := r.contDiff.comp_contDiffOn hw
  have hrD (z : ℂ) (hz : z ∈ Ω) :
      r.comp (fderiv ℝ w z) = fderiv ℝ v z := by
    exact (r.hasFDerivAt.comp z
      ((hw.contDiffAt (hΩ.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt).fderiv.symm
  let π : (ℂ →L[ℝ] T) →L[ℝ] (ℂ →L[ℝ] V) := ContinuousLinearMap.compL ℝ ℂ T V r
  refine ⟨hv, ?_, fun z hz ↦ ?_⟩
  · have h := π.uniformContinuous.comp_tendstoLocallyUniformlyOn hlimD
    refine (h.congr (fun n z hz ↦ ?_)).congr_right fun z hz ↦ ?_
    · change r.comp (fderiv ℝ (g n) z) = fderiv ℝ (u n) z
      rw [hgD n z hz]
      ext ξ
      rfl
    · exact hrD _ hz
  · have hrJ (ξ : T) : r (J (z, w z) ξ) = A p₀ (v z) (r ξ) := by
      obtain ⟨⟨a, b⟩, x⟩ := ξ
      change (J (z, ((p₀, 0), v z)) ((a, b), x)).2 = A p₀ (v z) x
      rw [hJ, hχ]
      rfl
    have h := congrArg r (hF z hz)
    rw [← hrD z hz, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    simpa only [Pi.zero_apply, zero_apply, sub_zero, hrJ] using h

end Derivative

section Concentration

variable {P V : Type*}
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A family with image in one compact coordinate set has a subsequence converging in
(C^1_{\mathrm{loc}}) off the finite concentration set. The energy in this statement is
the coordinate integral of the squared real-direction derivative. -/
theorem exists_C1_subseq_off_finset_of_jointlyContDiff_jHolomorphic
    {W : Set (P × V)} (hW : IsOpen W) {A : P → V → V →L[ℝ] V}
    (hA : ContDiffOn ℝ 2 (uncurry A) W)
    {C : Set P} {D : Set ℂ} {K : Set V}
    (hC : IsCompact C) (hD : IsCompact D) (hK : IsCompact K) (hCK : C ×ˢ K ⊆ W)
    (hsq : ∀ p ∈ C, ∀ x ∈ K, ∀ w, A p x (A p x w) = -w) :
    ∃ δ > 0, ∀ ⦃Ω : Set ℂ⦄ ⦃p : ℕ → P⦄ ⦃u : ℕ → ℂ → V⦄ ⦃E : ℝ⦄,
      IsOpen Ω → Ω ⊆ D → (∀ n, p n ∈ C) →
      (∀ n, ContDiffOn ℝ ∞ (u n) Ω) → (∀ n, MapsTo (u n) Ω K) →
      (∀ n, ∀ z ∈ Ω, fderiv ℝ (u n) z Complex.I = A (p n) (u n z) (fderiv ℝ (u n) z 1)) →
      (∀ n, IntegrableOn (fun z ↦ ‖fderiv ℝ (u n) z 1‖ ^ 2) Ω) →
      (∀ n, ∫ z in Ω, ‖fderiv ℝ (u n) z 1‖ ^ 2 ≤ E) →
      ∃ (φ : ℕ → ℕ) (p₀ : P) (Z : Finset ℂ) (v : ℂ → V), StrictMono φ ∧
        p₀ ∈ C ∧ Tendsto (p ∘ φ) atTop (𝓝 p₀) ∧ ↑Z ⊆ Ω ∧ Z.card * δ ≤ E ∧
        (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in ball z r ∩ Ω, ‖fderiv ℝ (u (φ n)) y 1‖ ^ 2) ∧
        ContDiffOn ℝ 1 v (Ω \ ↑Z) ∧ MapsTo v (Ω \ ↑Z) K ∧
        TendstoLocallyUniformlyOn (u ∘ φ) v atTop (Ω \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u (φ n))) (fderiv ℝ v) atTop (Ω \ ↑Z) ∧
        ∀ z ∈ Ω \ ↑Z, fderiv ℝ v z Complex.I = A p₀ (v z) (fderiv ℝ v z 1) := by
  let ℓ : P × (ℂ × V) →L[ℝ] P × V := (ContinuousLinearMap.fst ℝ _ _).prod
    ((ContinuousLinearMap.snd ℝ ℂ V).comp (ContinuousLinearMap.snd ℝ _ _))
  let A' (p : P) (q : ℂ × V) := A p q.2
  have hA' : ContDiffOn ℝ 2 (uncurry A') (ℓ ⁻¹' W) :=
    hA.comp ℓ.contDiff.contDiffOn (mapsTo_preimage ℓ W)
  have hsub : C ×ˢ (D ×ˢ K) ⊆ ℓ ⁻¹' W := fun q hq ↦ hCK ⟨hq.1, hq.2.2⟩
  obtain ⟨δ, hδ, hconv⟩ :=
    Floer.exists_pos_forall_tendsto_tendstoLocallyUniformlyOn_subseq_off_finset
      (X := 0) (hW.preimage ℓ.continuous) hA' contDiffOn_const hC hD hK hsub
      (fun p hp _ _ x hx ↦ hsq p hp x hx)
  refine ⟨δ, hδ, fun Ω p u E hΩ hΩD hp hu huK hCR hint hE ↦ ?_⟩
  obtain ⟨φ, p₀, Z, v, hφ, hp₀, hparam, hZ, hcard, hconc, hbd, -, hvK, hlim⟩ :=
    hconv hΩ hΩD hp (fun n ↦ (hu n).of_le (by simp))
      (fun n z hz ↦ by simpa [A'] using hCR n z hz) huK hint hE
  have hΩ' : IsOpen (Ω \ (Z : Set ℂ)) := hΩ.sdiff Z.finite_toSet.isClosed
  obtain ⟨hv, hder, hF⟩ := tendstoLocallyUniformlyOn_fderiv_of_jointlyContDiff_jHolomorphic
    hW (hA.of_le (by norm_num)) hΩ' hparam (fun z hz ↦ hCK ⟨hp₀, hvK hz⟩)
    (fun n ↦ (hu (φ n)).mono sdiff_subset)
    (fun n z hz ↦ hsq (p (φ n)) (hp (φ n)) (u (φ n) z) (huK (φ n) hz.1))
    (fun n z hz ↦ hCR (φ n) z hz.1) hbd (fun z hz ↦ hlim.tendsto_at hz)
  exact ⟨φ, p₀, Z, v, hφ, hp₀, hparam, hZ, hcard, hconc, hv, hvK, hlim, hder, hF⟩

end Concentration

end JainFirst
