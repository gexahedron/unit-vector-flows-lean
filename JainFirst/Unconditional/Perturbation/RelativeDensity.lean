module

public import JainFirst.Unconditional.Perturbation.RelativeExtension
public import JainFirst.Floer.ConsecutiveBlockSeedFamilyAction
public import JainFirst.Floer.ConsecutiveBlockSeedCompactSupport
public import JainFirst.Floer.ConsecutiveBlockSeedCovectors
public import JainFirst.Floer.CompactifiedHamiltonianSeeds
public import JainFirst.Floer.ConsecutiveBlockSeedGeometry
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
import all JainFirst.Floer.ConsecutiveBlockSeedHamiltonian
import all JainFirst.Floer.V5.Native.DenseCompactHamiltonianSeeds
import all JainFirst.Floer.ConsecutiveBlockSeedFamily
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Unconditional.Polygon.Spec.SelectedPair

/-!
# Relative Banach density of the selected seed directions (node `hamiltonian-relative-extension`, HRE-3)

Source: Seidel, *Fukaya categories and Picard–Lefschetz theory*, §9k and Remark 9.9. The
admissible deformations at arity `d₀` vanish near the ends and on the thin parts, keep the data
near the boundary faces, and on a nonempty open set `Ω_r` of every fibre they can be chosen
essentially arbitrarily; Sard–Smale only needs a dense Banach space of them. For the selected
family the Banach space is `ℓ¹`, and the arity-`n` deformations are the increments supported on the
coordinates of arity `n`.

* `selectedGeometry_form_add_arityOnly` (**supported directions**): an increment `b` supported on
  arity-`n` coordinates changes the arity-`n` Hamiltonian form by exactly
  `blockSeedHamiltonian n (selectedSeed n b) d`; it keeps every lower arity and the pair data
  (`agreeBelow_add_of_arityOnly`, HRE-1/HRE-2), and it vanishes off the compact body support
  (`blockSeedHamiltonian_eq_zero_off_bodyCompactSupport`), a compact subset of the open disc.
* `exists_blockSeedHamiltonian_sub_bound`: the own-arity seed action is bounded pointwise by the
  value of the seed at the core coordinate, with one constant for the domain.
* `selectedGeometry_relativeDensity` (**relative density**): every smooth covector field supported
  in the nonempty open free region `blockSeedFreeRegion d hn` is the uniform limit, on the whole
  surface and target, of the form increments of arity-`n` supported parameters.
-/

public noncomputable section

open Filter Function Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology TauCeti.ComplexManifold
  TauCeti.ManifoldWeakWhitney

namespace JainFirst.Unconditional.Perturbation

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Λ" => V5.Native.HamiltonianSeedParameters

/-! ### Pointwise control of the own-arity seed action -/

section Bound

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]

/-- A real covector on `ℂ` is bounded by its two coordinate values. -/
theorem norm_le_abs_one_add_abs_I (L : ℂ →L[ℝ] ℝ) : ‖L‖ ≤ |L 1| + |L Complex.I| := by
  refine L.opNorm_le_bound (by positivity) fun v ↦ ?_
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp
  have hL : L v = v.re * L 1 + v.im * L Complex.I := by
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hL, Real.norm_eq_abs]
  calc |v.re * L 1 + v.im * L Complex.I| ≤ |v.re| * |L 1| + |v.im| * |L Complex.I| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ ‖v‖ * |L 1| + ‖v‖ * |L Complex.I| := by
        gcongr
        · exact Complex.abs_re_le_norm v
        · exact Complex.abs_im_le_norm v
    _ = (|L 1| + |L Complex.I|) * ‖v‖ := by ring

omit [MetricSpace M] in
/-- The own-arity seed action is linear in the value of the seed at the core coordinate: it is
the combination of the two constant seeds `re` and `im`. -/
theorem blockSeedHamiltonian_eq_coordinates {n : ℕ} (d : PolygonDomain n) (hn : 1 ≤ n)
    (η : ℂ → M → ℂ →L[ℝ] ℝ) (z : ℂ) (x : M) :
    blockSeedHamiltonian n η d z x =
      (η (blockCoreDomainCoordinate d (ConsecutiveMarkBlock.entire hn) z) x 1) •
          blockSeedHamiltonian n (fun _ _ ↦ Complex.reCLM) d z x +
        (η (blockCoreDomainCoordinate d (ConsecutiveMarkBlock.entire hn) z) x Complex.I) •
          blockSeedHamiltonian n (fun _ _ ↦ Complex.imCLM) d z x := by
  rw [blockSeedHamiltonian_at_seed_arity η d hn, blockSeedHamiltonian_at_seed_arity _ d hn,
    blockSeedHamiltonian_at_seed_arity _ d hn]
  ext v
  set α := η (blockCoreDomainCoordinate d (ConsecutiveMarkBlock.entire hn) z) x
  set w := fderiv ℝ (blockCoreDomainCoordinate d (ConsecutiveMarkBlock.entire hn)) z v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    Complex.reCLM_apply, Complex.imCLM_apply]
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    apply Complex.ext <;> simp
  have hα : α w = w.re * α 1 + w.im * α Complex.I := by
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  change _ * α w = _
  rw [hα]
  ring

omit [MetricSpace M] in
/-- A constant seed acts independently of the target point. -/
theorem blockSeedHamiltonian_const_target {r n : ℕ} (d : PolygonDomain n) (c : ℂ →L[ℝ] ℝ)
    (z : ℂ) (x y : M) :
    blockSeedHamiltonian r (fun _ _ ↦ c) d z x = blockSeedHamiltonian r (fun _ _ ↦ c) d z y := by
  simp only [blockSeedHamiltonian]

/-- A constant seed acts continuously on the surface. -/
theorem blockSeedHamiltonian_continuousOn_const [IsManifold I ∞ M] {r n : ℕ} (d : PolygonDomain n)
    (c : ℂ →L[ℝ] ℝ) (x₀ : M) (v : ℂ) :
    ContinuousOn (fun z ↦ blockSeedHamiltonian r (fun _ _ ↦ c) d z x₀ v) d.surface := by
  have hc : ∀ v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞
      (fun p : ℂ × M ↦ (fun (_ : ℂ) (_ : M) ↦ c) p.1 p.2 v) :=
    fun _ ↦ contMDiff_const
  have hs := (blockSeedHamiltonian_smooth (I := I) (M := M) r (fun _ _ ↦ c) hc d v).continuousOn
  have hg : ContinuousOn (fun z : ℂ ↦ (z, x₀)) d.surface :=
    (continuous_id.prodMk continuous_const).continuousOn
  have h := hs.comp hg (fun z hz ↦ ⟨hz, mem_univ _⟩)
  exact h

/-- **Pointwise control.** On a domain of arity `n ≥ 2`, the own-arity seed action of a difference
of two seeds is bounded by one constant times the difference of their values at the core
coordinate. -/
theorem exists_blockSeedHamiltonian_sub_bound [IsManifold I ∞ M] {n : ℕ} (d : PolygonDomain n)
    (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (η η' : ℂ → M → ℂ →L[ℝ] ℝ), ∀ z ∈ d.surface, ∀ x : M,
      ‖blockSeedHamiltonian n η d z x - blockSeedHamiltonian n η' d z x‖ ≤
        C * ‖η (blockCoreDomainCoordinate d (ConsecutiveMarkBlock.entire (by omega)) z) x -
          η' (blockCoreDomainCoordinate d (ConsecutiveMarkBlock.entire (by omega)) z) x‖ := by
  have h₁ : 1 ≤ n := by omega
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨0, le_rfl, fun _ _ _ _ x ↦ (IsEmpty.false x).elim⟩
  set Gre : ℂ → ℂ →L[ℝ] ℝ := fun z ↦ blockSeedHamiltonian n (fun _ _ ↦ Complex.reCLM) d z x₀
    with hGre
  set Gim : ℂ → ℂ →L[ℝ] ℝ := fun z ↦ blockSeedHamiltonian n (fun _ _ ↦ Complex.imCLM) d z x₀
    with hGim
  have hcont (c : ℂ →L[ℝ] ℝ) (v : ℂ) :
      ContinuousOn (fun z ↦ blockSeedHamiltonian n (fun _ _ ↦ c) d z x₀ v) d.surface :=
    blockSeedHamiltonian_continuousOn_const (I := I) d c x₀ v
  set F : ℂ → ℝ := fun z ↦ |Gre z 1| + |Gre z Complex.I| + |Gim z 1| + |Gim z Complex.I| with hFdef
  have hF : ContinuousOn F d.surface := by
    have h1 := (hcont Complex.reCLM 1).abs
    have h2 := (hcont Complex.reCLM Complex.I).abs
    have h3 := (hcont Complex.imCLM 1).abs
    have h4 := (hcont Complex.imCLM Complex.I).abs
    exact ((h1.add h2).add h3).add h4
  have hK := isCompact_blockBodyCompactSupport d
  have hKs : blockBodyCompactSupport d ⊆ d.surface := fun z hz ↦
    DiscBoundaryExpansion.openDisc_subset_surface d (blockBodyCompactSupport_subset_openDisc d hz)
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn (hF.mono hKs)
  refine ⟨max C₀ 0, le_max_right _ _, fun η η' z hz x ↦ ?_⟩
  by_cases hzK : z ∈ blockBodyCompactSupport d
  · have hdiff : blockSeedHamiltonian n η d z x - blockSeedHamiltonian n η' d z x =
        ((η (blockCoreDomainCoordinate d (ConsecutiveMarkBlock.entire h₁) z) x -
            η' (blockCoreDomainCoordinate d (ConsecutiveMarkBlock.entire h₁) z) x) 1) • Gre z +
          ((η (blockCoreDomainCoordinate d (ConsecutiveMarkBlock.entire h₁) z) x -
            η' (blockCoreDomainCoordinate d (ConsecutiveMarkBlock.entire h₁) z) x) Complex.I) •
            Gim z := by
      rw [blockSeedHamiltonian_eq_coordinates d h₁ η, blockSeedHamiltonian_eq_coordinates d h₁ η',
        blockSeedHamiltonian_const_target d _ z x x₀, blockSeedHamiltonian_const_target d _ z x x₀]
      simp only [hGre, hGim]
      ext v
      simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
      ring
    rw [hdiff]
    set α := η (blockCoreDomainCoordinate d (ConsecutiveMarkBlock.entire h₁) z) x -
      η' (blockCoreDomainCoordinate d (ConsecutiveMarkBlock.entire h₁) z) x
    have h1 : |α 1| ≤ ‖α‖ := by
      simpa using α.le_opNorm 1
    have hI : |α Complex.I| ≤ ‖α‖ := by
      simpa using α.le_opNorm Complex.I
    have hFz : F z ≤ max C₀ 0 := by
      have := hC₀ z hzK
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_max_left _ _))
    calc ‖α 1 • Gre z + α Complex.I • Gim z‖ ≤ |α 1| * ‖Gre z‖ + |α Complex.I| * ‖Gim z‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ‖α‖ * (|Gre z 1| + |Gre z Complex.I|) + ‖α‖ * (|Gim z 1| + |Gim z Complex.I|) := by
          gcongr
          · exact norm_le_abs_one_add_abs_I _
          · exact norm_le_abs_one_add_abs_I _
      _ = ‖α‖ * F z := by rw [hFdef]; ring
      _ ≤ ‖α‖ * max C₀ 0 := by gcongr
      _ = max C₀ 0 * ‖α‖ := mul_comm _ _
  · rw [blockSeedHamiltonian_eq_zero_off_bodyCompactSupport η d hn hz hzK,
      blockSeedHamiltonian_eq_zero_off_bodyCompactSupport η' d hn hz hzK, sub_zero, norm_zero]
    exact mul_nonneg (le_max_right _ _) (norm_nonneg _)

end Bound

/-! ### Uniform closeness from closeness in the seed topology -/

section Seeds

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [MetricSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]

local notation "Iₛ" => (ModelWithCorners.prod 𝓘(ℝ,ℂ) I)
local notation "F" => (ℂ →L[ℝ] ℝ)

omit [I.Boundaryless] in
/-- Closeness in the (C¹) seed topology on the compact source `OnePoint ℂ × M` implies uniform
closeness of the values. -/
theorem eventually_uniform_close (g : C^∞⟮Iₛ, OnePoint ℂ × M; 𝓘(ℝ,F), F⟯) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h : C^1⟮Iₛ, OnePoint ℂ × M; 𝓘(ℝ,F), F⟯ in 𝓝 (V5.Native.hamiltonianSeedToC1 g),
      ∀ p : OnePoint ℂ × M, ‖h p - g p‖ < δ := by
  have : LocallyCompactSpace (ModelProd ℂ H) := ModelWithCorners.locallyCompactSpace Iₛ
  have hev := ContMDiffMap.continuous_eval_manifoldWeakWhitney (I := Iₛ) (J := 𝓘(ℝ,F))
    (M := OnePoint ℂ × M) (N := F) (n := 1)
  have hc : Continuous (fun q : C^1⟮Iₛ, OnePoint ℂ × M; 𝓘(ℝ,F), F⟯ × (OnePoint ℂ × M) ↦
      ‖q.1 q.2 - g q.2‖) :=
    (hev.sub (g.contMDiff.continuous.comp continuous_snd)).norm
  have hall := (isCompact_univ : IsCompact (univ : Set (OnePoint ℂ × M))).eventually_forall_of_forall_eventually
    (x₀ := V5.Native.hamiltonianSeedToC1 g)
    (P := fun (h : C^1⟮Iₛ, OnePoint ℂ × M; 𝓘(ℝ,F), F⟯) p ↦ ‖h p - g p‖ < δ) fun p _ ↦ by
      have h0 : ‖(V5.Native.hamiltonianSeedToC1 g) p - g p‖ = 0 := by
        rw [show (V5.Native.hamiltonianSeedToC1 g) p = g p from rfl, sub_self, norm_zero]
      exact (hc.tendsto (V5.Native.hamiltonianSeedToC1 g, p)).eventually
        (gt_mem_nhds (by rw [h0]; exact hδ))
  exact hall.mono fun h hh p ↦ hh p (mem_univ p)

end Seeds

/-! ### The selected family -/

section Directions

variable (E : Type) [Fintype E]

/-- The arity-`n` singleton direction, rescaled by its positive weight. -/
@[expose] def selectedDirection (n j : ℕ) : Λ :=
  (Polygon.selectedSeedWeight E (Nat.pair n j))⁻¹ • lp.single 1 (Nat.pair n j) (1 : ℝ)

theorem selectedDirection_arityOnly (n j : ℕ) : ArityOnly n (selectedDirection E n j) := by
  intro k hk
  have hne : k ≠ Nat.pair n j := by
    rintro rfl
    exact hk (by rw [Nat.unpair_pair])
  simp only [selectedDirection, lp.coeFn_smul, Pi.smul_apply, lp.single_apply,
    Pi.single_eq_of_ne hne, smul_zero]

/-- The rescaled singleton direction reads exactly the seed field `j` at arity `n`. -/
theorem selectedSeed_selectedDirection (n j : ℕ) :
    Polygon.selectedSeed E n (selectedDirection E n j) =
      fun (ζ : ℂ) y ↦ Polygon.selectedSeedField E j ((ζ : OnePoint ℂ), y) := by
  funext ζ y
  change Polygon.selectedSeedCoefficient E n ζ y (selectedDirection E n j) = _
  rw [selectedDirection, map_smul, Polygon.selectedSeedCoefficient_single, ite_eq_left rfl,
    smul_smul, inv_mul_cancel₀ (Polygon.selectedSeedWeight_pos E _).ne', one_smul]

end Directions

section Selected

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Mₛ" => (Dart E → UnitSphere)

/-- The arity-`n` Hamiltonian form of a selected geometry is the block form plus the effective seed
sum of the parameter. -/
theorem selectedGeometry_form (a : Λ) {n : ℕ} (X : Fin (n + 1) → Option V2.Label)
    (d : PolygonDomain n) (z : ℂ) (x : Mₛ) :
    ((Polygon.selectedGeometry G φ a).polygonData n X d).hamiltonianForm z x =
      ((Polygon.selectedBlockGeometry G φ).polygonData n X d).hamiltonianForm z x +
        blockSeedFamilyHamiltonian (fun r ↦ Polygon.selectedSeed E r a) d z x := by
  unfold Polygon.selectedGeometry blockSeedParameterGeometry
  exact blockSeedFamilyFloerGeometry_form _ _ _ X d z x

/-- **HRE-3(a), supported directions.** An increment supported on the coordinates of arity
`n ≥ 2` changes the arity-`n` Hamiltonian form by exactly the own-arity seed action of that
increment. (It keeps the lower arities and the pair data: `agreeBelow_add_of_arityOnly`.) -/
theorem selectedGeometry_form_add_arityOnly (a : Λ) {n : ℕ} (hn : 2 ≤ n) {b : Λ}
    (hb : ArityOnly n b) (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n) (z : ℂ)
    (x : Mₛ) :
    ((Polygon.selectedGeometry G φ (a + b)).polygonData n X d).hamiltonianForm z x =
      ((Polygon.selectedGeometry G φ a).polygonData n X d).hamiltonianForm z x +
        blockSeedHamiltonian n (Polygon.selectedSeed E n b) d z x := by
  rw [selectedGeometry_form, selectedGeometry_form, add_assoc]
  congr 1
  ext v
  have hCLM (c : Λ) : blockSeedFamilyHamiltonian (fun r ↦ Polygon.selectedSeed E r c) d z x v =
      blockSeedFamilyParameterCLM (Polygon.selectedSeedCoefficient E) d z x v c := by
    rw [blockSeedFamilyParameterCLM_apply]
    rfl
  have hb' : blockSeedFamilyParameterCLM (Polygon.selectedSeedCoefficient E) d z x v b =
      blockSeedHamiltonian n (Polygon.selectedSeed E n b) d z x v := by
    apply blockSeedFamilyParameterCLM_apply_singleton _ n hn
    intro j w y
    by_cases hj : j = n
    · subst hj
      rw [ite_eq_left rfl]
      rfl
    · rw [ite_eq_right hj]
      exact clm_eq_zero_of_vanish _ (fun k ↦ (Nat.unpair k).1 = j)
        (fun k hk ↦ selectedSeedCoefficient_single_of_ne E j k hk w y)
        (fun k hk ↦ hb k (by rw [hk]; exact hj))
  rw [add_apply, hCLM, hCLM, map_add, hb']

/-- The own-arity increments vanish off the compact body support of the domain, a compact subset
of the open disc (away from the ends and the boundary). -/
theorem selectedGeometry_form_add_arityOnly_support (a : Λ) {n : ℕ} (hn : 2 ≤ n) {b : Λ}
    (hb : ArityOnly n b) (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n) {z : ℂ}
    (hz : z ∈ d.surface) (hOut : z ∉ blockBodyCompactSupport d) (x : Mₛ) :
    ((Polygon.selectedGeometry G φ (a + b)).polygonData n X d).hamiltonianForm z x =
      ((Polygon.selectedGeometry G φ a).polygonData n X d).hamiltonianForm z x := by
  rw [selectedGeometry_form_add_arityOnly G φ a hn hb X d z x,
    blockSeedHamiltonian_eq_zero_off_bodyCompactSupport _ d hn hz hOut x, add_zero]

/-- **HRE-3(b), relative Banach density (Seidel §9k, Remark 9.9).** On every domain `d` of
arity `n ≥ 2`, every smooth covector field `K` supported in the nonempty open free region
`blockSeedFreeRegion d hn` is approximated uniformly, on the whole surface and the whole target,
by the form increment of an `ℓ¹` parameter supported on the arity-`n` coordinates (a rescaled
singleton direction). Such increments keep the faces (`agreeBelow_add_of_arityOnly`,
`selectedGeometry_relativeExtension`). -/
theorem selectedGeometry_relativeDensity (a : Λ) {n : ℕ} (hn : 2 ≤ n)
    (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n) (K : ℂ → Mₛ → ℂ →L[ℝ] ℝ)
    (hK : ∀ v, ContMDiff (𝓘(ℝ,ℂ).prod (sphereProductModel (Dart E))) 𝓘(ℝ) ∞
      (fun p : ℂ × Mₛ ↦ K p.1 p.2 v))
    (hSupport : ∀ z ∉ blockSeedFreeRegion d hn, ∀ x, K z x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Λ, ArityOnly n b ∧ ∀ z ∈ d.surface, ∀ x : Mₛ,
      ‖((Polygon.selectedGeometry G φ (a + b)).polygonData n X d).hamiltonianForm z x -
          ((Polygon.selectedGeometry G φ a).polygonData n X d).hamiltonianForm z x - K z x‖ ≤ ε := by
  obtain ⟨f, hf⟩ := exists_blockSeedHamiltonian_eq_compactified_covector d hn K hK hSupport
  obtain ⟨C, hC, hBound⟩ := exists_blockSeedHamiltonian_sub_bound
    (I := sphereProductModel (Dart E)) (M := Mₛ) d hn
  have hδ : 0 < ε / (C + 1) := div_pos hε (by linarith)
  have hU := eventually_uniform_close (I := sphereProductModel (Dart E)) (M := Mₛ) f hδ
  obtain ⟨_, ⟨hh, ⟨j, rfl⟩⟩⟩ := mem_closure_iff_nhds.mp (Polygon.selectedSeedField_dense E f) _ hU
  refine ⟨selectedDirection E n j, selectedDirection_arityOnly E n j, fun z hz x ↦ ?_⟩
  rw [selectedGeometry_form_add_arityOnly G φ a hn (selectedDirection_arityOnly E n j) X d z x,
    add_sub_cancel_left, selectedSeed_selectedDirection, ← hf z hz x]
  refine (hBound _ _ z hz x).trans ?_
  set ζ := blockCoreDomainCoordinate d (ConsecutiveMarkBlock.entire (by omega : 1 ≤ n)) z
  have hclose := hh ((ζ : OnePoint ℂ), x)
  change ‖Polygon.selectedSeedField E j ((ζ : OnePoint ℂ), x) - f ((ζ : OnePoint ℂ), x)‖ < _ at hclose
  calc C * ‖Polygon.selectedSeedField E j ((ζ : OnePoint ℂ), x) - f ((ζ : OnePoint ℂ), x)‖
      ≤ C * (ε / (C + 1)) := by gcongr
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith

/-- **HRE-3(b), relative Banach density in the seed (C¹) topology (Seidel §9k, Remark 9.9).** Every
smooth covector field `K` supported in the free region `blockSeedFreeRegion d hn` of a domain of
arity `n ≥ 2` is the own-arity action of a smooth compactified seed `g`, and every neighbourhood of
`g` in the (C¹) seed topology contains the seed field of an `ℓ¹` parameter `b` supported on the
arity-`n` coordinates; the form increment of `b` is exactly the own-arity action of that seed field.
Any continuous map out of the (C¹) seed space (in particular the universal linearized operator's
parameter term) therefore sends the increments densely onto the image of the arbitrary field `g`. -/
theorem selectedGeometry_relativeDensity_seedTopology (a : Λ) {n : ℕ} (hn : 2 ≤ n)
    (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n) (K : ℂ → Mₛ → ℂ →L[ℝ] ℝ)
    (hK : ∀ v, ContMDiff (𝓘(ℝ,ℂ).prod (sphereProductModel (Dart E))) 𝓘(ℝ) ∞
      (fun p : ℂ × Mₛ ↦ K p.1 p.2 v))
    (hSupport : ∀ z ∉ blockSeedFreeRegion d hn, ∀ x, K z x = 0) :
    ∃ g : C^∞⟮(𝓘(ℝ,ℂ)).prod (sphereProductModel (Dart E)), OnePoint ℂ × Mₛ;
        𝓘(ℝ,ℂ →L[ℝ] ℝ), ℂ →L[ℝ] ℝ⟯,
      (∀ z ∈ d.surface, ∀ x, blockSeedHamiltonian n (fun ζ y ↦ g ((ζ : OnePoint ℂ), y)) d z x =
        K z x) ∧
      ∀ U ∈ 𝓝 (V5.Native.hamiltonianSeedToC1 g), ∃ (b : Λ)
        (f : C^∞⟮(𝓘(ℝ,ℂ)).prod (sphereProductModel (Dart E)), OnePoint ℂ × Mₛ;
          𝓘(ℝ,ℂ →L[ℝ] ℝ), ℂ →L[ℝ] ℝ⟯),
        ArityOnly n b ∧ V5.Native.hamiltonianSeedToC1 f ∈ U ∧
        Polygon.selectedSeed E n b = (fun (ζ : ℂ) y ↦ f ((ζ : OnePoint ℂ), y)) ∧
        ∀ (z : ℂ) (x : Mₛ),
          ((Polygon.selectedGeometry G φ (a + b)).polygonData n X d).hamiltonianForm z x =
            ((Polygon.selectedGeometry G φ a).polygonData n X d).hamiltonianForm z x +
              blockSeedHamiltonian n (fun ζ y ↦ f ((ζ : OnePoint ℂ), y)) d z x := by
  obtain ⟨g, hg⟩ := exists_blockSeedHamiltonian_eq_compactified_covector d hn K hK hSupport
  refine ⟨g, hg, fun U hU ↦ ?_⟩
  obtain ⟨_, ⟨hh, ⟨j, rfl⟩⟩⟩ := mem_closure_iff_nhds.mp (Polygon.selectedSeedField_dense E g) U hU
  refine ⟨selectedDirection E n j, Polygon.selectedSeedField E j, selectedDirection_arityOnly E n j,
    hh, selectedSeed_selectedDirection E n j, fun z x ↦ ?_⟩
  rw [selectedGeometry_form_add_arityOnly G φ a hn (selectedDirection_arityOnly E n j) X d z x,
    selectedSeed_selectedDirection]

end Selected

end JainFirst.Unconditional.Perturbation
