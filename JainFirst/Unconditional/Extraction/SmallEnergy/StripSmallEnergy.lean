module

public import JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryOneSided
public import JainFirst.Unconditional.Extraction.SmallEnergy.StripCharts
public import JainFirst.Unconditional.Extraction.SmallEnergy.StripAffine
import all JainFirst.StripBubble2Native
import all JainFirst.Floer.Strip

/-!
# Small energy, strips: clause SE-S

Clause SE-S of the node `small-energy` (McDuff–Salamon, *J-holomorphic curves*, 2nd ed.,
Lemma 4.3.1 (i), (ii), §8.1, Remark 4.3.2; Frauenfelder–Zehmisch, arXiv 1403.6139v2, §2.2) for
native Floer strips `u : Floer.Strip (P p) x y` of a family of strip data `P p` with
`J_t = J₀` at `t = 0, 1`, boundary conditions on compact embedded Lagrangians, at every point `z`
of the closed strip (both edges included), radii `r ≤ 1/4`, relative balls `B_r(z) ∩ S`:
`r² + ∫_{B_r(z) ∩ S} e < δ ⇒ r² ‖d(ι ∘ u)(z)‖² ≤ C (r² + ∫ e)` and
`r² e_S(u)(z) ≤ C (r² + ∫ e)`, derivatives within the closed strip `S`, `e` the native strip
density `Floer.stripDensity` and `e_S` the energy density within `S` (`floerEnergyDensityWithin`).

The proof reads a strip near its lower edge through the translation `q ↦ (s₀, 0) + q` and near its
upper edge through the half-turn `q ↦ (s₀, 1) - q` (TauCeti's rescaling with `ε = ±1`,
`Floer.Strip.rescaled_intrinsic_equation`, `Floer.Strip.rescaled_density`), and applies clause
SE-B (`exists_uniform_smallEnergy_boundary_oneSided`) to the reparametrized maps on a fixed compact
window: the data `stripLowerJ`, `stripLowerKt` and `stripUpperJ`, `stripUpperKt` do not depend on
the length coordinate. Relative balls with centre at height `≥ r` are full balls, so SE-B also
covers the interior.

* `exists_uniform_smallEnergy_strip`: SE-S for a family converging up to the edges
  (`HalfChartDataConvergeWithin` for the two readings).
* `exists_smallEnergy_strip`: SE-S for a single strip datum (constant family; no convergence
  hypothesis).
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set Topology TauCeti
open scoped Manifold OnePoint

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

section Sets

theorem convex_closedStrip : Convex ℝ Floer.closedStrip :=
  (convex_Icc (0 : ℝ) 1).is_linear_preimage (LinearMap.snd ℝ ℝ ℝ).isLinear

theorem uniqueDiffOn_closedStrip : UniqueDiffOn ℝ Floer.closedStrip := by
  refine uniqueDiffOn_convex convex_closedStrip ⟨((0 : ℝ), (1 / 2 : ℝ)), mem_interior.2
    ⟨Floer.openStrip, fun z hz ↦ Ioo_subset_Icc_self hz,
      isOpen_Ioo.preimage continuous_snd, by norm_num⟩⟩

theorem volume_setOf_snd_eq (a : ℝ) : volume {y : ℝ × ℝ | y.2 = a} = 0 := by
  have h : {y : ℝ × ℝ | y.2 = a} = univ ×ˢ {a} := by ext y; simp
  rw [h, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

theorem closedStrip_ae_le_openStrip {S : Set (ℝ × ℝ)} (hS : S ⊆ Floer.closedStrip) :
    S ≤ᵐ[volume] Floer.openStrip := by
  refine ae_subset.2 (measure_mono_null ?_
    (measure_union_null (volume_setOf_snd_eq 0) (volume_setOf_snd_eq 1)))
  intro y hy
  have h1 := hS hy.1
  have h2 := hy.2
  simp only [Floer.closedStrip, Floer.openStrip, mem_ofPred_eq, mem_Icc, mem_Ioo, not_and_or,
    not_lt] at h1 h2
  rcases h2 with h2 | h2
  · exact Or.inl (le_antisymm h2 h1.1)
  · exact Or.inr (le_antisymm h1.2 h2)

theorem dist_affine (c : ℝ × ℝ) {ε : ℝ} (hε : |ε| = 1) (y z : ℝ × ℝ) :
    dist (c + ε • y) (c + ε • z) = dist y z := by
  rw [dist_add_left, dist_smul₀, Real.norm_eq_abs, hε, one_mul]

theorem preimage_affine_ball (c : ℝ × ℝ) {ε : ℝ} (hε : |ε| = 1) (z : ℝ × ℝ) (r : ℝ) :
    (fun q ↦ c + ε • q) ⁻¹' ball (c + ε • z) r = ball z r := by
  ext q
  simp only [mem_preimage, mem_ball, dist_affine c hε]

theorem preimage_affine_closedStrip {c : ℝ × ℝ} {ε : ℝ}
    (h : (ε = 1 ∧ c.2 = 0) ∨ (ε = -1 ∧ c.2 = 1)) :
    (fun q ↦ c + ε • q) ⁻¹' Floer.closedStrip = Floer.closedStrip := by
  ext q
  rcases h with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
  · simp [Floer.closedStrip, hc]
  · simp only [Floer.closedStrip, mem_preimage, mem_ofPred_eq, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, hc, mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

theorem affine_mem_openStrip {c : ℝ × ℝ} {ε : ℝ} (h : (ε = 1 ∧ c.2 = 0) ∨ (ε = -1 ∧ c.2 = 1))
    {q : ℝ × ℝ} (h0 : 0 < q.2) (h1 : q.2 < 1) : c + ε • q ∈ Floer.openStrip := by
  rcases h with ⟨rfl, hc⟩ | ⟨rfl, hc⟩
  · simp only [Floer.openStrip, mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul, hc,
      mem_Ioo]
    constructor <;> linarith
  · simp only [Floer.openStrip, mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul, hc,
      mem_Ioo]
    constructor <;> linarith

theorem ball_inter_closedStrip {z : ℝ × ℝ} {r : ℝ} (hz : z.2 ≤ 1 / 2) (hr : r ≤ 1 / 4) :
    ball z r ∩ Floer.closedStrip = ball z r ∩ upperHalf := by
  ext y
  constructor
  · exact fun h ↦ ⟨h.1, mem_upperHalf.2 h.2.1⟩
  · intro h
    refine ⟨h.1, mem_upperHalf.1 h.2, ?_⟩
    have hd := mem_ball.1 h.1
    rw [Prod.dist_eq] at hd
    have h2 : |y.2 - z.2| < r := by
      have := (le_max_right _ _).trans_lt hd; rwa [Real.dist_eq] at this
    linarith [(abs_lt.1 h2).2]

theorem measurePreserving_affine (c : ℝ × ℝ) {ε : ℝ} (h : ε = 1 ∨ ε = -1) :
    MeasurePreserving (fun q : ℝ × ℝ ↦ c + ε • q) volume volume := by
  have h1 : ∀ a : ℝ, MeasurePreserving (fun s : ℝ ↦ a + ε * s) volume volume := by
    intro a
    rcases h with rfl | rfl
    · simp only [one_mul]
      exact measurePreserving_add_left volume a
    · have : (fun s : ℝ ↦ a + -1 * s) = fun s ↦ a - s := by funext s; ring
      rw [this]
      exact volume.measurePreserving_sub_left a
  have h2 := (h1 c.1).prod (h1 c.2)
  rw [← Measure.volume_eq_prod] at h2
  convert h2 using 1
  funext q
  ext <;> simp

theorem measurableEmbedding_affine (c : ℝ × ℝ) {ε : ℝ} (h : ε ≠ 0) :
    MeasurableEmbedding (fun q : ℝ × ℝ ↦ c + ε • q) :=
  (Homeomorph.addLeft c).measurableEmbedding.comp
    (Homeomorph.smulOfNeZero ε h).measurableEmbedding

end Sets

section Strip

variable {E H M : Type} {H₀ H₁ F₀ F₁ N₀ N₁ Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ω : SmoothTwoForm I M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
theorem domainStructure_congr (D : Floer.StripData ω) {z z' : ℝ × ℝ} (h : z.2 = z'.2) :
    D.domainStructure z = D.domainStructure z' := by
  unfold Floer.StripData.domainStructure
  rw [h]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
theorem domainStructure_apply (D : Floer.StripData ω) (z : ℝ × ℝ) (x : M)
    (v : TangentSpace I x) :
    D.domainStructure z x v = D.complexStructure.tangentEndomorphism (z.2, x) v := by
  simp only [Floer.StripData.domainStructure,
    ContMDiffAlmostComplexStructure.almostComplexStructureAt_apply,
    ContMDiffAlmostComplexStructureFamily.freeze_apply]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
theorem stripMap_mem_lower {D : Floer.StripData ω} {L₀ L₁ : Set M}
    {x y : Floer.HamiltonianChord D L₀ L₁} (u : Floer.Strip D x y) {z : ℝ × ℝ} (hz : z.2 = 0) :
    Floer.stripMap u.map z ∈ L₀ := by
  have h : Floer.chordParameter z.2 = Floer.chordStart := by
    apply Subtype.ext
    simp [Floer.chordParameter, hz]
  simp only [Floer.stripMap]
  rw [h]
  exact u.atLower _

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
theorem stripMap_mem_upper {D : Floer.StripData ω} {L₀ L₁ : Set M}
    {x y : Floer.HamiltonianChord D L₀ L₁} (u : Floer.Strip D x y) {z : ℝ × ℝ} (hz : z.2 = 1) :
    Floer.stripMap u.map z ∈ L₁ := by
  have h : Floer.chordParameter z.2 = Floer.chordFinish := by
    apply Subtype.ext
    simp [Floer.chordParameter, hz]
  simp only [Floer.stripMap]
  rw [h]
  exact u.atUpper _

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **One reading of a strip.** If, for a reparametrization `A q = c + ε q` (the translation
`ε = 1`, `c.2 = 0`, or the half-turn `ε = -1`, `c.2 = 1`), the boundary estimate holds for the
reparametrized data at one member, then the strip estimate holds at `z = A z'` for every
centre `z'` above the edge at height `≤ 1/2` and every radius `r ≤ 1/4`. -/
theorem strip_reading {ι : M → Y} (hι : ContMDiff I 𝓘(ℝ, Y) 1 ι)
    {D : Floer.StripData ω} {L₀ L₁ : Set M} {x y : Floer.HamiltonianChord D L₀ L₁}
    (u : Floer.Strip D x y) {c : ℝ × ℝ} {ε : ℝ} (hcε : (ε = 1 ∧ c.2 = 0) ∨ (ε = -1 ∧ c.2 = 1))
    {J' : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    {Kt' : ℝ × ℝ → M → ℝ} (hJ' : ∀ q, J' q = D.domainStructure (c + ε • q))
    (hKt' : Kt' = fun q x ↦ ε * D.hamiltonian ((c + ε • q).2, x))
    {L : Set M} (hL : ∀ q : ℝ × ℝ, q.2 = 0 → Floer.stripMap u.map (c + ε • q) ∈ L)
    {Dset : Set (ℝ × ℝ)} (hDset : closedBall (0 : ℝ × ℝ) (3 / 4) ∩ upperHalf ⊆ Dset)
    {δ C : ℝ}
    (hSE : ∀ ⦃w : ℝ × ℝ → M⦄ ⦃z₀ : ℝ × ℝ⦄ ⦃r : ℝ⦄, 0 < r → z₀ ∈ upperHalf →
      ball z₀ r ∩ upperHalf ⊆ Dset →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 w (ball z₀ r ∩ upperHalf) →
      (∀ y ∈ ball z₀ r, 0 < y.2 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J' y (w y)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) Kt' w y).toLinearMap) →
      (∀ y ∈ ball z₀ r, y.2 = 0 → w y ∈ L) →
      IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) Kt' w) (ball z₀ r ∩ upperHalf) →
      r ^ 2 + ∫ y in ball z₀ r ∩ upperHalf, ω.floerEnergyDensity (fun _ _ ↦ 0) Kt' w y < δ →
      r ^ 2 * ‖fderivWithin ℝ (ι ∘ w) upperHalf z₀‖ ^ 2 ≤
          C * (r ^ 2 + ∫ y in ball z₀ r ∩ upperHalf,
            ω.floerEnergyDensity (fun _ _ ↦ 0) Kt' w y) ∧
        r ^ 2 * floerEnergyDensityWithin ω (fun _ _ ↦ 0) Kt' w upperHalf z₀ ≤
          C * (r ^ 2 + ∫ y in ball z₀ r ∩ upperHalf,
            ω.floerEnergyDensity (fun _ _ ↦ 0) Kt' w y))
    {z' : ℝ × ℝ} (hz'1 : z'.1 = 0) (hz'0 : 0 ≤ z'.2) (hz'2 : z'.2 ≤ 1 / 2) {r : ℝ} (hr : 0 < r)
    (hr4 : r ≤ 1 / 4)
    (hE : r ^ 2 + ∫ y in ball (c + ε • z') r ∩ Floer.closedStrip, Floer.stripDensity D u.map y < δ) :
    r ^ 2 * ‖fderivWithin ℝ (ι ∘ Floer.stripMap u.map) Floer.closedStrip (c + ε • z')‖ ^ 2 ≤
        C * (r ^ 2 + ∫ y in ball (c + ε • z') r ∩ Floer.closedStrip,
          Floer.stripDensity D u.map y) ∧
      r ^ 2 * floerEnergyDensityWithin ω (fun _ _ ↦ 0) (fun w x ↦ D.hamiltonian (w.2, x))
          (Floer.stripMap u.map) Floer.closedStrip (c + ε • z') ≤
        C * (r ^ 2 + ∫ y in ball (c + ε • z') r ∩ Floer.closedStrip,
          Floer.stripDensity D u.map y) := by
  subst hKt'
  set A : ℝ × ℝ → ℝ × ℝ := fun q ↦ c + ε • q with hA_def
  have hε1 : |ε| = 1 := by rcases hcε with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have hε0 : ε ≠ 0 := by rcases hcε with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hε2 : ε ^ 2 = 1 := by rcases hcε with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hεpm : ε = 1 ∨ ε = -1 := by rcases hcε with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hpre : A ⁻¹' Floer.closedStrip = Floer.closedStrip := preimage_affine_closedStrip hcε
  have hS : A ⁻¹' (ball (c + ε • z') r ∩ Floer.closedStrip) = ball z' r ∩ upperHalf := by
    rw [preimage_inter, preimage_affine_ball c hε1, hpre, ball_inter_closedStrip hz'2 hr4]
  set w : ℝ × ℝ → M := fun q ↦ Floer.stripMap u.map (c + ε • q) with hw_def
  -- The window.
  have hwin : ball z' r ∩ upperHalf ⊆ Dset := by
    intro q hq
    refine hDset ⟨?_, hq.2⟩
    have hd := mem_ball.1 hq.1
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
    rw [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := (le_max_left _ _).trans_lt hd
    have h2 := (le_max_right _ _).trans_lt hd
    rw [hz'1, sub_zero] at h1
    refine max_le (by linarith) (abs_le.2 ⟨by linarith [mem_upperHalf.1 hq.2], ?_⟩)
    linarith [(abs_lt.1 h2).2]
  have hlt1 : ∀ q ∈ ball z' r, q.2 < 1 := by
    intro q hq
    have hd := mem_ball.1 hq
    rw [Prod.dist_eq, Real.dist_eq] at hd
    have h2 := (le_max_right _ _).trans_lt hd
    linarith [(abs_lt.1 h2).2]
  -- Regularity of the reading.
  have hAc : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (⊤ : ℕ∞) A := by
    refine ContDiff.contMDiff ?_
    show ContDiff ℝ _ (fun q : ℝ × ℝ ↦ c + ε • q)
    fun_prop
  have hmaps : MapsTo A (ball z' r ∩ upperHalf) Floer.closedStrip := by
    intro q hq
    have : q ∈ A ⁻¹' (ball (c + ε • z') r ∩ Floer.closedStrip) := hS ▸ hq
    exact this.2
  have hw : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 w (ball z' r ∩ upperHalf) :=
    (u.smooth.of_le (by simp)).comp (hAc.of_le (by simp)).contMDiffOn hmaps
  -- The equation.
  have heq : ∀ q ∈ ball z' r, 0 < q.2 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J' q (w q)) (ω.perturbedMFDeriv (fun _ _ ↦ 0)
        (fun q x ↦ ε * D.hamiltonian ((c + ε • q).2, x)) w q).toLinearMap := by
    intro q hq hq2
    rw [hJ' q]
    exact u.rescaled_intrinsic_equation hε0 (affine_mem_openStrip hcε hq2 (hlt1 q hq))
  -- Densities and energies.
  have hdens : ∀ q, ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun q x ↦ ε * D.hamiltonian ((c + ε • q).2, x)) w q =
      Floer.stripDensity D u.map (A q) := by
    intro q
    rw [u.rescaled_density c q ε, hε2, one_mul]
  have hmp := measurePreserving_affine c hεpm
  have hme := measurableEmbedding_affine c hε0
  have hintS : IntegrableOn (Floer.stripDensity D u.map)
      (ball (c + ε • z') r ∩ Floer.closedStrip) :=
    u.finiteEnergy.mono_set_ae (closedStrip_ae_le_openStrip inter_subset_right)
  have hfun : ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun q x ↦ ε * D.hamiltonian ((c + ε • q).2, x)) w =
      Floer.stripDensity D u.map ∘ A := funext hdens
  have hint : IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun q x ↦ ε * D.hamiltonian ((c + ε • q).2, x)) w) (ball z' r ∩ upperHalf) := by
    rw [hfun, ← hS]
    exact (hmp.integrableOn_comp_preimage hme).2 hintS
  have hEeq : ∫ q in ball z' r ∩ upperHalf, ω.floerEnergyDensity (fun _ _ ↦ 0)
      (fun q x ↦ ε * D.hamiltonian ((c + ε • q).2, x)) w q =
      ∫ y in ball (c + ε • z') r ∩ Floer.closedStrip, Floer.stripDensity D u.map y := by
    rw [hfun, ← hS]
    exact hmp.setIntegral_preimage_emb hme _ _
  obtain ⟨h1, h2⟩ := hSE hr (mem_upperHalf.2 hz'0) hwin hw heq
    (fun q _ hq ↦ hL q hq) hint (by rw [hEeq]; exact hE)
  rw [hEeq] at h1 h2
  -- Back to the strip.
  have hT : {q : ℝ × ℝ | q.2 < 1} ∈ 𝓝 z' :=
    (isOpen_lt continuous_snd continuous_const).mem_nhds (show z'.2 < 1 by linarith)
  have hsets : upperHalf ∩ {q : ℝ × ℝ | q.2 < 1} = A ⁻¹' Floer.closedStrip ∩ {q | q.2 < 1} := by
    rw [hpre]
    ext q
    simp only [mem_inter_iff, mem_upperHalf, mem_ofPred_eq, Floer.closedStrip, mem_Icc]
    constructor
    · exact fun h ↦ ⟨⟨h.1, h.2.le⟩, h.2⟩
    · exact fun h ↦ ⟨h.1.1, h.2⟩
  have hz'S : z' ∈ Floer.closedStrip := by
    refine ⟨hz'0, by linarith⟩
  have huniq : UniqueDiffWithinAt ℝ (A ⁻¹' Floer.closedStrip) z' := by
    rw [hpre]; exact uniqueDiffOn_closedStrip z' hz'S
  have hzS : c + ε • z' ∈ Floer.closedStrip := hmaps ⟨mem_ball_self hr, mem_upperHalf.2 hz'0⟩
  have hdiff : DifferentiableWithinAt ℝ (ι ∘ Floer.stripMap u.map) Floer.closedStrip
      (c + ε • z') :=
    ((contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn (u.smooth.of_le (by simp)))).differentiableOn
      one_ne_zero) _ hzS
  have hmd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I (Floer.stripMap u.map) Floer.closedStrip
      (c + ε • z') :=
    (u.smooth.mdifferentiableOn (by simp)) _ hzS
  have hfd : fderivWithin ℝ (ι ∘ w) upperHalf z' =
      ε • fderivWithin ℝ (ι ∘ Floer.stripMap u.map) Floer.closedStrip (c + ε • z') := by
    rw [fderivWithin_congr_set_nhds hT hsets]
    exact fderivWithin_comp_affine (g := ι ∘ Floer.stripMap u.map) hdiff huniq
  have hfe : floerEnergyDensityWithin ω (fun _ _ ↦ 0)
      (fun q x ↦ ε * D.hamiltonian ((c + ε • q).2, x)) w upperHalf z' =
      floerEnergyDensityWithin ω (fun _ _ ↦ 0) (fun w x ↦ D.hamiltonian (w.2, x))
        (Floer.stripMap u.map) Floer.closedStrip (c + ε • z') := by
    rw [floerEnergyDensityWithin_congr_set_nhds ω _ _ _ hT hsets]
    have h := floerEnergyDensityWithin_comp_affine ω (Ks := fun _ _ ↦ 0)
      (Kt := fun w x ↦ D.hamiltonian (w.2, x)) hmd huniq
    simp only [mul_zero, hε2, one_mul] at h
    exact h
  rw [hfd, norm_smul, Real.norm_eq_abs, hε1, one_mul] at h1
  rw [hfe] at h2
  exact ⟨h1, h2⟩

/-- **Clause SE-S for a convergent family of strip data** (McDuff–Salamon Lemma 4.3.1, §8.1,
Remark 4.3.2; Frauenfelder–Zehmisch §2.2). For strip data `P p` with `J_t = J₀` at `t = 0, 1`,
converging up to the edges in the two readings, Lagrangian boundary conditions `range i₀`,
`range i₁` on compact embedded Lagrangians, there are `δ > 0`, `C ≥ 0` such that for the members
near `∞`, every native strip, every point `z` of the closed strip and every `0 < r ≤ 1/4` with
`r² + ∫_{B_r(z) ∩ S} e < δ`: `r² ‖d(ι ∘ u)(z)‖² ≤ C (r² + ∫ e)` and
`r² e_S(u)(z) ≤ C (r² + ∫ e)`. -/
theorem exists_uniform_smallEnergy_strip [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    [FiniteDimensional ℝ F₀] [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀}
    [I₀.Boundaryless] [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ (⊤ : ℕ∞) N₀]
    [CompactSpace N₀] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
    [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ (⊤ : ℕ∞) N₁] [CompactSpace N₁]
    (hω : ω.IsNondegenerate) {ι : M → Y} (hι : ContMDiff I 𝓘(ℝ, Y) 1 ι)
    (hιe : Topology.IsEmbedding ι) {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : ω.Tames J₀)
    {i₀ : N₀ → M} (hL₀ : hω.IsLagrangianEmbedding I₀ i₀)
    {i₁ : N₁ → M} (hL₁ : hω.IsLagrangianEmbedding I₁ i₁)
    {P : OnePoint ℕ → Floer.StripData ω}
    (hends : ∀ p (x : M), (P p).complexStructure.tangentEndomorphism (0, x) = J₀.toEndomorphism x ∧
      (P p).complexStructure.tangentEndomorphism (1, x) = J₀.toEndomorphism x)
    (hlow : HalfChartDataConvergeWithin ω (stripLowerJ P) stripZero (stripLowerKt P)
      (ball (0 : ℝ × ℝ) 1))
    (hupp : HalfChartDataConvergeWithin ω (stripUpperJ P) stripZero (stripUpperKt P)
      (ball (0 : ℝ × ℝ) 1)) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ᶠ p in 𝓝 (∞ : OnePoint ℕ),
      ∀ (x y : Floer.HamiltonianChord (P p) (range i₀) (range i₁)) (u : Floer.Strip (P p) x y)
        ⦃z : ℝ × ℝ⦄ ⦃r : ℝ⦄, z ∈ Floer.closedStrip → 0 < r → r ≤ 1 / 4 →
      r ^ 2 + ∫ y in ball z r ∩ Floer.closedStrip, Floer.stripDensity (P p) u.map y < δ →
      r ^ 2 * ‖fderivWithin ℝ (ι ∘ Floer.stripMap u.map) Floer.closedStrip z‖ ^ 2 ≤
          C * (r ^ 2 + ∫ y in ball z r ∩ Floer.closedStrip, Floer.stripDensity (P p) u.map y) ∧
        r ^ 2 * floerEnergyDensityWithin ω (fun _ _ ↦ 0) (fun w x ↦ (P p).hamiltonian (w.2, x))
            (Floer.stripMap u.map) Floer.closedStrip z ≤
          C * (r ^ 2 + ∫ y in ball z r ∩ Floer.closedStrip, Floer.stripDensity (P p) u.map y) := by
  set Dset : Set (ℝ × ℝ) := closedBall (0 : ℝ × ℝ) (3 / 4) ∩ upperHalf with hDset_def
  have hDc : IsCompact Dset :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_snd)
  have hDU : Dset ⊆ ball (0 : ℝ × ℝ) 1 := fun z hz ↦
    closedBall_subset_ball (by norm_num) hz.1
  have hDH : Dset ⊆ upperHalf := inter_subset_right
  have hJt₀ : ∀ p, ∀ z ∈ Dset, ∀ x : M, (hω.symplecticFormAt x).Tames (stripLowerJ P p z x) := by
    intro p z _ x v hv
    rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, stripLowerJ, domainStructure_apply]
    exact (P p).tame _ _ _ hv
  have hJt₁ : ∀ p, ∀ z ∈ Dset, ∀ x : M, (hω.symplecticFormAt x).Tames (stripUpperJ P p z x) := by
    intro p z _ x v hv
    rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, stripUpperJ, domainStructure_apply]
    exact (P p).tame _ _ _ hv
  have hJb₀ : ∀ p, ∀ z ∈ ball (0 : ℝ × ℝ) 1, z.2 = 0 → ∀ x,
      stripLowerJ P p z x = J₀.almostComplexStructureAt x := by
    intro p z _ hz x
    ext v
    rw [stripLowerJ, domainStructure_apply, hz, (hends p x).1,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
  have hJb₁ : ∀ p, ∀ z ∈ ball (0 : ℝ × ℝ) 1, z.2 = 0 → ∀ x,
      stripUpperJ P p z x = J₀.almostComplexStructureAt x := by
    intro p z _ hz x
    ext v
    have h1 : (stripTop + (-1 : ℝ) • z).2 = 1 := by simp [hz]
    rw [stripUpperJ, domainStructure_apply, h1, (hends p x).2,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
  obtain ⟨δ₀, hδ₀, C₀, hC₀, hev₀⟩ := exists_uniform_smallEnergy_boundary_oneSided hω hι hιe hJ₀
    hL₀ isOpen_ball hDc hDU hDH hlow hJt₀ hJb₀ (fun _ _ _ _ _ ↦ rfl)
  obtain ⟨δ₁, hδ₁, C₁, hC₁, hev₁⟩ := exists_uniform_smallEnergy_boundary_oneSided hω hι hιe hJ₀
    hL₁ isOpen_ball hDc hDU hDH hupp hJt₁ hJb₁ (fun _ _ _ _ _ ↦ rfl)
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, max C₀ C₁, le_max_of_le_left hC₀, ?_⟩
  filter_upwards [hev₀, hev₁] with p h0 h1
  intro x y u z r hz hr hr4 hE
  have hz0 : 0 ≤ z.2 := hz.1
  have hz1 : z.2 ≤ 1 := hz.2
  have hI : 0 ≤ r ^ 2 + ∫ y in ball z r ∩ Floer.closedStrip, Floer.stripDensity (P p) u.map y := by
    have hae := closedStrip_ae_le_openStrip (S := ball z r ∩ Floer.closedStrip)
      inter_subset_right
    have hmeas : MeasurableSet (ball z r ∩ Floer.closedStrip) :=
      measurableSet_ball.inter (isClosed_Icc.preimage continuous_snd).measurableSet
    have : 0 ≤ ∫ y in ball z r ∩ Floer.closedStrip, Floer.stripDensity (P p) u.map y := by
      refine setIntegral_nonneg_of_ae_restrict ((ae_restrict_iff' hmeas).2 ?_)
      filter_upwards [hae] with q hq hqS
      exact u.density_nonneg (hq hqS)
    positivity
  by_cases hz2 : z.2 ≤ 1 / 2
  · -- The lower edge: the translation by `(z.1, 0)`.
    set c : ℝ × ℝ := (z.1, 0) with hc_def
    have hzc : c + (1 : ℝ) • ((0 : ℝ), z.2) = z := by simp [c]
    have hcε : ((1 : ℝ) = 1 ∧ c.2 = 0) ∨ ((1 : ℝ) = -1 ∧ c.2 = 1) := Or.inl ⟨rfl, rfl⟩
    have h := strip_reading hι u hcε (J' := stripLowerJ P p) (Kt' := stripLowerKt P p)
      (fun q ↦ domainStructure_congr _ (by simp [c]))
      (by funext q x; simp [stripLowerKt, c]) (L := range i₀)
      (fun q hq ↦ stripMap_mem_lower u (by simp [c, hq])) subset_rfl h0
      (z' := ((0 : ℝ), z.2)) rfl hz0 hz2 hr hr4 (by
        rw [hzc]; exact hE.trans_le (min_le_left _ _))
    rw [hzc] at h
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hI),
      h.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hI)⟩
  · -- The upper edge: the half-turn about `(z.1 / 2, 1 / 2)`.
    push Not at hz2
    set c : ℝ × ℝ := (z.1, 1) with hc_def
    have hzc : c + (-1 : ℝ) • ((0 : ℝ), 1 - z.2) = z := by
      ext <;> simp [c]
    have hcε : ((-1 : ℝ) = 1 ∧ c.2 = 0) ∨ ((-1 : ℝ) = -1 ∧ c.2 = 1) := Or.inr ⟨rfl, rfl⟩
    have h := strip_reading hι u hcε (J' := stripUpperJ P p) (Kt' := stripUpperKt P p)
      (fun q ↦ domainStructure_congr _ (by simp [c, stripTop]))
      (by funext q x; simp [stripUpperKt, c, stripTop]) (L := range i₁)
      (fun q hq ↦ stripMap_mem_upper u (by simp [c, hq])) subset_rfl h1
      (z' := ((0 : ℝ), 1 - z.2)) rfl (by linarith) (by linarith) hr hr4 (by
        rw [hzc]; exact hE.trans_le (min_le_right _ _))
    rw [hzc] at h
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hI),
      h.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hI)⟩

/-- **Clause SE-S for one strip datum** (the constant family; no convergence hypothesis): for
strip data with `J_t = J₀` at `t = 0, 1` and Lagrangian boundary conditions `range i₀`,
`range i₁` on compact embedded Lagrangians, there are `δ > 0`, `C ≥ 0` such that every native
strip satisfies the small-energy estimate at every point of the closed strip, for `r ≤ 1/4`. -/
theorem exists_smallEnergy_strip [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
    [FiniteDimensional ℝ F₀] [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀}
    [I₀.Boundaryless] [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ (⊤ : ℕ∞) N₀]
    [CompactSpace N₀] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
    [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ (⊤ : ℕ∞) N₁] [CompactSpace N₁]
    (hω : ω.IsNondegenerate) {ι : M → Y} (hι : ContMDiff I 𝓘(ℝ, Y) 1 ι)
    (hιe : Topology.IsEmbedding ι) {J₀ : SmoothAlmostComplexStructure I M} (hJ₀ : ω.Tames J₀)
    {i₀ : N₀ → M} (hL₀ : hω.IsLagrangianEmbedding I₀ i₀)
    {i₁ : N₁ → M} (hL₁ : hω.IsLagrangianEmbedding I₁ i₁) (P₀ : Floer.StripData ω)
    (hends : ∀ x : M, P₀.complexStructure.tangentEndomorphism (0, x) = J₀.toEndomorphism x ∧
      P₀.complexStructure.tangentEndomorphism (1, x) = J₀.toEndomorphism x) :
    ∃ δ > 0, ∃ C ≥ 0,
      ∀ (x y : Floer.HamiltonianChord P₀ (range i₀) (range i₁)) (u : Floer.Strip P₀ x y)
        ⦃z : ℝ × ℝ⦄ ⦃r : ℝ⦄, z ∈ Floer.closedStrip → 0 < r → r ≤ 1 / 4 →
      r ^ 2 + ∫ y in ball z r ∩ Floer.closedStrip, Floer.stripDensity P₀ u.map y < δ →
      r ^ 2 * ‖fderivWithin ℝ (ι ∘ Floer.stripMap u.map) Floer.closedStrip z‖ ^ 2 ≤
          C * (r ^ 2 + ∫ y in ball z r ∩ Floer.closedStrip, Floer.stripDensity P₀ u.map y) ∧
        r ^ 2 * floerEnergyDensityWithin ω (fun _ _ ↦ 0) (fun w x ↦ P₀.hamiltonian (w.2, x))
            (Floer.stripMap u.map) Floer.closedStrip z ≤
          C * (r ^ 2 + ∫ y in ball z r ∩ Floer.closedStrip, Floer.stripDensity P₀ u.map y) := by
  obtain ⟨δ, hδ, C, hC, hev⟩ := exists_uniform_smallEnergy_strip hω hι hιe hJ₀ hL₀ hL₁
    (P := fun _ ↦ P₀) (fun _ x ↦ hends x)
    (stripLower_halfChartDataConvergeWithin_const hω P₀ _)
    (stripUpper_halfChartDataConvergeWithin_const hω P₀ _)
  obtain ⟨p, hp⟩ := hev.exists
  exact ⟨δ, hδ, C, hC, hp⟩

end Strip

end JainFirst.Unconditional.Extraction.SmallEnergy
