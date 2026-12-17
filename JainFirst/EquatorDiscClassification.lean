module

public import JainFirst.EquatorDisc
public import TauCeti.Analysis.Complex.Conformal.BlaschkeProduct
import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Analysis.Analytic.Order

/-!
# Blaschke quotients and the degree-one hemisphere discs

The zero and pole divisors supply two finite Blaschke products. Cancelling their local
orders gives a nowhere-zero scalar function, holomorphic on the disc, whose boundary
values have modulus one. The maximum principle for that function and its inverse makes
it a constant. At total degree one the resulting map is a hemisphere parametrization
by an automorphism of the disc.
-/

@[expose] public noncomputable section

open Complex Filter Metric Set TauCeti Topology
open scoped ComplexConjugate
open OnePoint (infty)

namespace JainFirst.EquatorDisc

set_option backward.isDefEq.respectTransparency false

/-- The finite Blaschke product for the indicated pole divisor, with its local
multiplicities as exponents. -/
def poleBlaschke (u : EquatorDisc) (b : Bool) (w : ℂ) : ℂ :=
  ∏ z ∈ (u.finite_polePoints b).toFinset, blaschkeFactor z w ^ u.poleMultiplicity b z

private theorem analyticOnNhd_poleBlaschke (u : EquatorDisc) (b : Bool) :
    AnalyticOnNhd ℂ (u.poleBlaschke b) (closedBall 0 1) :=
  Finset.analyticOnNhd_fun_prod _ fun z _ w hw ↦
    (analyticOnNhd_blaschkeFactor z w hw).pow _

private theorem norm_poleBlaschke (u : EquatorDisc) (b : Bool)
    {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) : ‖u.poleBlaschke b w‖ = 1 := by
  rw [poleBlaschke, norm_prod]
  refine Finset.prod_eq_one fun z hz ↦ ?_
  have hz' := (u.finite_polePoints b).mem_toFinset.1 hz
  rw [norm_pow, norm_blaschkeFactor_eq_one (mem_ball_zero_iff.1 hz'.1).le
    (mem_sphere_zero_iff_norm.1 hw), one_pow]

/-- The Blaschke product has precisely the zeros of the given pole divisor. -/
theorem poleBlaschke_eq_zero_iff (u : EquatorDisc) (b : Bool) {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) 1) : u.poleBlaschke b w = 0 ↔ w ∈ u.polePoints b := by
  classical
  rw [poleBlaschke, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨z, hz, h⟩
    have hz' := (u.finite_polePoints b).mem_toFinset.1 hz
    have hf := eq_zero_of_pow_eq_zero h
    exact (blaschkeFactor_eq_zero_iff (mem_closedBall_zero_iff.1 hw)).1 hf |>.2.symm ▸ hz'
  · intro h
    refine ⟨w, (u.finite_polePoints b).mem_toFinset.2 h, ?_⟩
    rw [(blaschkeFactor_eq_zero_iff (mem_closedBall_zero_iff.1 hw)).2
      ⟨mem_ball_zero_iff.1 h.1, rfl⟩, zero_pow (ne_of_gt (u.poleMultiplicity_pos b h))]

private theorem ne_of_notMem_polePoints (u : EquatorDisc) (b : Bool) {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) 1) (hb : w ∉ u.polePoints b) :
    u w ≠ hemispherePole b := by
  intro h
  apply hb
  refine ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw).lt_of_ne ?_), h⟩
  intro hn
  exact hemispherePole_notMem_equator b (h ▸ u.boundary w (mem_sphere_zero_iff_norm.2 hn))

private theorem chart_ne_zero (u : EquatorDisc) (b : Bool) {w : ℂ}
    (hw : w ∈ closedBall (0 : ℂ) 1) (h : ∀ c, w ∉ u.polePoints c) :
    hemisphereChart b (u w) ≠ 0 := by
  rw [← hemisphereChart_pole b]
  have hw' : u w ∈ (hemisphereChart b).source := by
    simpa using u.ne_of_notMem_polePoints (!b) hw (h (!b))
  have hp : hemispherePole b ∈ (hemisphereChart b).source := by
    rw [← chartAt_hemispherePole]
    exact mem_chart_source ℂ _
  exact fun he ↦ u.ne_of_notMem_polePoints b hw (h b) ((hemisphereChart b).injOn hw' hp he)

private theorem blaschkeFactor_order {z : ℂ} (hz : ‖z‖ < 1) :
    analyticOrderAt (blaschkeFactor z) z = 1 := by
  have hd : 1 - conj z * z ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz.le hz
  have ha := analyticOnNhd_blaschkeFactor z z (mem_closedBall_zero_iff.2 hz.le)
  apply ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
  · rw [blaschkeFactor_of_norm_lt_one hz, sub_self, zero_div]
  · rw [show blaschkeFactor z = fun w ↦ (w - z) / (1 - conj z * w) from
      funext (blaschkeFactor_of_norm_lt_one hz), (hasDerivAt_unitDiscMoebiusFormula z z hd).deriv]
    exact div_ne_zero hd (pow_ne_zero _ hd)

private theorem analyticOrderAt_poleBlaschke (u : EquatorDisc) (b : Bool) {z : ℂ}
    (hz : z ∈ u.polePoints b) :
    analyticOrderAt (u.poleBlaschke b) z = u.poleMultiplicity b z := by
  classical
  have hd := ball_subset_closedBall hz.1
  rw [show u.poleBlaschke b = ∏ w ∈ (u.finite_polePoints b).toFinset,
    (blaschkeFactor w) ^ u.poleMultiplicity b w from by ext; simp [poleBlaschke]]
  rw [analyticOrderAt_prod (fun w _ ↦ (analyticOnNhd_blaschkeFactor w z hd).pow _)]
  rw [Finset.sum_eq_single z]
  · rw [analyticOrderAt_pow (analyticOnNhd_blaschkeFactor z z hd),
      blaschkeFactor_order (mem_ball_zero_iff.1 hz.1), nsmul_eq_mul, mul_one]
  · intro w _ hne
    rw [analyticOrderAt_pow (analyticOnNhd_blaschkeFactor w z hd),
      analyticOrderAt_eq_zero.2 (Or.inr ?_), smul_zero]
    exact fun he ↦ hne ((blaschkeFactor_eq_zero_iff (mem_closedBall_zero_iff.1 hd)).1 he).2.symm
  · exact fun h ↦ (h ((u.finite_polePoints b).mem_toFinset.2 hz)).elim

private theorem exists_analytic_div (u : EquatorDisc) (b : Bool) {z : ℂ}
    (hz : z ∈ u.polePoints b) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ g z ≠ 0 ∧
      (fun w ↦ hemisphereChart b (u w) / u.poleBlaschke b w) =ᶠ[𝓝[≠] z] g := by
  let f := hemisphereChart b ∘ u
  let B := u.poleBlaschke b
  have hf : AnalyticAt ℂ f z := u.analyticAt_chart b hz.1
    (hz.2.symm ▸ (chartAt_hemispherePole b ▸ mem_chart_source ℂ (hemispherePole b)))
  have hB := u.analyticOnNhd_poleBlaschke b z (ball_subset_closedBall hz.1)
  obtain ⟨a, ha, haz, hea⟩ :=
    (hf.analyticOrderNatAt_eq_iff (u.poleOrder_ne_top b hz)).1
      (show analyticOrderNatAt f z = u.poleMultiplicity b z from rfl)
  obtain ⟨d, hd, hdz, hed⟩ :=
    (hB.analyticOrderAt_eq_natCast).1 (u.analyticOrderAt_poleBlaschke b hz)
  refine ⟨fun w ↦ a w / d w, ha.div hd hdz, div_ne_zero haz hdz, ?_⟩
  filter_upwards [hea.filter_mono nhdsWithin_le_nhds, hed.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with w hw hwd hwz
  change f w / u.poleBlaschke b w = a w / d w
  rw [hw, hwd, smul_eq_mul, smul_eq_mul,
    mul_div_mul_left _ _ (pow_ne_zero _ (sub_ne_zero.mpr hwz))]

private theorem exists_constant_of_boundary_norm_eq_one {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (ball 0 1)) (hc : ContinuousOn f (closedBall 0 1))
    (hn : ∀ z ∈ closedBall (0 : ℂ) 1, f z ≠ 0)
    (hb : ∀ z ∈ sphere (0 : ℂ) 1, ‖f z‖ = 1) :
    ∃ c : Circle, EqOn f (fun _ ↦ (c : ℂ)) (closedBall 0 1) := by
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have hfr : frontier (ball (0 : ℂ) 1) = sphere 0 1 := frontier_ball _ one_ne_zero
  have h₁ : DiffContOnCl ℂ f (ball 0 1) := ⟨hd, hcl.symm ▸ hc⟩
  have h₂ : DiffContOnCl ℂ (fun w ↦ (f w)⁻¹) (ball 0 1) :=
    ⟨hd.inv (fun w hw ↦ hn w (ball_subset_closedBall hw)),
      hcl.symm ▸ hc.inv₀ hn⟩
  have hnorm (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) 1) : ‖f w‖ = 1 := by
    apply le_antisymm
    · exact norm_le_of_forall_mem_frontier_norm_le isBounded_ball h₁
        (fun z hz ↦ (hb z (hfr ▸ hz)).le) (hcl.symm ▸ hw)
    · have hi := norm_le_of_forall_mem_frontier_norm_le isBounded_ball h₂
        (fun z hz ↦ by rw [norm_inv, hb z (hfr ▸ hz), inv_one]) (hcl.symm ▸ hw)
      rw [norm_inv, inv_le_one₀ (norm_pos_iff.2 (hn w hw))] at hi
      exact hi
  have hmax : IsMaxOn (norm ∘ f) (ball 0 1) 0 := by
    intro w hw
    change ‖f w‖ ≤ ‖f 0‖
    rw [hnorm w (ball_subset_closedBall hw), hnorm 0 (by simp)]
  have he := eqOn_closure_of_isPreconnected_of_isMaxOn_norm (convex_ball 0 1).isPreconnected
    isOpen_ball h₁ (mem_ball_self zero_lt_one) hmax
  exact ⟨⟨f 0, mem_sphere_zero_iff_norm.2 (hnorm 0 (by simp))⟩, hcl ▸ he⟩

private theorem exists_normalized (u : EquatorDisc) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ ContinuousOn g (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, g z ≠ 0) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, (∀ b, z ∉ u.polePoints b) →
        g z = u.poleBlaschke true z * OnePoint.affineChart (u z) / u.poleBlaschke false z := by
  classical
  let S := u.polePoints false ∪ u.polePoints true
  have hs : S.Finite := (u.finite_polePoints false).union (u.finite_polePoints true)
  let A := u.poleBlaschke false
  let B := u.poleBlaschke true
  let F (w : ℂ) := B w * OnePoint.affineChart (u w) / A w
  have hloc (z : ℂ) (hz : z ∈ S) :
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ g z ≠ 0 ∧ F =ᶠ[𝓝[≠] z] g := by
    rcases hz with hz | hz
    · obtain ⟨g, hg, hn, he⟩ := u.exists_analytic_div false hz
      have hB := u.analyticOnNhd_poleBlaschke true z (ball_subset_closedBall hz.1)
      have hb : B z ≠ 0 := fun e ↦ (OnePoint.coe_ne_infty (0 : ℂ)) (hz.2.symm.trans
        ((u.poleBlaschke_eq_zero_iff true (ball_subset_closedBall hz.1)).1 e).2)
      refine ⟨fun w ↦ B w * g w, hB.mul hg, mul_ne_zero hb hn, ?_⟩
      filter_upwards [he] with w hw
      change B w * OnePoint.affineChart (u w) / A w = B w * g w
      rw [mul_div_assoc, ← hw]
      rfl
    · obtain ⟨g, hg, hn, he⟩ := u.exists_analytic_div true hz
      have hA := u.analyticOnNhd_poleBlaschke false z (ball_subset_closedBall hz.1)
      have ha : A z ≠ 0 := fun e ↦ (OnePoint.coe_ne_infty (0 : ℂ))
        (((u.poleBlaschke_eq_zero_iff false (ball_subset_closedBall hz.1)).1 e).2.symm.trans hz.2)
      refine ⟨fun w ↦ (g w)⁻¹ / A w, (hg.inv hn).div hA ha, div_ne_zero (inv_ne_zero hn) ha, ?_⟩
      filter_upwards [he] with w hw
      rw [← hw]
      change F w = (OnePoint.invChart (u w) / B w)⁻¹ / A w
      rw [inv_div, div_eq_mul_inv (B w), OnePoint.inv_invChart]
  choose G hG hGn hGe using hloc
  let g (z : ℂ) := if hz : z ∈ S then G z hz z else F z
  have hnot {z : ℂ} (hz : z ∉ S) : ∀ b, z ∉ u.polePoints b := by
    intro b
    cases b
    · exact fun h ↦ hz (Or.inl h)
    · exact fun h ↦ hz (Or.inr h)
  have hF_ne (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) (h : z ∉ S) : F z ≠ 0 :=
    div_ne_zero (mul_ne_zero (fun e ↦ h (Or.inr ((u.poleBlaschke_eq_zero_iff true hz).1 e)))
      (u.chart_ne_zero false hz (hnot h)))
      (fun e ↦ h (Or.inl ((u.poleBlaschke_eq_zero_iff false hz).1 e)))
  have hgA (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : AnalyticAt ℂ g z := by
    have hcl := ball_subset_closedBall hz
    by_cases h : z ∈ S
    · apply (hG z h).congr
      have hs' : ∀ᶠ w in 𝓝 z, w ∉ S \ {z} :=
        (hs.sdiff.isClosed.isOpen_compl.mem_nhds (fun e ↦ e.2 rfl))
      have he := hGe z h
      change ∀ᶠ w in 𝓝[≠] z, F w = G z h w at he
      rw [eventually_nhdsWithin_iff] at he
      filter_upwards [hs', he] with w hw he
      rcases eq_or_ne w z with rfl | hn
      · simp [g, h]
      · change G z h w = if hw' : w ∈ S then G w hw' w else F w
        rw [dite_eq_right (fun hw' ↦ hw ⟨hw', hn⟩)]
        exact (he hn).symm
    · have ha := u.analyticAt_chart false hz (by
        simpa using u.ne_of_notMem_polePoints true hcl (hnot h true))
      have hgF : AnalyticAt ℂ F z :=
        ((u.analyticOnNhd_poleBlaschke true z hcl).mul ha).div
          (u.analyticOnNhd_poleBlaschke false z hcl)
          (fun e ↦ h (Or.inl ((u.poleBlaschke_eq_zero_iff false hcl).1 e)))
      apply hgF.congr
      filter_upwards [hs.isClosed.isOpen_compl.mem_nhds h] with w hw
      simp [g, show w ∉ S from hw]
  refine ⟨g, fun z hz ↦ (hgA z hz).differentiableAt.differentiableWithinAt, ?_, ?_, ?_⟩
  · intro z hz
    by_cases h : z ∈ S
    · have hz' : z ∈ ball (0 : ℂ) 1 := h.elim And.left And.left
      exact (hgA z hz').continuousAt.continuousWithinAt
    · have hsource : u z ∈ (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source :=
        by simpa [hemispherePole] using u.ne_of_notMem_polePoints true hz (hnot h true)
      have ha' := (OnePoint.affineChart.continuousAt hsource).comp_continuousWithinAt
        (u.continuousOn z hz)
      have hFc : ContinuousWithinAt F (closedBall 0 1) z :=
        (((u.analyticOnNhd_poleBlaschke true z hz).continuousAt.continuousWithinAt).mul ha').div
          ((u.analyticOnNhd_poleBlaschke false z hz).continuousAt.continuousWithinAt)
          (fun e ↦ h (Or.inl ((u.poleBlaschke_eq_zero_iff false hz).1 e)))
      apply hFc.congr_of_eventuallyEq _ (by simp [g, h])
      have he : ∀ᶠ w in 𝓝 z, w ∉ S := hs.isClosed.isOpen_compl.mem_nhds h
      filter_upwards [he.filter_mono nhdsWithin_le_nhds] with w hw
      simp [g, hw]
  · intro z hz
    by_cases h : z ∈ S
    · simpa [g, h] using hGn z h
    · simpa [g, h] using hF_ne z hz h
  · intro z _ h
    have hz : z ∉ S := fun h' ↦ h'.elim (h false) (h true)
    simp [g, hz, F, A, B]

/-- Classification of sphere-valued equator discs on the whole closed disc. The numerator
and denominator are the Blaschke products for zero and infinity, respectively. At a
zero of the denominator the map takes the value infinity. -/
theorem exists_blaschkeQuotient (u : EquatorDisc) :
    ∃ c : Circle, EqOn u
      (fun z ↦ if u.poleBlaschke true z = 0 then infty
        else (((c : ℂ) * u.poleBlaschke false z / u.poleBlaschke true z : ℂ) : OnePoint ℂ))
      (closedBall 0 1) := by
  obtain ⟨g, hgd, hgc, hgn, hg⟩ := u.exists_normalized
  have hb (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) (b : Bool) : z ∉ u.polePoints b :=
    fun h ↦ hemispherePole_notMem_equator b (h.2 ▸ u.boundary z hz)
  obtain ⟨c, hc⟩ := exists_constant_of_boundary_norm_eq_one hgd hgc hgn (fun z hz ↦ by
    rw [hg z (sphere_subset_closedBall hz) (hb z hz), norm_div, norm_mul,
      u.norm_poleBlaschke true hz, u.norm_poleBlaschke false hz]
    simpa [hemisphereChart] using norm_hemisphereChart_eq_one false (u.boundary z hz))
  refine ⟨c, fun z hz ↦ ?_⟩
  change u z = if u.poleBlaschke true z = 0 then infty
    else (((c : ℂ) * u.poleBlaschke false z / u.poleBlaschke true z : ℂ) : OnePoint ℂ)
  by_cases hp : z ∈ u.polePoints true
  · rw [ite_eq_left ((u.poleBlaschke_eq_zero_iff true hz).2 hp)]
    exact hp.2
  · have hB : u.poleBlaschke true z ≠ 0 := fun he ↦ hp ((u.poleBlaschke_eq_zero_iff true hz).1 he)
    rw [ite_eq_right hB]
    have hs : u z ∈ (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).source :=
      by simpa [hemispherePole] using u.ne_of_notMem_polePoints true hz hp
    apply OnePoint.affineChart.injOn hs (by simp [OnePoint.affineChart_source])
    rw [OnePoint.affineChart_coe]
    by_cases ha : z ∈ u.polePoints false
    · rw [(u.poleBlaschke_eq_zero_iff false hz).2 ha, ha.2]
      simp [hemispherePole]
    · have hall (b : Bool) : z ∉ u.polePoints b := by cases b <;> assumption
      have hA : u.poleBlaschke false z ≠ 0 :=
        fun he ↦ ha ((u.poleBlaschke_eq_zero_iff false hz).1 he)
      have he := (hg z hz hall).symm.trans (hc hz)
      field_simp [hA, hB] at he ⊢
      simpa [mul_comm] using he

private theorem poleBlaschke_eq_one (u : EquatorDisc) (b : Bool)
    (h : hemisphereDegree b u.relClass = 0) (z : ℂ) : u.poleBlaschke b z = 1 := by
  have he : (u.finite_polePoints b).toFinset = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.2
    intro w hw
    have hm := (u.finite_polePoints b).mem_toFinset.1 hw
    exact (u.hemisphereDegree_eq_zero_iff b).1 h w (ball_subset_closedBall hm.1) hm.2
  simp [poleBlaschke, he]

private theorem poleBlaschke_eq_factor (u : EquatorDisc) (b : Bool)
    (h : hemisphereDegree b u.relClass = 1) :
    ∃ a : Complex.UnitDisc, u.poleBlaschke b = blaschkeFactor (a : ℂ) := by
  classical
  let s := (u.finite_polePoints b).toFinset
  have hp (z : ℂ) (hz : z ∈ s) : 0 < u.poleMultiplicity b z :=
    u.poleMultiplicity_pos b ((u.finite_polePoints b).mem_toFinset.1 hz)
  have hsum : ∑ z ∈ s, (u.poleMultiplicity b z : ℤ) = 1 :=
    (u.hemisphereDegree_relClass b).symm.trans h
  have hs : s.Nonempty := Finset.nonempty_iff_ne_empty.2 fun he ↦ by simp [he] at hsum
  obtain ⟨a, ha⟩ := hs
  have hd : ∀ z ∈ s, z = a := by
    intro z hz
    by_contra hne
    have hsub : {a, z} ⊆ s := by
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact ha
      · simpa only [Finset.mem_singleton.1 hi] using hz
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun w _ _ ↦ Int.natCast_nonneg (u.poleMultiplicity b w))
    rw [hsum, Finset.sum_insert (by simpa using Ne.symm hne), Finset.sum_singleton] at hle
    have hpa := hp a ha
    have hpz := hp z hz
    omega
  have he : s = {a} := Finset.Subset.antisymm
    (fun z hz ↦ Finset.mem_singleton.2 (hd z hz)) (Finset.singleton_subset_iff.2 ha)
  rw [he, Finset.sum_singleton] at hsum
  have hn : u.poleMultiplicity b a = 1 := by omega
  have ha' := (u.finite_polePoints b).mem_toFinset.1 ha
  exact ⟨Complex.UnitDisc.mk a (mem_ball_zero_iff.1 ha'.1), funext fun z ↦ by
    change (∏ w ∈ s, blaschkeFactor w z ^ u.poleMultiplicity b w) = blaschkeFactor a z
    rw [he, Finset.prod_singleton, hn, pow_one]⟩

/-- A disc with both hemisphere degrees zero is constant on the closed disc. -/
theorem exists_eqOn_const (u : EquatorDisc) (h₀ : hemisphereDegree false u.relClass = 0)
    (h₁ : hemisphereDegree true u.relClass = 0) :
    ∃ c : Circle, EqOn u (EquatorDisc.const c) (closedBall 0 1) := by
  obtain ⟨c, hc⟩ := u.exists_blaschkeQuotient
  refine ⟨c, fun z hz ↦ ?_⟩
  simpa [u.poleBlaschke_eq_one false h₀, u.poleBlaschke_eq_one true h₁, EquatorDisc.const] using
    hc hz

/-- If one hemisphere degree is one and the other is zero, the disc is the standard
hemisphere composed with a Blaschke automorphism of the unit disc. -/
theorem exists_eqOn_standard_comp_blaschke (u : EquatorDisc) (b : Bool)
    (h : hemisphereDegree b u.relClass = 1) (h' : hemisphereDegree (!b) u.relClass = 0) :
    ∃ (c : Circle) (a : Complex.UnitDisc),
      EqOn u (EquatorDisc.standard b c ∘ blaschkeFactor (a : ℂ)) (closedBall 0 1) := by
  obtain ⟨c, hc⟩ := u.exists_blaschkeQuotient
  obtain ⟨a, ha⟩ := u.poleBlaschke_eq_factor b h
  cases b
  · refine ⟨c, a, fun z hz ↦ ?_⟩
    simpa [ha, u.poleBlaschke_eq_one true h', hemisphereChart] using hc hz
  · refine ⟨c⁻¹, a, fun z hz ↦ ?_⟩
    have he := hc hz
    dsimp only at he
    rw [ha, u.poleBlaschke_eq_one false h'] at he
    rw [he, Function.comp_apply, EquatorDisc.standard_apply]
    change (if blaschkeFactor (a : ℂ) z = 0 then infty else
      (((c : ℂ) * 1 / blaschkeFactor (a : ℂ) z : ℂ) : OnePoint ℂ)) =
      OnePoint.invChart.symm (((c⁻¹ : Circle) : ℂ) * blaschkeFactor (a : ℂ) z)
    split_ifs with hz'
    · simp [hz']
    · rw [OnePoint.invChart_symm_of_ne_zero (mul_ne_zero (Circle.coe_ne_zero c⁻¹) hz')]
      simp [div_eq_mul_inv, mul_comm]

end JainFirst.EquatorDisc

namespace JainFirst

/-- A self-map of the closed disk that is holomorphic on the interior and preserves the
interior and boundary. -/
structure IsEquatorDiskSelfMap (f : ℂ → ℂ) : Prop where
  /-- Continuity on the closed unit disc. -/
  continuousOn : ContinuousOn f (closedBall 0 1)
  /-- Complex differentiability on the interior. -/
  differentiableOn : DifferentiableOn ℂ f (ball 0 1)
  /-- The open disc maps into itself. -/
  mapsTo_ball : MapsTo f (ball 0 1) (ball 0 1)
  /-- The unit circle maps into itself. -/
  mapsTo_sphere : MapsTo f (sphere 0 1) (sphere 0 1)

private theorem IsEquatorDiskSelfMap.mapsTo_closedBall {f : ℂ → ℂ}
    (hf : IsEquatorDiskSelfMap f) : MapsTo f (closedBall 0 1) (closedBall 0 1) := by
  intro z hz
  rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
  · exact ball_subset_closedBall (hf.mapsTo_ball (mem_ball_zero_iff.2 h))
  · exact sphere_subset_closedBall (hf.mapsTo_sphere (mem_sphere_zero_iff_norm.2 h))

private theorem IsEquatorDiskSelfMap.comp {f g : ℂ → ℂ}
    (hf : IsEquatorDiskSelfMap f) (hg : IsEquatorDiskSelfMap g) :
    IsEquatorDiskSelfMap (f ∘ g) :=
  ⟨hf.continuousOn.comp hg.continuousOn hg.mapsTo_closedBall,
    hf.differentiableOn.comp hg.differentiableOn hg.mapsTo_ball,
    hf.mapsTo_ball.comp hg.mapsTo_ball, hf.mapsTo_sphere.comp hg.mapsTo_sphere⟩

/-- A biholomorphism of the open disc with a boundary-preserving homeomorphic extension. -/
def IsEquatorDiskAutomorphism (f : ℂ → ℂ) : Prop :=
  ∃ g, IsEquatorDiskSelfMap f ∧ IsEquatorDiskSelfMap g ∧
    LeftInvOn g f (closedBall 0 1) ∧ LeftInvOn f g (closedBall 0 1)

/-- A disc automorphism preserves the closed disc. -/
theorem IsEquatorDiskAutomorphism.mapsTo_closedBall {f : ℂ → ℂ}
    (hf : IsEquatorDiskAutomorphism f) : MapsTo f (closedBall 0 1) (closedBall 0 1) :=
  hf.choose_spec.1.mapsTo_closedBall

/-- A disc automorphism preserves its boundary. -/
theorem IsEquatorDiskAutomorphism.mapsTo_sphere {f : ℂ → ℂ}
    (hf : IsEquatorDiskAutomorphism f) : MapsTo f (sphere 0 1) (sphere 0 1) :=
  hf.choose_spec.1.mapsTo_sphere

/-- The composition of two disc automorphisms is a disc automorphism. -/
theorem IsEquatorDiskAutomorphism.comp {f g : ℂ → ℂ}
    (hf : IsEquatorDiskAutomorphism f) (hg : IsEquatorDiskAutomorphism g) :
    IsEquatorDiskAutomorphism (f ∘ g) := by
  obtain ⟨f', hf, hf', hff', hf'f⟩ := hf
  obtain ⟨g', hg, hg', hgg', hg'g⟩ := hg
  refine ⟨g' ∘ f', hf.comp hg, hg'.comp hf', fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · change g' (f' (f (g z))) = z
    rw [hff' (hg.mapsTo_closedBall hz), hgg' hz]
  · change f (g (g' (f' z))) = z
    rw [hg'g (hf'.mapsTo_closedBall hz), hf'f hz]

private theorem diskSelfMap_blaschkeFactor {a : ℂ} (ha : ‖a‖ < 1) :
    IsEquatorDiskSelfMap (blaschkeFactor a) := by
  have h := analyticOnNhd_blaschkeFactor a
  exact ⟨h.continuousOn, h.differentiableOn.mono ball_subset_closedBall,
    fun _ hz ↦ mem_ball_zero_iff.2 (norm_blaschkeFactor_lt_one ha (mem_ball_zero_iff.1 hz)),
    fun _ hz ↦ mem_sphere_zero_iff_norm.2
      (norm_blaschkeFactor_eq_one ha.le (mem_sphere_zero_iff_norm.1 hz))⟩

private theorem leftInvOn_blaschkeFactor {a : ℂ} (ha : ‖a‖ < 1) :
    LeftInvOn (blaschkeFactor (-a)) (blaschkeFactor a) (closedBall 0 1) := by
  have hn : ‖-a‖ < 1 := by simpa using ha
  have h : EqOn (blaschkeFactor (-a) ∘ blaschkeFactor a) id (ball 0 1) := by
    intro z hz
    simpa only [Function.comp_apply, id_eq, blaschkeFactor_of_norm_lt_one ha,
      blaschkeFactor_of_norm_lt_one hn] using leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha hz
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  rw [← hcl]
  exact h.of_subset_closure (hcl.symm ▸ ((diskSelfMap_blaschkeFactor hn).comp
    (diskSelfMap_blaschkeFactor ha)).continuousOn) continuousOn_id subset_closure Subset.rfl

/-- A Blaschke factor centered in the open disc is an automorphism of the closed disc. -/
theorem isEquatorDiskAutomorphism_blaschkeFactor (a : Complex.UnitDisc) :
    IsEquatorDiskAutomorphism (blaschkeFactor (a : ℂ)) :=
  ⟨blaschkeFactor (-(a : ℂ)), diskSelfMap_blaschkeFactor a.norm_lt_one,
    diskSelfMap_blaschkeFactor (by simpa using a.norm_lt_one),
    leftInvOn_blaschkeFactor a.norm_lt_one,
    by simpa using leftInvOn_blaschkeFactor (a := -(a : ℂ)) (by simpa using a.norm_lt_one)⟩

private theorem diskSelfMap_mul (c : Circle) : IsEquatorDiskSelfMap (fun w : ℂ ↦ (c : ℂ) * w) := by
  refine ⟨(continuous_const.mul continuous_id).continuousOn, by fun_prop, ?_, ?_⟩
  · intro z hz
    simpa only [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul] using hz
  · intro z hz
    simpa only [mem_sphere_zero_iff_norm, norm_mul, Circle.norm_coe, one_mul] using hz

/-- Multiplication by a unit complex number is a disc automorphism. -/
theorem isEquatorDiskAutomorphism_mul (c : Circle) :
    IsEquatorDiskAutomorphism (fun w : ℂ ↦ (c : ℂ) * w) :=
  ⟨fun w ↦ ((c⁻¹ : Circle) : ℂ) * w, diskSelfMap_mul c, diskSelfMap_mul c⁻¹,
    fun z _ ↦ by simp [Circle.coe_ne_zero c],
    fun z _ ↦ by simp [Circle.coe_ne_zero c]⟩

end JainFirst
