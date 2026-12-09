module

public import JainFirst.Floer.V4.Coherence
public import Mathlib.Data.Set.Defs
import all JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.Polygon
import JainFirst.StableExtraction3Automorphisms

/-!
# Regression against whole-half-strip equivariance

`ExactSeidelConsistency` freezes the inconsistent pre-repair predicate.
Its negation does not concern the repaired `SeidelConsistency`.

A two-punctured disc has a noncompact group of automorphisms fixing both
punctures. An arbitrarily translated whole half-strip cannot be recovered
inside another fixed half-strip, even at derivative order zero.
-/

open Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.Floer.V4

open Floer

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- Frozen original V4 stable-component predicate, whose quantifier also covers
two-punctured discs. -/
def ExactSeidelConsistency (D : FloerGeometry (form := form) L) : Prop :=
  ∀ (n m : ℕ) (X : Fin (n + 2) → O) (Y : Fin (m + 2) → O)
    (ds : ℕ → PolygonDomain (n + 1)) (d : PolygonDomain (m + 1))
    (φ : ℕ → DiscAutomorphism) (π : Fin (n + 2) → Fin (m + 2)),
    V4.ComponentLimit X Y ds d φ π →
    V4.InheritedEndConsistency D X Y ds d φ π ∧
    ∀ (x₀ : M) (K : Set (ℂ × E)), IsCompact K →
      K ⊆ d.surface ×ˢ (extChartAt I x₀).target → ∀ r : ℕ,
      (∀ v ∈ ({1, Complex.I} : Set ℂ),
        TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r
          (fun p : ℂ × E ↦ V4.componentHamiltonian D X (ds k) (φ k) v p.1
            ((extChartAt I x₀).symm p.2))
          (d.surface ×ˢ (extChartAt I x₀).target))
          (iteratedFDerivWithin ℝ r
            (fun p : ℂ × E ↦ V4.componentHamiltonian D Y d DiscAutomorphism.refl v p.1
              ((extChartAt I x₀).symm p.2))
            (d.surface ×ˢ (extChartAt I x₀).target)) atTop K) ∧
      TendstoUniformlyOn (fun k ↦ iteratedFDerivWithin ℝ r
        (V4.componentStructure D X (ds k) (φ k) x₀)
        (d.surface ×ˢ (extChartAt I x₀).target))
        (iteratedFDerivWithin ℝ r (V4.componentStructure D Y d DiscAutomorphism.refl x₀)
          (d.surface ×ˢ (extChartAt I x₀).target)) atTop K

private def phase (a : ℝ) : ℂ := Complex.exp ((a : ℂ) * Complex.I)

private def stripDomain : PolygonDomain 1 where
  angle := ![0, Real.pi]
  angle_nonneg := by
    intro i
    fin_cases i <;> simp [Real.pi_pos.le]
  angle_lt := by
    intro i
    fin_cases i <;> simp <;> linarith [Real.pi_pos]
  ordered := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Real.pi_pos]

private theorem strip_puncture_zero : stripDomain.puncture (0 : Fin 2) = 1 := by
  change Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = _
  simp

private theorem strip_puncture_one : stripDomain.puncture (1 : Fin 2) = -1 :=
  Complex.exp_pi_mul_I

private theorem strip_side_zero : stripDomain.side (0 : Fin 2) = phase '' Ioo (-Real.pi) 0 := by
  have h : Real.pi - 2 * Real.pi = -Real.pi := by ring
  change phase '' Ioo (Real.pi - 2 * Real.pi) 0 = _
  rw [h]

private theorem strip_side_one : stripDomain.side (1 : Fin 2) = phase '' Ioo 0 Real.pi := rfl

private theorem strip_side_boundary (i : Fin 2) {z : ℂ} (hz : z ∈ stripDomain.side i) :
    z ∈ discBoundary ∧ z.im ≠ 0 := by
  have hs : ∃ a, z = phase a ∧ Real.sin a ≠ 0 := by
    fin_cases i
    · change z ∈ stripDomain.side 0 at hz
      rw [strip_side_zero] at hz
      obtain ⟨a, ha, rfl⟩ := hz
      exact ⟨a, rfl, (Real.sin_neg_of_neg_of_neg_pi_lt ha.2 ha.1).ne⟩
    · change z ∈ stripDomain.side 1 at hz
      rw [strip_side_one] at hz
      obtain ⟨a, ha, rfl⟩ := hz
      exact ⟨a, rfl, (Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2).ne'⟩
  obtain ⟨a, rfl, hs⟩ := hs
  exact ⟨mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I a),
    by simpa only [phase, Complex.exp_ofReal_mul_I_im] using hs⟩

private theorem strip_boundary_mem_side {z : ℂ} (hz : z ∈ discBoundary)
    (h1 : z ≠ 1) (hneg : z ≠ -1) :
    ∃ i : Fin 2, z ∈ stripDomain.side i := by
  have hphase : phase z.arg = z := by
    simpa only [phase, mem_sphere_zero_iff_norm.1 hz, Complex.ofReal_one, one_mul] using
      Complex.norm_mul_exp_arg_mul_I z
  have h0 : z.arg ≠ 0 := by
    intro heq
    apply h1
    simpa [phase, heq] using hphase.symm
  have hπ : z.arg ≠ Real.pi := by
    intro heq
    exact hneg (by simpa [phase, heq, Complex.exp_pi_mul_I] using hphase.symm)
  rcases lt_or_gt_of_ne h0 with hlt | hgt
  · refine ⟨0, ?_⟩
    rw [strip_side_zero]
    exact ⟨z.arg, ⟨Complex.neg_pi_lt_arg z, hlt⟩, hphase⟩
  · refine ⟨1, ?_⟩
    rw [strip_side_one]
    exact ⟨z.arg, ⟨hgt, lt_of_le_of_ne (Complex.arg_le_pi z) hπ⟩, hphase⟩

private def scale (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

private theorem scale_pos (k : ℕ) : 0 < scale k := by
  unfold scale
  positivity

private def centre (k : ℕ) : ℝ := (1 - scale k) / (1 + scale k)

private def hyperbolic (k : ℕ) : DiscAutomorphism :=
  StableExtraction.discRescalingAutomorphism (-1) (scale k) (by simp) (scale_pos k)

private theorem hyperbolic_apply (k : ℕ) (z : ℂ) :
    (hyperbolic k).toFun z = (z - (centre k : ℂ)) / (1 - (centre k : ℂ) * z) := by
  rw [hyperbolic, StableExtraction.discRescalingAutomorphism_apply]
  simp only [centre, neg_one_mul, neg_sub]

private theorem hyperbolic_fixes_punctures (k : ℕ) (i : Fin 2) :
    (hyperbolic k).toFun (stripDomain.puncture i) = stripDomain.puncture i := by
  have hden : 0 < 1 + scale k := by linarith [scale_pos k]
  have hlt : centre k < 1 := by
    rw [centre, div_lt_iff₀ hden]
    linarith [scale_pos k]
  have hgt : -1 < centre k := by
    rw [centre, lt_div_iff₀ hden]
    linarith
  have hone : (1 : ℂ) - (centre k : ℂ) ≠ 0 := by
    exact_mod_cast (sub_ne_zero.mpr hlt.ne' : 1 - centre k ≠ 0)
  have hplus : (1 : ℂ) + (centre k : ℂ) ≠ 0 := by
    exact_mod_cast (show 1 + centre k ≠ 0 by linarith)
  fin_cases i
  · change (hyperbolic k).toFun (stripDomain.puncture 0) = stripDomain.puncture 0
    rw [strip_puncture_zero, hyperbolic_apply, mul_one, div_self hone]
  · change (hyperbolic k).toFun (stripDomain.puncture 1) = stripDomain.puncture 1
    rw [strip_puncture_one, hyperbolic_apply]
    have hd : (1 : ℂ) - (centre k : ℂ) * (-1) ≠ 0 := by
      simpa only [mul_neg, mul_one, sub_neg_eq_add] using hplus
    apply (div_eq_iff hd).2
    ring

private theorem hyperbolic_tends_to_input (z : ℂ) (hz : z ∈ openDisc) :
    Tendsto (fun k ↦ (hyperbolic k).toFun z) atTop (𝓝 (-1 : ℂ)) := by
  have hscale : Tendsto scale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hcentre : Tendsto centre atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hscale).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add hscale) (by norm_num : (1 : ℝ) + 0 ≠ 0)
    change Tendsto centre atTop (𝓝 (((1 : ℝ) - 0) / (1 + 0))) at h
    simpa only [add_zero, sub_zero, div_one] using h
  have hc : Tendsto (fun k ↦ (centre k : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    simpa only [Complex.ofReal_one, Function.comp_def] using
      (Complex.continuous_ofReal.tendsto 1).comp hcentre
  have hz1 : z ≠ (1 : ℂ) := by
    intro heq
    have h := mem_ball_zero_iff.1 hz
    rw [heq, norm_one] at h
    exact (lt_irrefl _ h)
  have hd : (1 : ℂ) - 1 * z ≠ 0 := by
    simpa only [one_mul] using sub_ne_zero.mpr hz1.symm
  have h := ((tendsto_const_nhds (x := z)).sub hc).div
    ((tendsto_const_nhds (x := (1 : ℂ))).sub (hc.mul (tendsto_const_nhds (x := z)))) hd
  have heq : (z - 1) / (1 - (1 : ℂ) * z) = -1 := by
    apply (div_eq_iff hd).2
    ring
  rw [heq] at h
  change Tendsto (fun k ↦ (z - (centre k : ℂ)) / (1 - (centre k : ℂ) * z))
    atTop (𝓝 (-1 : ℂ)) at h
  simpa only [hyperbolic_apply] using h

private theorem hyperbolic_componentLimit (o : O) (a : ℕ) :
    V4.ComponentLimit (fun _ : Fin 2 ↦ o) (fun _ : Fin 2 ↦ o)
      (fun _ : ℕ ↦ stripDomain) stripDomain (fun _ ↦ hyperbolic a) id := by
  refine ⟨Function.surjective_id, rfl, ?_, ?_⟩
  · intro i
    have hi := sphere_subset_closedBall (stripDomain.puncture_mem_discBoundary i)
    have hinv : (hyperbolic a).invFun (stripDomain.puncture i) = stripDomain.puncture i := by
      calc
        _ = (hyperbolic a).invFun ((hyperbolic a).toFun (stripDomain.puncture i)) := by
          rw [hyperbolic_fixes_punctures]
        _ = _ := (hyperbolic a).inverse.1 hi
    simpa only [id_eq, hinv] using (tendsto_const_nhds (x := stripDomain.puncture i))
  · intro i z hz
    obtain ⟨hboundary, him⟩ := strip_side_boundary i hz
    have hne (j : Fin 2) : (hyperbolic a).toFun z ≠ stripDomain.puncture j := by
      intro hj
      have hj' := (hyperbolic a).inverse.1.injOn (sphere_subset_closedBall hboundary)
        (sphere_subset_closedBall (stripDomain.puncture_mem_discBoundary j))
        (hj.trans (hyperbolic_fixes_punctures a j).symm)
      fin_cases j
      · change z = stripDomain.puncture 0 at hj'
        rw [strip_puncture_zero] at hj'
        exact him (by simp [hj'])
      · change z = stripDomain.puncture 1 at hj'
        rw [strip_puncture_one] at hj'
        exact him (by simp [hj'])
    obtain ⟨j, hj⟩ := strip_boundary_mem_side ((hyperbolic a).boundary hboundary)
      (by simpa only [strip_puncture_zero] using hne 0)
      (by simpa only [strip_puncture_one] using hne 1)
    have hlabel (k : Fin 2) : FloerGeometry.sideLabels (fun _ : Fin 2 ↦ o) k = o := by
      refine Fin.cases ?_ ?_ k
      · rfl
      · intro l
        rfl
    exact Filter.Eventually.of_forall fun _ ↦ ⟨j, hj, (hlabel j).trans (hlabel i).symm⟩

private theorem openDisc_subset_surface (d : PolygonDomain n) : openDisc ⊆ d.surface := by
  intro z hz
  refine ⟨ball_subset_closedBall hz, ?_⟩
  rintro ⟨i, hi⟩
  have hlt := mem_ball_zero_iff.1 hz
  have heq := mem_sphere_zero_iff_norm.1 (hi ▸ d.puncture_mem_discBoundary i)
  linarith

/-- A constant two-punctured component sequence violates the old inherited-end
condition. A fixed hyperbolic reparametrization can move an output half-strip point
into the disjoint input half-strip neighbourhood. -/
theorem not_exactSeidelConsistency [Nonempty O] (D : FloerGeometry (form := form) L) :
    ¬ ExactSeidelConsistency D := by
  intro h
  let o : O := Classical.choice inferInstance
  let X : Fin 2 → O := fun _ ↦ o
  let Q := D.polygonData 1 X stripDomain
  let p : ℝ × ℝ := (-1, 1 / 2)
  have hp : p ∈ interior (endHalfStrip true) := by
    change p ∈ interior (Iic (0 : ℝ) ×ˢ Icc (0 : ℝ) 1)
    rw [interior_prod_eq, interior_Iic, interior_Icc]
    change p.1 < 0 ∧ 0 < p.2 ∧ p.2 < 1
    norm_num [p]
  let z := (Q.endChart 0).toFun p
  have hz : z ∈ openDisc := (Q.endChart 0).mapsTo_interior p hp
  let inputImage := (Q.endChart 1).toFun '' endHalfStrip false
  have hnhds : inputImage ∈ 𝓝[stripDomain.surface] (-1 : ℂ) := by
    have hb : decide ((1 : Fin 2) = 0) = false := by decide
    simpa only [strip_puncture_one, hb, inputImage] using
      (Q.endChart (1 : Fin 2)).neighborhood
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
  obtain ⟨a, ha⟩ := ((hyperbolic_tends_to_input z hz).eventually
    (ball_mem_nhds (-1 : ℂ) hr)).exists
  let f := hyperbolic a
  have hfz : f.toFun z ∈ openDisc := f.interior hz
  have hnear : ball (-1 : ℂ) r ∩ openDisc ∈ 𝓝 (f.toFun z) :=
    (isOpen_ball.inter isOpen_ball).mem_nhds ⟨ha, hfz⟩
  have hI := (h 0 0 X X (fun _ ↦ stripDomain) stripDomain (fun _ ↦ f) id
    (hyperbolic_componentLimit o a)).1
  obtain ⟨σ, hσ⟩ := hI (0 : Fin 2) (fun _ hj ↦ hj) Iff.rfl
  obtain ⟨hchart, hconv⟩ := hσ {p} isCompact_singleton
    (singleton_subset_iff.mpr (interior_subset hp))
  let translated (k : ℕ) := (p.1 + σ k, p.2)
  let values (k : ℕ) := (Q.endChart 0).toFun (translated k)
  have hshift : ∀ᶠ k in atTop, translated k ∈ endHalfStrip true :=
    hchart.mono (fun _ hk ↦ hk p (mem_singleton p))
  have hclosed : ∀ᶠ k in atTop, values k ∈ closedDisc :=
    hshift.mono (fun _ hk ↦ ((Q.endChart 0).mapsTo_surface hk).1)
  have hvalues : Tendsto (fun k ↦ f.invFun (values k)) atTop (𝓝 z) := by
    have hder := (hconv 0).tendsto_at (mem_singleton p)
    have happly := (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) ℂ).isometry.continuous.tendsto
      (iteratedFDerivWithin ℝ 0 (Q.endChart (0 : Fin 2)).toFun (endHalfStrip true) p)
    simpa only [iteratedFDerivWithin_zero_eq_comp, Function.comp_def,
      LinearIsometryEquiv.apply_symm_apply, values, translated, Q, z] using happly.comp hder
  have hwithin : Tendsto (fun k ↦ f.invFun (values k)) atTop (𝓝[closedDisc] z) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hvalues
      (hclosed.mono (fun _ hk ↦ f.mapsTo_closed_inv hk))
  have hc : Tendsto f.toFun (𝓝[closedDisc] z) (𝓝 (f.toFun z)) :=
    f.continuous z (ball_subset_closedBall hz)
  have hraw : Tendsto values atTop (𝓝 (f.toFun z)) :=
    (hc.comp hwithin).congr' (hclosed.mono fun _ hk ↦ f.inverse.2 hk)
  have hinput : ∀ᶠ k in atTop, values k ∈ inputImage :=
    (hraw.eventually hnear).mono (fun _ hk ↦ hsub ⟨hk.1, openDisc_subset_surface _ hk.2⟩)
  obtain ⟨k, hout, hin⟩ := (hshift.and hinput).exists
  exact Set.disjoint_left.mp (Q.separatedEnds (by decide : (0 : Fin 2) ≠ 1))
    ⟨translated k, hout, rfl⟩ hin

end JainFirst.Floer.V4
