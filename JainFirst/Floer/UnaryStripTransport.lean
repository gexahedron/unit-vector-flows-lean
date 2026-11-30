module

public import JainFirst.Floer.UnaryStripCharts
public import JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.UnaryStripCharts
import all JainFirst.Floer.Cards.ClassInvariantEnds
import all JainFirst.Floer.Cards.ClassInvariantExtension
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass
import all JainFirst.Floer.V4.Coherence
import all JainFirst.StableExtraction3Automorphisms
import all TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-!
# Strip-like ends on any twice-marked disc

The normalization is a Cayley conjugate of a real translation, followed by a
rotation. It carries the canonical two marks to the prescribed two marks.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.UnaryStrip

private def translationCenter (r : ℝ) : ℂ := (r : ℂ) / ((r : ℂ) - 2 * I)

private def translationPhase (r : ℝ) : ℂ := (2 * I - (r : ℂ)) / (2 * I + (r : ℂ))

private theorem sub_twoI_ne_zero (r : ℝ) : (r : ℂ) - 2 * I ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  norm_num [Complex.sub_im, Complex.mul_im] at hi

private theorem add_twoI_ne_zero (r : ℝ) : (r : ℂ) + 2 * I ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  norm_num [Complex.add_im, Complex.mul_im] at hi

private theorem translationCenter_norm_lt_one (r : ℝ) : ‖translationCenter r‖ < 1 := by
  have hnorm : ‖(r : ℂ) - 2 * I‖ ^ 2 = r ^ 2 + 4 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, pow_two]
    norm_num
  rw [translationCenter, norm_div, Complex.norm_real, Real.norm_eq_abs,
    div_lt_one (norm_pos_iff.mpr (sub_twoI_ne_zero r))]
  apply (sq_lt_sq₀ (abs_nonneg r) (norm_nonneg _)).mp
  rw [sq_abs, hnorm]
  linarith

private theorem conj_two : (starRingEnd ℂ) (2 : ℂ) = 2 := by
  rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]

private theorem translationPhase_norm (r : ℝ) : ‖translationPhase r‖ = 1 := by
  have h₁ : 2 * I - (r : ℂ) = -((r : ℂ) - 2 * I) := by ring
  have h₂ : 2 * I + (r : ℂ) = (starRingEnd ℂ) ((r : ℂ) - 2 * I) := by
    simp [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I, conj_two]
    ring
  rw [translationPhase, h₁, h₂, norm_div, norm_neg, norm_conj,
    div_self (norm_ne_zero_iff.mpr (sub_twoI_ne_zero r))]

/-- The real translation in Cayley coordinates, extended over the closed disc. -/
def translateDisc (r : ℝ) : DiscAutomorphism :=
  (StableExtraction.moebiusDisc (translationCenter r) (translationCenter_norm_lt_one r)).trans
    (StableExtraction.rotationDisc (translationPhase r) (translationPhase_norm r))

/-- The fractional-linear formula for the transported real translation. -/
theorem translateDisc_apply (r : ℝ) {z : ℂ} (hz : z ∈ closedDisc) :
    (translateDisc r).toFun z =
      ((r : ℂ) * (1 - z) + 2 * I * z) / ((r : ℂ) * (1 - z) + 2 * I) := by
  have hc : (starRingEnd ℂ) (translationCenter r) = (r : ℂ) / ((r : ℂ) + 2 * I) := by
    rw [translationCenter, map_div₀, map_sub, map_mul]
    simp [Complex.conj_ofReal, Complex.conj_I, conj_two]
  have hden :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_closedBall_zero_iff.mp hz) (translationCenter_norm_lt_one r)
  have hsum : (1 - (starRingEnd ℂ) (translationCenter r) * z) * ((r : ℂ) + 2 * I) =
      (r : ℂ) * (1 - z) + 2 * I := by
    rw [hc]
    field_simp [add_twoI_ne_zero r]
    ring
  have hnum : translationPhase r * (z - translationCenter r) * ((r : ℂ) + 2 * I) =
      (r : ℂ) * (1 - z) + 2 * I * z := by
    rw [translationPhase, translationCenter, add_comm (2 * I) (r : ℂ)]
    field_simp [add_twoI_ne_zero r, sub_twoI_ne_zero r]
    ring
  simp only [translateDisc, DiscAutomorphism.trans, StableExtraction.moebiusDisc,
    StableExtraction.rotationDisc, Function.comp_apply,
    blaschkeFactor_of_norm_lt_one (translationCenter_norm_lt_one r)]
  rw [← mul_div_assoc, ← hnum, ← hsum, mul_div_mul_right _ _ (add_twoI_ne_zero r)]

/-- Real translations fix the point at infinity of the Cayley chart. -/
theorem translateDisc_one (r : ℝ) : (translateDisc r).toFun 1 = 1 := by
  rw [translateDisc_apply r (by simp)]
  simp [I_ne_zero]

private theorem translateDisc_neg_one (r : ℝ) :
    (translateDisc r).toFun (-1) = toDisc (r : ℂ) := by
  rw [translateDisc_apply r (by simp), toDisc]
  have hnum : (r : ℂ) * (1 - -1) + 2 * I * -1 = 2 * ((r : ℂ) - I) := by ring
  have hden : (r : ℂ) * (1 - -1) + 2 * I = 2 * ((r : ℂ) + I) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ two_ne_zero]

/-- The translated disc map agrees with real translation on the closed upper half-plane. -/
theorem translateDisc_cayley (r : ℝ) {w : ℂ} (hw : 0 ≤ w.im) :
    (translateDisc r).toFun ((w - I) / (w + I)) =
      (w + (r : ℂ) - I) / (w + (r : ℂ) + I) := by
  change (translateDisc r).toFun (toDisc w) = toDisc (w + (r : ℂ))
  have hz : toDisc w ∈ closedDisc := (bijOn_sub_I_div_add_I_im_nonneg.mapsTo hw).1
  have hne := add_I_ne_zero_of_im_nonneg hw
  have hC : toDisc w * (w + I) = w - I := div_mul_cancel₀ _ hne
  have hsub : (1 - toDisc w) * (w + I) = 2 * I := by linear_combination -hC
  have hnum : ((r : ℂ) * (1 - toDisc w) + 2 * I * toDisc w) * (w + I) =
      2 * I * (w + (r : ℂ) - I) := by
    linear_combination (r : ℂ) * hsub + (2 * I) * hC
  have hden : ((r : ℂ) * (1 - toDisc w) + 2 * I) * (w + I) =
      2 * I * (w + (r : ℂ) + I) := by
    linear_combination (r : ℂ) * hsub
  rw [translateDisc_apply r hz]
  calc
    _ = (((r : ℂ) * (1 - toDisc w) + 2 * I * toDisc w) * (w + I)) /
        (((r : ℂ) * (1 - toDisc w) + 2 * I) * (w + I)) :=
      (mul_div_mul_right _ _ hne).symm
    _ = _ := by
      rw [hnum, hden, mul_div_mul_left _ _ (mul_ne_zero two_ne_zero I_ne_zero)]
      rfl

private theorem punctures_distinct (d : PolygonDomain 1) : d.puncture 1 ≠ d.puncture 0 := by
  intro h
  have hc : Circle.exp (d.angle 1) = Circle.exp (d.angle 0) := Subtype.ext h
  have he : d.angle 1 = d.angle 0 :=
    Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp)
      ⟨d.angle_nonneg 1, d.angle_lt 1⟩ ⟨d.angle_nonneg 0, d.angle_lt 0⟩ hc
  exact (by decide : (1 : Fin 2) ≠ 0) (d.ordered.injective he)

private theorem norm_puncture (d : PolygonDomain 1) (i : Fin 2) : ‖d.puncture i‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (d.puncture_mem_discBoundary i)

private def normalizedInput (d : PolygonDomain 1) : ℂ := d.puncture 1 / d.puncture 0

private theorem normalizedInput_norm (d : PolygonDomain 1) : ‖normalizedInput d‖ = 1 := by
  simp [normalizedInput, norm_puncture]

private theorem normalizedInput_ne_one (d : PolygonDomain 1) : normalizedInput d ≠ 1 := by
  intro h
  exact punctures_distinct d
    ((div_eq_one_iff_eq (norm_ne_zero_iff.mp (by simp [norm_puncture]))).mp h)

private theorem fromDisc_normalizedInput_im (d : PolygonDomain 1) :
    (fromDisc (normalizedInput d)).im = 0 := by
  simpa [fromDisc, normSq_eq_norm_sq, normalizedInput_norm, sub_eq_add_neg] using
    im_I_mul_sub_div_add (1 : ℂ) (-normalizedInput d)

private theorem fromDisc_normalizedInput_as_real (d : PolygonDomain 1) :
    ((fromDisc (normalizedInput d)).re : ℂ) = fromDisc (normalizedInput d) := by
  apply Complex.ext
  · simp
  · exact (fromDisc_normalizedInput_im d).symm

/-- Send the canonical output and input to the two marked points of the given domain. -/
def normalizeUnaryDomain (d : PolygonDomain 1) : DiscAutomorphism :=
  (translateDisc (fromDisc (normalizedInput d)).re).trans
    (StableExtraction.rotationDisc (d.puncture 0) (norm_puncture d 0))

theorem normalizeUnaryDomain_puncture (d : PolygonDomain 1) (i : Fin 2) :
    (normalizeUnaryDomain d).toFun (canonicalDomain.puncture i) = d.puncture i := by
  fin_cases i
  · change d.puncture 0 * (translateDisc (fromDisc (normalizedInput d)).re).toFun
      (canonicalDomain.puncture (0 : Fin 2)) = d.puncture 0
    rw [puncture_zero, translateDisc_one, mul_one]
  · change d.puncture 0 * (translateDisc (fromDisc (normalizedInput d)).re).toFun
      (canonicalDomain.puncture (1 : Fin 2)) = d.puncture 1
    rw [puncture_one, translateDisc_neg_one]
    rw [fromDisc_normalizedInput_as_real]
    have hC : toDisc (fromDisc (normalizedInput d)) = normalizedInput d :=
      (sub_I_div_add_I_inverse (normalizedInput_ne_one d)).2
    rw [hC, normalizedInput, mul_comm, div_mul_cancel₀ _
      (norm_ne_zero_iff.mp (by simp [norm_puncture]))]

/-- The full strip chart after transport to the prescribed marked domain. -/
def unaryFullStripChart (d : PolygonDomain 1) (p : ℝ × ℝ) : ℂ :=
  (normalizeUnaryDomain d).toFun (fullStripChart p)

theorem unaryFullStripChart_bijOn (d : PolygonDomain 1) :
    BijOn (unaryFullStripChart d) closedStrip d.surface := by
  let f := normalizeUnaryDomain d
  have h : BijOn f.toFun canonicalDomain.surface d.surface :=
    ⟨canonicalDomain.mapsTo_surface_of_punctures f (normalizeUnaryDomain_puncture d),
      f.inverse.1.injOn.mono (fun _ hz ↦ hz.1),
      fun z hz ↦ ⟨f.invFun z,
        d.mapsTo_surface_of_punctures f.symm (f.inv_puncture (normalizeUnaryDomain_puncture d)) hz,
        f.inverse.2 hz.1⟩⟩
  exact h.comp fullStripChart_bijOn

/-- Actual transported strip-like charts, including their punctured neighbourhoods. -/
def unaryEndChart (d : PolygonDomain 1) (i : Fin 2) : StripLikeEnd d i := by
  let f := normalizeUnaryDomain d
  let a := canonicalEndChart i
  have hmarks := normalizeUnaryDomain_puncture d
  refine
    { toFun := f.toFun ∘ a.toFun
      smooth := f.contDiffOn_closedDisc.comp a.smooth (fun _ hz ↦ (a.mapsTo_surface hz).1)
      inj := f.inverse.1.injOn.comp a.inj (fun _ hz ↦ (a.mapsTo_surface hz).1)
      boundary := fun z hz ht ↦ f.boundary (a.boundary z hz ht)
      mapsTo_surface := (canonicalDomain.mapsTo_surface_of_punctures f hmarks).comp
        a.mapsTo_surface
      mapsTo_interior := fun z hz ↦ f.interior (a.mapsTo_interior z hz)
      conformal := ?_
      tendsTo_puncture := ?_
      neighborhood := ?_ }
  · intro z hz
    have ha : DifferentiableAt ℝ a.toFun z :=
      (a.smooth.contDiffAt (mem_interior_iff_mem_nhds.mp hz)).differentiableAt (by simp)
    have hf := (f.holomorphic.differentiableAt
      (isOpen_ball.mem_nhds (a.mapsTo_interior z hz))).hasDerivAt.hasFDerivAt
    have hd := (hf.restrictScalars ℝ).comp z ha.hasFDerivAt
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      a.conformal z hz]
    simp [smul_eq_mul, mul_assoc]
  · rw [← hmarks i]
    refine UniformContinuousOn.comp_tendstoUniformlyOn_eventually ?_
      (fun _ _ ↦ sphere_subset_closedBall (canonicalDomain.puncture_mem_discBoundary i))
      (isCompact_closedBall _ _ |>.uniformContinuousOn_of_continuous f.continuous)
      a.tendsTo_puncture
    exact (eventually_mem_endHalfStrip (decide (i = 0))).mono fun s hs t ht ↦
      (a.mapsTo_surface (hs t ht)).1
  · have hf : Tendsto f.invFun (𝓝[d.surface] (d.puncture i))
        (𝓝[canonicalDomain.surface] (canonicalDomain.puncture i)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · rw [← f.inv_puncture hmarks i]
        exact ((f.continuous_inv _ (sphere_subset_closedBall (d.puncture_mem_discBoundary i))).mono
          (show d.surface ⊆ closedDisc from fun _ hz ↦ hz.1)).tendsto
      · have hmem : ∀ᶠ z in 𝓝[d.surface] (d.puncture i), z ∈ d.surface := self_mem_nhdsWithin
        exact hmem.mono fun z hz ↦
          d.mapsTo_surface_of_punctures f.symm (f.inv_puncture hmarks) hz
    filter_upwards [hf.eventually a.neighborhood, self_mem_nhdsWithin] with z hz hzd
    obtain ⟨p, hp, he⟩ := hz
    exact ⟨p, hp, (congrArg f.toFun he).trans (f.inverse.2 hzd.1)⟩

theorem unaryEndChart_apply (d : PolygonDomain 1) (i : Fin 2) (p : ℝ × ℝ) :
    (unaryEndChart d i).toFun p =
      (normalizeUnaryDomain d).toFun ((canonicalEndChart i).toFun p) := by
  simp [unaryEndChart, Function.comp_def]

theorem unaryEndChart_separated (d : PolygonDomain 1) :
    Pairwise fun i j : Fin 2 ↦
      Disjoint ((unaryEndChart d i).toFun '' endHalfStrip (decide (i = 0)))
        ((unaryEndChart d j).toFun '' endHalfStrip (decide (j = 0))) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro z ⟨p, hp, hzp⟩ ⟨q, hq, hzq⟩
  have he := hzp.trans hzq.symm
  rw [unaryEndChart_apply, unaryEndChart_apply] at he
  have he' := (normalizeUnaryDomain d).inverse.1.injOn
    ((canonicalEndChart i).mapsTo_surface hp).1 ((canonicalEndChart j).mapsTo_surface hq).1 he
  exact (Set.disjoint_left.mp (canonicalEndChart_separated hij))
    ⟨p, hp, rfl⟩ ⟨q, hq, he'.symm⟩

private theorem conjugated_matches (d e : PolygonDomain 1) (f : DiscAutomorphism)
    (h : ∀ i, f.toFun (d.puncture i) = e.puncture i) (i : Fin 2) :
    (((normalizeUnaryDomain d).trans f).trans (normalizeUnaryDomain e).symm).toFun
      (canonicalDomain.puncture i) = canonicalDomain.puncture i := by
  change (normalizeUnaryDomain e).invFun (f.toFun ((normalizeUnaryDomain d).toFun
    (canonicalDomain.puncture i))) = canonicalDomain.puncture i
  rw [normalizeUnaryDomain_puncture, h, (normalizeUnaryDomain e).inv_puncture
    (normalizeUnaryDomain_puncture e)]

/-- Exact length translation on the full closed strip for any marked change of coordinates. -/
theorem unaryFullStripChart_equivariant (d e : PolygonDomain 1) (f : DiscAutomorphism)
    (h : ∀ i, f.toFun (d.puncture i) = e.puncture i) :
    ∃ shift : ℝ, ∀ p ∈ closedStrip,
      f.toFun (unaryFullStripChart d p) = unaryFullStripChart e (p.1 + shift, p.2) := by
  obtain ⟨shift, ht⟩ := canonicalFullStrip_equivariant
    (((normalizeUnaryDomain d).trans f).trans (normalizeUnaryDomain e).symm)
    (conjugated_matches d e f h)
  refine ⟨shift, fun p hp ↦ ?_⟩
  have he := congrArg (normalizeUnaryDomain e).toFun (ht p hp)
  change (normalizeUnaryDomain e).toFun ((normalizeUnaryDomain e).invFun
    (f.toFun (unaryFullStripChart d p))) = unaryFullStripChart e (p.1 + shift, p.2) at he
  rw [(normalizeUnaryDomain e).inverse.2
    (f.mapsTo_closed ((unaryFullStripChart_bijOn d).mapsTo hp).1)] at he
  exact he

/-- The germ relation of the actual half-strip charts on arbitrary unary domains. -/
theorem unaryEndChart_germ (d e : PolygonDomain 1) (f : DiscAutomorphism)
    (h : ∀ i, f.toFun (d.puncture i) = e.puncture i) (i : Fin 2) :
    ∃ shift cutoff : ℝ, 0 ≤ cutoff ∧
      ∀ p ∈ endHalfStrip (decide (i = 0)),
        (if i = 0 then p.1 ≤ -cutoff else cutoff ≤ p.1) →
        (p.1 + shift, p.2) ∈ endHalfStrip (decide (i = 0)) ∧
        f.toFun ((unaryEndChart d i).toFun p) =
          (unaryEndChart e i).toFun (p.1 + shift, p.2) := by
  obtain ⟨shift, cutoff, hc, ht⟩ := canonicalEndChart_germ
    (((normalizeUnaryDomain d).trans f).trans (normalizeUnaryDomain e).symm)
    (conjugated_matches d e f h) i
  refine ⟨shift, cutoff, hc, fun p hp hdeep ↦ ⟨(ht p hp hdeep).1, ?_⟩⟩
  have he := congrArg (normalizeUnaryDomain e).toFun (ht p hp hdeep).2
  change (normalizeUnaryDomain e).toFun ((normalizeUnaryDomain e).invFun
    (f.toFun ((unaryEndChart d i).toFun p))) = (unaryEndChart e i).toFun (p.1 + shift, p.2) at he
  rw [(normalizeUnaryDomain e).inverse.2
    (f.mapsTo_closed ((unaryEndChart d i).mapsTo_surface hp).1)] at he
  exact he

end JainFirst.Floer.UnaryStrip

namespace JainFirst.Floer.V4

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- A selected geometry using the actual unary charts satisfies its germ predicate. -/
theorem stripEndGermEquivariance_of_unaryEndCharts (D : FloerGeometry (form := form) L)
    (hends : ∀ X : Fin 2 → O, ∀ d : PolygonDomain 1, ∀ i : Fin 2,
      ((D.polygonData 1 X d).endChart i).toFun = (UnaryStrip.unaryEndChart d i).toFun) :
    StripEndGermEquivariance D := by
  unfold StripEndGermEquivariance
  intro X d e f hf i
  simpa only [hends] using UnaryStrip.unaryEndChart_germ d e f hf i

end JainFirst.Floer.V4

