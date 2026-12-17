module

public import JainFirst.DiscBoundaryExpansionBoundary
public import JainFirst.DiscBoundaryExpansionRadial
public import JainFirst.Floer.StableStripEnds
public import JainFirst.Floer.PolygonFilling
public import JainFirst.Floer.Cards.ClassInvariant3Collars
import all JainFirst.DiscBoundaryExpansionBoundary
import all JainFirst.Floer.StableStripEnds
import all JainFirst.Floer.UnaryStripCharts
import all JainFirst.Floer.Cards.ClassInvariantAsymptotics
import all JainFirst.Floer.Cards.ClassInvariant3Log
import all JainFirst.Floer.Cards.ClassInvariant3Collars
import all JainFirst.Floer.Cards.ClassInvariant3Transitions
import all JainFirst.Floer.Cards.ClassInvariant3EndLimit
import all JainFirst.Floer.Cards.ClassInvariantEnds
import all JainFirst.Floer.PolygonFilling
import all JainFirst.Floer.Polygon

/-!
The explicit expansion extends uniformly to the closed time interval
of a strip-like end. Compute the limit in the canonical rectified end
and then use the actual asymptotics of the change of strip coordinates.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped BigOperators Topology

namespace JainFirst.DiscBoundaryExpansion

open Floer Floer.StableStrip Floer.UnaryStrip

set_option backward.isDefEq.respectTransparency false

private def phase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * I)

private theorem phase_add (a b : ℝ) : phase (a + b) = phase a * phase b := by
  simp only [phase, ofReal_add, add_mul, Complex.exp_add]

private theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

private def compressedEnd {n : ℕ} (d : PolygonDomain n) (s : ℝ) (t : ChordInterval) : ℂ :=
  stripExp (s + stableEndCutoff d) (t : ℝ)

private theorem stable_positivePoint_eq {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1))
    (s : ℝ) (t : ChordInterval) :
    (stableEndChart d i).positivePoint s t = -d.puncture i * toDisc (compressedEnd d s t) := by
  rw [StripLikeEnd.positivePoint, stableEndChart_apply]
  by_cases hi : i = 0
  · simp only [hi, decide_true, ↓reduceIte, rectifiedPair, neg_neg,
      sub_sub_cancel, fullStripChart, compressedEnd]
  · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte, rectifiedPair, fullStripChart, compressedEnd]

private theorem compressedEnd_uniform {n : ℕ} (d : PolygonDomain n) :
    TendstoUniformlyOn (compressedEnd d) (fun _ ↦ 0) atTop univ := by
  have hshift : Tendsto (fun s : ℝ ↦ s + stableEndCutoff d) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  exact (hshift.eventually (Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_stripExp (Icc (0 : ℝ) 1)) ε hε)).mono
    (fun _ hs t _ ↦ hs t t.property)

private theorem rotated_compressed_arg (s : ℝ) (t : ChordInterval) :
    (-I * stripExp s (t : ℝ)).arg = Real.pi / 2 - Real.pi * (t : ℝ) := by
  have hl := congrArg Complex.im (stripLog_stripExp (s := s) t.property)
  have he : (stripLog (stripExp s (t : ℝ))).im =
      -(-I * stripExp s (t : ℝ)).arg / Real.pi + 1 / 2 := by
    simp [stripLog, Complex.div_ofReal_im, Complex.log_im]
  rw [he] at hl
  simp only [stripPoint, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, I_im,
    I_re, mul_one, mul_zero, add_zero, zero_add] at hl
  field_simp [Real.pi_ne_zero] at hl
  simp only [neg_mul]
  linarith

private def denominatorArg (w : ℂ) : ℝ := ((-I) * (w + I)).arg

private theorem continuousAt_denominatorArg : ContinuousAt denominatorArg 0 := by
  have hinner : ContinuousAt (fun w : ℂ ↦ -I * (w + I)) 0 := by fun_prop
  have hval : -(I : ℂ) * (0 + I) = 1 := by simp [neg_mul, I_mul_I]
  have harg : ContinuousAt Complex.arg (-(I : ℂ) * (0 + I)) := by
    rw [hval]
    exact Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp)))
  exact ContinuousAt.comp (f := fun w : ℂ ↦ -I * (w + I)) (x := 0) harg hinner

private theorem denominatorArg_zero : denominatorArg 0 = 0 := by
  simp [denominatorArg, neg_mul, I_mul_I]

private theorem stable_end_ownArg {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1))
    (s : ℝ) (t : ChordInterval) :
    (1 - (stableEndChart d i).positivePoint s t / d.puncture i).arg =
      Real.pi / 2 - Real.pi * (t : ℝ) - denominatorArg (compressedEnd d s t) := by
  let w := compressedEnd d s t
  have hw : 0 ≤ w.im := stripExp_im_nonneg t.property
  have hw0 : w ≠ 0 := by unfold w compressedEnd stripExp; exact neg_ne_zero.mpr (Complex.exp_ne_zero _)
  have hp0 : d.puncture i ≠ 0 := Complex.exp_ne_zero _
  have hI0 : (-I : ℂ) ≠ 0 := neg_ne_zero.mpr I_ne_zero
  have hd : w + I ≠ 0 := add_I_ne_zero_of_im_nonneg hw
  have hZ : 1 - (-d.puncture i * toDisc w) / d.puncture i = ((2 : ℝ) : ℂ) * (w / (w + I)) := by
    unfold toDisc
    rw [Complex.ofReal_ofNat]
    field_simp
    ring
  have hrotate : (-I * w) / (-I * (w + I)) = w / (w + I) := by
    field_simp
  have hnum : 0 ≤ (-I * w).re := by simpa only [Complex.mul_re, Complex.neg_re, Complex.neg_im,
    I_re, I_im, neg_zero, zero_mul, neg_one_mul, zero_sub, neg_neg] using hw
  have hden : 0 < (-I * (w + I)).re := by
    have he : (-I * (w + I)).re = w.im + 1 := by
      simp [Complex.mul_re, Complex.add_im]
    rw [he]
    linarith
  have ha := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hnum)
  have hc := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hden))
  have hprincipal : (-I * w).arg - (-I * (w + I)).arg ∈ Ioc (-Real.pi) Real.pi :=
    ⟨by linarith [ha.1, hc.2], by linarith [ha.2, hc.1]⟩
  rw [stable_positivePoint_eq, hZ, Complex.arg_real_mul _ (by norm_num : (0 : ℝ) < 2), ← hrotate,
    (Complex.arg_div_eq_sub_arg_iff (mul_ne_zero hI0 hw0) (mul_ne_zero hI0 hd)).mpr hprincipal]
  rw [show (-I * w).arg = Real.pi / 2 - Real.pi * (t : ℝ) from
    rotated_compressed_arg (s + stableEndCutoff d) t]
  rfl

private def otherArguments {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) (z : ℂ) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, (1 - z / d.puncture j).arg

private theorem continuousAt_otherArguments {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) :
    ContinuousAt (otherArguments d i) (d.puncture i) := by
  have harg (j : Fin (n + 1)) (hj : j ∈ Finset.univ.erase i) :
      ContinuousAt (fun z : ℂ ↦ (1 - z / d.puncture j).arg) (d.puncture i) := by
    have hne := (puncture_inj d).ne ((Finset.mem_erase.mp hj).1).symm
    have hslit := one_sub_div_mem_slitPlane (puncture_norm d j) (puncture_norm d i).le hne
    have hinner : ContinuousAt (fun z : ℂ ↦ 1 - z / d.puncture j) (d.puncture i) := by fun_prop
    exact ContinuousAt.comp (f := fun z : ℂ ↦ 1 - z / d.puncture j) (x := d.puncture i)
      (Complex.continuousAt_arg hslit) hinner
  have hs (S : Finset (Fin (n + 1))) (hS : S ⊆ Finset.univ.erase i) :
      ContinuousAt (fun z : ℂ ↦ ∑ j ∈ S, (1 - z / d.puncture j).arg) (d.puncture i) := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuousAt_const
    | @insert j S hj ih =>
      have hJ : j ∈ Finset.univ.erase i := hS (Finset.mem_insert_self _ _)
      have hTail : S ⊆ Finset.univ.erase i := fun _ hx ↦ hS (Finset.mem_insert_of_mem hx)
      have he : (fun z : ℂ ↦ ∑ k ∈ insert j S, (1 - z / d.puncture k).arg) =
          (fun z : ℂ ↦ (1 - z / d.puncture j).arg + ∑ k ∈ S, (1 - z / d.puncture k).arg) := by
        funext z
        rw [Finset.sum_insert hj]
      rw [he]
      exact (harg j hJ).add (ih hTail)
  exact hs _ (fun _ h ↦ h)

private theorem stable_positivePoint_uniform {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) :
    TendstoUniformlyOn (stableEndChart d i).positivePoint (fun _ ↦ d.puncture i) atTop univ := by
  let f (w : ℂ) := -d.puncture i * toDisc w
  have h0 : f 0 = d.puncture i := by
    dsimp only [f]
    rw [toDisc_zero]
    ring
  have hc : ContinuousAt f 0 := by
    have hden : (0 : ℂ) + I ≠ 0 := by simp
    unfold f toDisc
    fun_prop
  rw [uniform_const_iff]
  have h := hc.tendsto.comp (uniform_const_iff.mp (compressedEnd_uniform d))
  rw [h0] at h
  simpa only [Function.comp_def, f, stable_positivePoint_eq] using h

private def leadingPhase {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) (t : ChordInterval) : ℂ :=
  phase (rotationAngle d - ((Real.pi / 2 - Real.pi * (t : ℝ)) + otherArguments d i (d.puncture i)) /
    (n + 1 : ℝ))

private def correctedEnd {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) (s : ℝ) (t : ChordInterval) : ℂ :=
  let z := (stableEndChart d i).positivePoint s t
  z * phase ((denominatorArg (compressedEnd d s t) - (otherArguments d i z - otherArguments d i (d.puncture i))) /
    (n + 1 : ℝ))

private theorem correctedEnd_uniform {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) :
    TendstoUniformlyOn (correctedEnd d i) (fun _ ↦ d.puncture i) atTop univ := by
  rw [uniform_const_iff]
  have hz := uniform_const_iff.mp (stable_positivePoint_uniform d i)
  have hw := uniform_const_iff.mp (compressedEnd_uniform d)
  have hden := continuousAt_denominatorArg.tendsto.comp hw
  rw [denominatorArg_zero] at hden
  have hoff := (continuousAt_otherArguments d i).tendsto.comp hz
  have hcorr := (hden.sub (hoff.sub (tendsto_const_nhds (x := otherArguments d i (d.puncture i))))).div_const
    (n + 1 : ℝ)
  have hc : Continuous phase := by unfold phase; fun_prop
  have hphase := (hc.tendsto (0 : ℝ)).comp (show Tendsto _ _ (𝓝 (0 : ℝ)) from by
    simpa only [sub_self, sub_zero, zero_div] using hcorr)
  simpa only [correctedEnd, Function.comp_def, phase, ofReal_zero, zero_mul, Complex.exp_zero, mul_one] using
    hz.mul hphase

private theorem stable_end_factor {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1))
    (s : ℝ) (t : ChordInterval) :
    expandPoint d ((stableEndChart d i).positivePoint s t) = leadingPhase d i t * correctedEnd d i s t := by
  let z := (stableEndChart d i).positivePoint s t
  let u := Real.pi / 2 - Real.pi * (t : ℝ)
  let e := denominatorArg (compressedEnd d s t)
  let B := otherArguments d i z
  let B₀ := otherArguments d i (d.puncture i)
  have hsum : (∑ j, (1 - z / d.puncture j).arg) = B + (u - e) := by
    rw [← Finset.sum_erase_add Finset.univ (fun j ↦ (1 - z / d.puncture j).arg) (Finset.mem_univ i)]
    change B + (1 - (stableEndChart d i).positivePoint s t / d.puncture i).arg = B + (u - e)
    rw [stable_end_ownArg]
  change z * phase (rotationAngle d - (∑ j, (1 - z / d.puncture j).arg) / (n + 1 : ℝ)) =
    phase (rotationAngle d - (u + B₀) / (n + 1 : ℝ)) * (z * phase ((e - (B - B₀)) / (n + 1 : ℝ)))
  rw [hsum]
  have he : rotationAngle d - (B + (u - e)) / (n + 1 : ℝ) =
      (rotationAngle d - (u + B₀) / (n + 1 : ℝ)) + (e - (B - B₀)) / (n + 1 : ℝ) := by ring
  rw [he, phase_add]
  ring

private theorem endArc_factor {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) (t : ChordInterval) :
    (boundaryArc (beginAngle d i) (endAngle d i) t : ℂ) = leadingPhase d i t * d.puncture i := by
  let u := Real.pi / 2 - Real.pi * (t : ℝ)
  let B := otherArguments d i (d.puncture i)
  change phase (beginAngle d i + (endAngle d i - beginAngle d i) * (t : ℝ)) =
    phase (rotationAngle d - (u + B) / (n + 1 : ℝ)) * phase (d.angle i)
  rw [← phase_add]
  congr 1
  have h := puncture_expansion_angle d i u
  change d.angle i + rotationAngle d - (u + B) / (n + 1 : ℝ) =
    beginAngle d i + (Real.pi / 2 - u) / (n + 1 : ℝ) at h
  rw [show rotationAngle d - (u + B) / (n + 1 : ℝ) + d.angle i =
    d.angle i + rotationAngle d - (u + B) / (n + 1 : ℝ) by ring, h, endAngle]
  unfold u
  ring

/-- The explicit expansion converges uniformly on the entire closed time
interval of the canonical end, in rectified coordinates. -/
theorem expandPoint_stable_positiveEndLimit {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) :
    TendstoUniformlyOn (fun s t ↦ expandPoint d ((stableEndChart d i).positivePoint s t))
      (fun t ↦ (boundaryArc (beginAngle d i) (endAngle d i) t : ℂ)) atTop univ := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (correctedEnd_uniform d i) ε hε]
    with s hs t ht
  rw [stable_end_factor, endArc_factor, dist_eq_norm, ← mul_sub,
    norm_mul, show ‖leadingPhase d i t‖ = 1 from phase_norm _, one_mul, ← dist_eq_norm]
  exact hs t ht

/-- Every actual strip-like end has the same uniform limit in its positive
rectified coordinates. The transition to the canonical chart supplies the
time coordinate uniformly on the closed interval. -/
theorem expandPoint_positiveEndLimit {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) (a : StripLikeEnd d i) :
    TendstoUniformlyOn (fun s t ↦ expandPoint d (a.positivePoint s t))
      (fun t ↦ (boundaryArc (beginAngle d i) (endAngle d i) t : ℂ)) atTop univ := by
  let b := stableEndChart d i
  let f := DiscAutomorphism.refl
  have hf (j : Fin (n + 1)) : f.toFun (d.puncture j) = d.puncture j := rfl
  let A := boundaryArc (beginAngle d i) (endAngle d i)
  have hA : Continuous (fun t : ChordInterval ↦ (A t : ℂ)) :=
    continuous_subtype_val.comp A.continuous
  obtain ⟨_, _, ht⟩ := a.exists_tendstoUniformlyOn_rectifiedTransition b f hf
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hA) (ε / 2) (half_pos hε)
  obtain ⟨R, hR⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
    (expandPoint_stable_positiveEndLimit d i) (ε / 2) (half_pos hε))
  filter_upwards [a.eventually_rectifiedTransition_spec b f hf,
    a.rectified_escape b f hf R, Metric.tendstoUniformlyOn_iff.mp ht δ hδ]
    with s hspec hlen htime t _
  let g := a.rectifiedTransition b f (stripPoint s t)
  let u := chordParameter g.im
  have hu : (u : ℝ) = g.im := by
    exact congrArg Subtype.val (show chordParameter g.im = ⟨g.im, (hspec t).2.1⟩ from
      projIcc_of_mem zero_le_one (hspec t).2.1)
  have heq : b.positivePoint g.re u = a.positivePoint s t := (hspec t).2.2
  have hud : dist t u < δ := by
    simpa [Subtype.dist_eq, Real.dist_eq, hu, abs_sub_comm, g] using htime t t.property
  have h₁ := huc hud
  have h₂ := hR g.re (hlen t t.property).le u (mem_univ _)
  rw [← heq]
  exact (dist_triangle _ (A u : ℂ) _).trans_lt (by linarith [h₁, h₂])

/-- The actual unrectified limit, with the output interval read in reverse.
Uniformity includes both boundary rays of the half-strip. -/
theorem expandPoint_endLimit {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) (a : StripLikeEnd d i) :
    TendstoUniformlyOn (fun s (t : ChordInterval) ↦ expandPoint d (a.toFun (s, t)))
      (fun t : ChordInterval ↦ (boundaryArc (beginAngle d i) (endAngle d i)
        (if i = 0 then chordParameter (1 - (t : ℝ)) else t) : ℂ))
      (endFilter (decide (i = 0))) univ := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h := Metric.tendstoUniformlyOn_iff.mp (expandPoint_positiveEndLimit d i a) ε hε
  by_cases hi : i = 0
  · rw [show endFilter (decide (i = 0)) = atBot by simp [endFilter, hi]]
    filter_upwards [tendsto_neg_atBot_atTop.eventually h] with s hs t _
    let u := reflectedChordParameter t
    have hr : chordParameter (1 - (t : ℝ)) = u := projIcc_of_mem zero_le_one u.property
    have hp : a.positivePoint (-s) u = a.toFun (s, t) := by
      simp [StripLikeEnd.positivePoint, hi, u, reflectedChordParameter]
    rw [ite_eq_left hi, hr, ← hp]
    exact hs u (mem_univ _)
  · rw [show endFilter (decide (i = 0)) = atTop by simp [endFilter, hi]]
    filter_upwards [h] with s hs t ht
    simpa only [StripLikeEnd.positivePoint, hi, ↓reduceIte] using hs t ht

/-- The end-limit field of an initial expansion whose embedding is the
explicit expansion map on the punctured source. -/
theorem expandPoint_endLimit_of_embed {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1))
    (a : StripLikeEnd d i) (embed : C(d.surface, closedDisc))
    (hembed : ∀ z : d.surface, (embed z : ℂ) = expandPoint d z.val) :
    TendstoUniformlyOn
      (fun s (t : ChordInterval) ↦ by
        classical
        exact if h : a.toFun (s, t) ∈ d.surface then (embed ⟨_, h⟩ : ℂ) else 0)
      (fun t : ChordInterval ↦ (boundaryArc (beginAngle d i) (endAngle d i)
        (if i = 0 then chordParameter (1 - (t : ℝ)) else t) : ℂ))
      (endFilter (decide (i = 0))) univ := by
  classical
  apply (expandPoint_endLimit d i a).congr
  filter_upwards [eventually_mem_endHalfStrip (decide (i = 0))] with s hs t _
  have hm := a.mapsTo_surface (hs t t.property)
  change expandPoint d (a.toFun (s, t)) =
    (if h : a.toFun (s, t) ∈ d.surface then (embed ⟨_, h⟩ : ℂ) else 0)
  rw [dite_eq_left hm, hembed]

end JainFirst.DiscBoundaryExpansion
