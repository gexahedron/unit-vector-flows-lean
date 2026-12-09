module

public import JainFirst.Floer.Polygon
public import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import Mathlib.Analysis.Complex.Conformal
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected

/-!
# Holomorphic strip coordinates for changes of marked domain

The Cauchy–Riemann condition in `StripLikeEnd` is stated in real product coordinates.
This file converts it to complex differentiability and constructs the actual inverse-chart
change of end coordinates. It proves holomorphy sufficiently far along the end, uniform escape
of its length coordinate, and preservation of the union of the two boundary lines. The
orientation of each individual line and the translation asymptotics are separate steps.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped Topology

namespace JainFirst.Floer

/-- The complex-coordinate version of the closed half-strip. -/
def complexEndHalfStrip (out : Bool) : Set ℂ :=
  Complex.equivRealProdCLM ⁻¹' endHalfStrip out

private theorem eventually_mem_endHalfStrip (out : Bool) :
    ∀ᶠ s in endFilter out, ∀ t ∈ Icc (0 : ℝ) 1, (s, t) ∈ endHalfStrip out := by
  cases out with
  | false => exact (eventually_ge_atTop 0).mono fun s hs t ht ↦ ⟨hs, ht⟩
  | true => exact (eventually_le_atBot 0).mono fun s hs t ht ↦ ⟨hs, ht⟩

private theorem mem_interior_endHalfStrip_iff (out : Bool) (z : ℝ × ℝ) :
    z ∈ interior (endHalfStrip out) ↔
      (if out then z.1 < 0 else 0 < z.1) ∧ z.2 ∈ Ioo 0 1 := by
  cases out with
  | false =>
    change z ∈ interior (Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) ↔ _
    rw [interior_prod_eq, interior_Ici, interior_Icc]
    rfl
  | true =>
    change z ∈ interior (Iic (0 : ℝ) ×ˢ Icc (0 : ℝ) 1) ↔ _
    rw [interior_prod_eq, interior_Iic, interior_Icc]
    rfl

namespace StripLikeEnd

variable {n : ℕ} {d e : PolygonDomain n} {i : Fin (n + 1)}

/-- A strip-like end read as a function of one complex variable. -/
def complexFun (a : StripLikeEnd d i) (z : ℂ) : ℂ := a.toFun (z.re, z.im)

private theorem interior_mem {z : ℂ}
    (hz : z ∈ interior (complexEndHalfStrip (decide (i = 0)))) :
    (z.re, z.im) ∈ interior (endHalfStrip (decide (i = 0))) := by
  change Complex.equivRealProdCLM z ∈ interior _
  change z ∈ interior (Complex.equivRealProdCLM.toHomeomorph ⁻¹' _) at hz
  rwa [← Complex.equivRealProdCLM.toHomeomorph.preimage_interior] at hz

private theorem mem_complex_interior_iff (z : ℂ) :
    z ∈ interior (complexEndHalfStrip (decide (i = 0))) ↔
      (z.re, z.im) ∈ interior (endHalfStrip (decide (i = 0))) := by
  change z ∈ interior (Complex.equivRealProdCLM.toHomeomorph ⁻¹' _) ↔ _
  rw [← Complex.equivRealProdCLM.toHomeomorph.preimage_interior]
  rfl

/-- A strip-like end is holomorphic on the interior of its complex half-strip. -/
theorem differentiableOn_complexFun (a : StripLikeEnd d i) :
    DifferentiableOn ℂ a.complexFun
      (interior (complexEndHalfStrip (decide (i = 0)))) := by
  intro z hz
  have hp := interior_mem hz
  have ha := a.smooth.differentiableOn (by simp) |>.differentiableAt
    (mem_interior_iff_mem_nhds.mp hp)
  have hcomp := ha.hasFDerivAt.comp z Complex.equivRealProdCLM.hasFDerivAt
  have hreal : DifferentiableAt ℝ a.complexFun z := hcomp.differentiableAt
  apply DifferentiableAt.differentiableWithinAt
  refine differentiableAt_complex_iff_differentiableAt_real.mpr ⟨hreal, ?_⟩
  rw [show fderiv ℝ a.complexFun z =
    (fderiv ℝ a.toFun (z.re, z.im)).comp
      Complex.equivRealProdCLM.toContinuousLinearMap from hcomp.fderiv]
  simpa [ContinuousLinearMap.comp_apply, mul_comm] using a.conformal (z.re, z.im) hp

/-- The end chart is injective in complex half-strip coordinates. -/
theorem injOn_complexFun (a : StripLikeEnd d i) :
    InjOn a.complexFun (complexEndHalfStrip (decide (i = 0))) := by
  intro z hz w hw h
  exact Complex.equivRealProdCLM.injective (a.inj hz hw h)

/-- Interior end coordinates map to the open disc. -/
theorem mapsTo_complexFun_interior (a : StripLikeEnd d i) :
    MapsTo a.complexFun (interior (complexEndHalfStrip (decide (i = 0)))) openDisc :=
  fun _ hz ↦ a.mapsTo_interior _ (interior_mem hz)

/-- A change of marked domain eventually takes the entire closed source end into the target
end image, uniformly in the time coordinate. -/
theorem eventually_mem_endImage (a : StripLikeEnd d i) (b : StripLikeEnd e i)
    (f : DiscAutomorphism) (hf : ∀ j, f.toFun (d.puncture j) = e.puncture j) :
    ∀ᶠ s in endFilter (decide (i = 0)), ∀ t ∈ Icc (0 : ℝ) 1,
      f.toFun (a.toFun (s, t)) ∈ b.toFun '' endHalfStrip (decide (i = 0)) := by
  have hc : ContinuousWithinAt f.toFun d.surface (d.puncture i) :=
    (f.continuous _ (sphere_subset_closedBall (d.puncture_mem_discBoundary i))).mono
      (fun _ hz ↦ hz.1)
  have ht := hc.tendsto_nhdsWithin (d.mapsTo_surface_of_punctures f hf)
  rw [hf i] at ht
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp (ht.eventually b.neighborhood)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp a.tendsTo_puncture ε hε,
    eventually_mem_endHalfStrip (decide (i = 0))] with s hs hu t ht
  exact hsub ⟨mem_ball.mpr (by simpa only [dist_comm] using hs t ht),
    a.mapsTo_surface (hu t ht)⟩

/-- The change of closed real strip coordinates, using the target chart's actual inverse. -/
def closedTransition (a : StripLikeEnd d i) (b : StripLikeEnd e i)
    (f : DiscAutomorphism) (z : ℝ × ℝ) : ℝ × ℝ :=
  invFunOn b.toFun (endHalfStrip (decide (i = 0))) (f.toFun (a.toFun z))

/-- The actual closed-strip coordinate change, expressed as a function of a complex variable. -/
def closedComplexTransition (a : StripLikeEnd d i) (b : StripLikeEnd e i)
    (f : DiscAutomorphism) (z : ℂ) : ℂ :=
  Complex.equivRealProdCLM.symm (a.closedTransition b f (z.re, z.im))

/-- The inverse defining the closed transition eventually belongs to the target half-strip
and satisfies the change-of-chart equation, uniformly in time. -/
theorem eventually_closedTransition_spec (a : StripLikeEnd d i) (b : StripLikeEnd e i)
    (f : DiscAutomorphism) (hf : ∀ j, f.toFun (d.puncture j) = e.puncture j) :
    ∀ᶠ s in endFilter (decide (i = 0)), ∀ t ∈ Icc (0 : ℝ) 1,
      a.closedTransition b f (s, t) ∈ endHalfStrip (decide (i = 0)) ∧
      b.toFun (a.closedTransition b f (s, t)) = f.toFun (a.toFun (s, t)) := by
  filter_upwards [a.eventually_mem_endImage b f hf] with s hs t ht
  exact invFunOn_pos (hs t ht)

private theorem boundary_preimage (b : StripLikeEnd e i) {w : ℝ × ℝ}
    (hw : w ∈ endHalfStrip (decide (i = 0))) (hb : b.toFun w ∈ discBoundary) :
    w.1 = 0 ∨ w.2 = 0 ∨ w.2 = 1 := by
  by_contra! hn
  have hfirst : (if decide (i = 0) then w.1 < 0 else 0 < w.1) := by
    have h := hw.1
    split_ifs at h ⊢
    · exact lt_of_le_of_ne h hn.1
    · exact lt_of_le_of_ne h (Ne.symm hn.1)
  have ht : w.2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hw.2.1 (Ne.symm hn.2.1), lt_of_le_of_ne hw.2.2 hn.2.2⟩
  have hi := b.mapsTo_interior w
    ((mem_interior_endHalfStrip_iff _ _).mpr ⟨hfirst, ht⟩)
  have hnorm := mem_sphere_zero_iff_norm.mp hb
  have hlt := mem_ball_zero_iff.mp hi
  exact (lt_irrefl 1 (hnorm ▸ hlt))

/-- The closed transition escapes every compact subset of the target half-strip, uniformly
in the time coordinate. -/
theorem eventually_closedTransition_not_mem_compact (a : StripLikeEnd d i)
    (b : StripLikeEnd e i) (f : DiscAutomorphism)
    (hf : ∀ j, f.toFun (d.puncture j) = e.puncture j)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ endHalfStrip (decide (i = 0))) :
    ∀ᶠ s in endFilter (decide (i = 0)), ∀ t ∈ Icc (0 : ℝ) 1,
      a.closedTransition b f (s, t) ∉ K := by
  have hclosed := (hK.image_of_continuousOn (b.smooth.continuousOn.mono hKU)).isClosed
  have hp : e.puncture i ∉ b.toFun '' K := by
    rintro ⟨w, hw, heq⟩
    exact (b.mapsTo_surface (hKU hw)).2 ⟨i, heq.symm⟩
  have hc : ContinuousWithinAt f.toFun d.surface (d.puncture i) :=
    (f.continuous _ (sphere_subset_closedBall (d.puncture_mem_discBoundary i))).mono
      (fun _ hz ↦ hz.1)
  have ht := hc.tendsto_nhdsWithin (d.mapsTo_surface_of_punctures f hf)
  rw [hf i] at ht
  have hcap := hclosed.isOpen_compl.mem_nhds hp
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    (ht.eventually (mem_nhdsWithin_of_mem_nhds hcap))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp a.tendsTo_puncture ε hε,
    eventually_mem_endHalfStrip (decide (i = 0)), a.eventually_closedTransition_spec b f hf]
    with s hs hu hw t htt hmem
  have hnot := hsub ⟨mem_ball.mpr (by simpa only [dist_comm] using hs t htt),
    a.mapsTo_surface (hu t htt)⟩
  apply hnot
  exact ⟨a.closedTransition b f (s, t), hmem, (hw t htt).2⟩

/-- The target length tends uniformly towards the removed end. -/
theorem eventually_closedTransition_length (a : StripLikeEnd d i)
    (b : StripLikeEnd e i) (f : DiscAutomorphism)
    (hf : ∀ j, f.toFun (d.puncture j) = e.puncture j) (R : ℝ) :
    ∀ᶠ s in endFilter (decide (i = 0)), ∀ t ∈ Icc (0 : ℝ) 1,
      if decide (i = 0) then (a.closedTransition b f (s, t)).1 < R
      else R < (a.closedTransition b f (s, t)).1 := by
  let K : Set (ℝ × ℝ) :=
    (if decide (i = 0) then Icc R 0 else Icc 0 R) ×ˢ Icc 0 1
  have hK : IsCompact K := by
    dsimp [K]
    split <;> exact isCompact_Icc.prod isCompact_Icc
  have hKU : K ⊆ endHalfStrip (decide (i = 0)) := by
    rintro w ⟨hw, ht⟩
    refine ⟨?_, ht⟩
    by_cases hi : i = 0
    · simp [hi] at hw ⊢
      exact hw.2
    · simp [hi] at hw ⊢
      exact hw.1
  filter_upwards [a.eventually_closedTransition_not_mem_compact b f hf hK hKU,
    a.eventually_closedTransition_spec b f hf] with s hn hs t ht
  have hw := (hs t ht).1
  by_cases hi : i = 0
  · simp [hi] at hw ⊢
    by_contra! h
    apply hn t ht
    have hmem : a.closedTransition b f (s, t) ∈ Icc R 0 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨⟨h, hw.1⟩, hw.2⟩
    simpa [K, hi] using hmem
  · simp [hi] at hw ⊢
    by_contra! h
    apply hn t ht
    have hmem : a.closedTransition b f (s, t) ∈ Icc 0 R ×ˢ Icc (0 : ℝ) 1 :=
      ⟨⟨hw.1, h⟩, hw.2⟩
    simpa [K, hi] using hmem

/-- A marked reparametrization eventually avoids the compact finite edge of the target end. -/
theorem eventually_ne_zero_closedTransition_re (a : StripLikeEnd d i)
    (b : StripLikeEnd e i) (f : DiscAutomorphism)
    (hf : ∀ j, f.toFun (d.puncture j) = e.puncture j) :
    ∀ᶠ s in endFilter (decide (i = 0)), ∀ t ∈ Icc (0 : ℝ) 1,
      (a.closedTransition b f (s, t)).1 ≠ 0 := by
  filter_upwards [a.eventually_closedTransition_length b f hf 0] with s hs t ht
  have h := hs t ht
  split_ifs at h
  · exact h.ne
  · exact h.ne'

/-- Far along either end, the change of coordinates sends the two boundary lines into the
two boundary lines. Identifying each individual line is a further orientation statement. -/
theorem eventually_closedTransition_boundary (a : StripLikeEnd d i) (b : StripLikeEnd e i)
    (f : DiscAutomorphism) (hf : ∀ j, f.toFun (d.puncture j) = e.puncture j) :
    ∀ᶠ s in endFilter (decide (i = 0)), ∀ t ∈ Icc (0 : ℝ) 1,
      (t = 0 ∨ t = 1) →
      (a.closedTransition b f (s, t)).2 = 0 ∨ (a.closedTransition b f (s, t)).2 = 1 := by
  filter_upwards [a.eventually_closedTransition_spec b f hf,
    a.eventually_ne_zero_closedTransition_re b f hf,
    eventually_mem_endHalfStrip (decide (i = 0))] with s hs hn hu t ht hb
  have hboundary : b.toFun (a.closedTransition b f (s, t)) ∈ discBoundary := by
    rw [(hs t ht).2]
    exact f.boundary (a.boundary (s, t) (hu t ht) hb)
  exact (b.boundary_preimage (hs t ht).1 hboundary).resolve_left (hn t ht)

/-- The source points where the automorphism lands in the target's interior end image. -/
def transitionSource (a : StripLikeEnd d i) (b : StripLikeEnd e i)
    (f : DiscAutomorphism) : Set ℂ :=
  interior (complexEndHalfStrip (decide (i = 0))) ∩
    (f.toFun ∘ a.complexFun) ⁻¹'
      (b.complexFun '' interior (complexEndHalfStrip (decide (i = 0))))

/-- The inverse target end chart composed with the automorphism and the source end chart. -/
def transition (a : StripLikeEnd d i) (b : StripLikeEnd e i)
    (f : DiscAutomorphism) (z : ℂ) : ℂ :=
  invFunOn b.complexFun (interior (complexEndHalfStrip (decide (i = 0))))
    (f.toFun (a.complexFun z))

/-- The interior overlap of the two end charts is open. -/
theorem isOpen_transitionSource (a : StripLikeEnd d i) (b : StripLikeEnd e i)
    (f : DiscAutomorphism) : IsOpen (a.transitionSource b f) := by
  have hopen := isOpen_image_of_differentiableOn_of_injOn isOpen_interior
    b.differentiableOn_complexFun (b.injOn_complexFun.mono interior_subset)
  have hc := (f.holomorphic.comp a.differentiableOn_complexFun
    a.mapsTo_complexFun_interior).continuousOn
  exact hc.isOpen_inter_preimage isOpen_interior hopen

/-- The inverses on the closed strip and its interior coincide on the interior overlap. -/
theorem closedComplexTransition_eq_transition (a : StripLikeEnd d i)
    (b : StripLikeEnd e i) (f : DiscAutomorphism) {z : ℂ}
    (hz : z ∈ a.transitionSource b f) :
    a.closedComplexTransition b f z = a.transition b f z := by
  have hw : a.transition b f z ∈ interior (complexEndHalfStrip (decide (i = 0))) :=
    invFunOn_mem hz.2
  have hweq : b.complexFun (a.transition b f z) = f.toFun (a.complexFun z) :=
    invFunOn_eq hz.2
  have hrealmem := interior_subset (interior_mem hw)
  have htarget : f.toFun (a.complexFun z) ∈
      b.toFun '' endHalfStrip (decide (i = 0)) :=
    ⟨((a.transition b f z).re, (a.transition b f z).im), hrealmem, hweq⟩
  have hc := invFunOn_pos htarget
  have heq := b.inj hc.1 hrealmem (hc.2.trans hweq.symm)
  change Complex.equivRealProdCLM.symm
    (invFunOn b.toFun (endHalfStrip (decide (i = 0))) (f.toFun (a.complexFun z))) =
      a.transition b f z
  rw [heq]
  exact Complex.equivRealProdCLM.symm_apply_apply _

/-- The change of interior end coordinates is holomorphic at every point of the overlap. -/
theorem differentiableAt_transition (a : StripLikeEnd d i) (b : StripLikeEnd e i)
    (f : DiscAutomorphism) {z : ℂ} (hz : z ∈ a.transitionSource b f) :
    DifferentiableAt ℂ (a.transition b f) z := by
  have hb := b.differentiableOn_complexFun.invFunOn isOpen_interior
    (b.injOn_complexFun.mono interior_subset)
  have hopen := isOpen_image_of_differentiableOn_of_injOn isOpen_interior
    b.differentiableOn_complexFun (b.injOn_complexFun.mono interior_subset)
  exact (hb.differentiableAt (hopen.mem_nhds hz.2)).comp z
    ((f.holomorphic.differentiableAt (isOpen_ball.mem_nhds
      (a.mapsTo_complexFun_interior hz.1))).comp z
      (a.differentiableOn_complexFun.differentiableAt (isOpen_interior.mem_nhds hz.1)))

/-- The closed-strip inverse is holomorphic at every point of the interior overlap. -/
theorem differentiableAt_closedComplexTransition (a : StripLikeEnd d i)
    (b : StripLikeEnd e i) (f : DiscAutomorphism) {z : ℂ}
    (hz : z ∈ a.transitionSource b f) :
    DifferentiableAt ℂ (a.closedComplexTransition b f) z := by
  apply (a.differentiableAt_transition b f hz).congr_of_eventuallyEq
  filter_upwards [(a.isOpen_transitionSource b f).mem_nhds hz] with w hw
  exact a.closedComplexTransition_eq_transition b f hw

/-- Every sufficiently distant interior time slice belongs to the overlap of the two end
charts. The length threshold is independent of the interior time coordinate. -/
theorem eventually_mem_transitionSource (a : StripLikeEnd d i) (b : StripLikeEnd e i)
    (f : DiscAutomorphism) (hf : ∀ j, f.toFun (d.puncture j) = e.puncture j) :
    ∀ᶠ s : ℝ in endFilter (decide (i = 0)), ∀ t ∈ Ioo (0 : ℝ) 1,
      (s : ℂ) + (t : ℂ) * Complex.I ∈ a.transitionSource b f := by
  have hlength : ∀ᶠ s in endFilter (decide (i = 0)),
      (if decide (i = 0) then s < 0 else 0 < s) := by
    by_cases hi : i = 0
    · simpa [endFilter, hi] using (eventually_lt_atBot (0 : ℝ))
    · simpa [endFilter, hi] using (eventually_gt_atTop (0 : ℝ))
  filter_upwards [a.eventually_closedTransition_spec b f hf,
    a.eventually_ne_zero_closedTransition_re b f hf, hlength] with s hs hn hlen t ht
  have htt : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hp : (s, t) ∈ interior (endHalfStrip (decide (i = 0))) :=
    (mem_interior_endHalfStrip_iff _ _).mpr ⟨hlen, ht⟩
  have hz : (s : ℂ) + (t : ℂ) * Complex.I ∈
      interior (complexEndHalfStrip (decide (i = 0))) := by
    apply (mem_complex_interior_iff _).mpr
    simpa using hp
  refine ⟨hz, ?_⟩
  set w := a.closedTransition b f (s, t)
  have hw := (hs t htt).1
  have hwi : w.2 ≠ 0 ∧ w.2 ≠ 1 := by
    have hb : ¬(w.2 = 0 ∨ w.2 = 1) := by
      intro hb
      have hboundary := b.boundary w hw hb
      rw [(hs t htt).2] at hboundary
      have hinside := f.interior (a.mapsTo_interior (s, t) hp)
      have hnorm := mem_sphere_zero_iff_norm.mp hboundary
      exact (lt_irrefl 1 (hnorm ▸ mem_ball_zero_iff.mp hinside))
    exact not_or.mp hb
  have hwfirst : (if decide (i = 0) then w.1 < 0 else 0 < w.1) := by
    have hwle := hw.1
    have hwne := hn t htt
    split_ifs at hwle ⊢
    · exact lt_of_le_of_ne hwle hwne
    · exact lt_of_le_of_ne hwle (Ne.symm hwne)
  have hwint : w ∈ interior (endHalfStrip (decide (i = 0))) :=
    (mem_interior_endHalfStrip_iff _ _).mpr ⟨hwfirst,
      lt_of_le_of_ne hw.2.1 hwi.1.symm, lt_of_le_of_ne hw.2.2 hwi.2⟩
  refine ⟨(w.1 : ℂ) + (w.2 : ℂ) * Complex.I, ?_, ?_⟩
  · apply (mem_complex_interior_iff _).mpr
    simpa using hwint
  · simpa [complexFun, Function.comp_def] using (hs t htt).2

/-- The actual inverse-chart change of coordinates is holomorphic near the removed end,
with one length threshold valid for every interior time coordinate. -/
theorem eventually_differentiableAt_transition (a : StripLikeEnd d i)
    (b : StripLikeEnd e i) (f : DiscAutomorphism)
    (hf : ∀ j, f.toFun (d.puncture j) = e.puncture j) :
    ∀ᶠ s : ℝ in endFilter (decide (i = 0)), ∀ t ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℂ (a.transition b f) ((s : ℂ) + (t : ℂ) * Complex.I) := by
  filter_upwards [a.eventually_mem_transitionSource b f hf] with s hs t ht
  exact a.differentiableAt_transition b f (hs t ht)

/-- The actual closed-strip coordinate change is holomorphic near the removed end. -/
theorem eventually_differentiableAt_closedComplexTransition (a : StripLikeEnd d i)
    (b : StripLikeEnd e i) (f : DiscAutomorphism)
    (hf : ∀ j, f.toFun (d.puncture j) = e.puncture j) :
    ∀ᶠ s : ℝ in endFilter (decide (i = 0)), ∀ t ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℂ (a.closedComplexTransition b f)
        ((s : ℂ) + (t : ℂ) * Complex.I) := by
  filter_upwards [a.eventually_mem_transitionSource b f hf] with s hs t ht
  exact a.differentiableAt_closedComplexTransition b f (hs t ht)

/-- The transition is holomorphic wherever the interior end charts overlap. -/
theorem differentiableOn_transition (a : StripLikeEnd d i) (b : StripLikeEnd e i)
    (f : DiscAutomorphism) :
    DifferentiableOn ℂ (a.transition b f) (a.transitionSource b f) := by
  have hb := b.differentiableOn_complexFun.invFunOn isOpen_interior
    (b.injOn_complexFun.mono interior_subset)
  exact hb.comp
    ((f.holomorphic.comp a.differentiableOn_complexFun a.mapsTo_complexFun_interior).mono
      inter_subset_left)
    (fun _ hz ↦ hz.2)

/-- On the overlap, applying the target chart recovers the reparametrized source chart. -/
theorem complexFun_transition (a : StripLikeEnd d i) (b : StripLikeEnd e i)
    (f : DiscAutomorphism) {z : ℂ}
    (hz : f.toFun (a.complexFun z) ∈
      b.complexFun '' interior (complexEndHalfStrip (decide (i = 0)))) :
    b.complexFun (a.transition b f z) = f.toFun (a.complexFun z) :=
  invFunOn_eq hz

end StripLikeEnd

end JainFirst.Floer
