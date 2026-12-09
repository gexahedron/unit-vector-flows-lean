module

public import JainFirst.Pairwise.CobordismFixedBoundaryInnerSlab

/-! Mid-height crossings persist in each interior time slice of the
actual zero-H strip, independently of any boundary-time collar. -/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphTrace SphereCylinder EdgeCircleLift

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

local notation "Pair" => (UnitSphere × UnitSphere)
local notation "Iₚ" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => (ModelWithCorners.prod 𝓘(ℝ, ℂ) Iₚ)

variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]


local notation "M" => CobordismFixedBoundaryAmbient N
local notation "IM" => ModelWithCorners.prod Iₜ I

/-- At every prescribed time, every value strictly between the
two different incoming asymptotic heights is attained at a finite strip
parameter. No planar confinement premise is needed for this assertion. -/
theorem cobordismFixedBoundary_crossIncoming_heightRange_atTime
    {R : ℝ} (hR : 0 < R)
    (σ : ℝ → ℝ) (P' : Set (Pair × N)) (rest : Set N)
    {form : SmoothTwoForm IM M} (A : StripData form)
    {input output : HamiltonianChord A (cobordismFixedBoundaryLower σ P')
      (cobordismFixedBoundaryUpper hR rest)} (u : Strip A input output)
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (hEnds : (input.val chordStart).1.1.im = 0 ∧
         (output.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im ∨
       (output.val chordStart).1.1.im = 0 ∧
         (input.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im)
    {t y : ℝ} (hy : y ∈ Ioo 0 (8 * R * horizontalTraceRotation.im)) :
    ∃ s : ℝ, (stripMap u.map (s,t)).1.1.im = y := by
  obtain ⟨hy₀,hy₁⟩ := hy
  let w (a : ChordInterval) := (u.map (a, chordParameter t)).1.1.im
  have hw : Continuous w :=
    Complex.continuous_im.comp ((u.map.continuous.comp (continuous_id.prodMk continuous_const)).fst.fst)
  obtain ⟨ho, hi⟩ := cobordismFixedBoundary_actual_end_faces hR σ P' rest A hZero u
  have hIn : w chordFinish = (input.val chordStart).1.1.im :=
    congrArg (fun x : M ↦ x.1.1.im) (hi (chordParameter t))
  have hOut : w chordStart = (output.val chordStart).1.1.im :=
    congrArg (fun x : M ↦ x.1.1.im) (ho (chordParameter t))
  have hmem : (0 : ℝ) ∈ range w ∧ 8 * R * horizontalTraceRotation.im ∈ range w := by
    rcases hEnds with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · exact ⟨⟨chordFinish,hIn.trans h₀⟩,⟨chordStart,hOut.trans h₁⟩⟩
    · exact ⟨⟨chordStart,hOut.trans h₀⟩,⟨chordFinish,hIn.trans h₁⟩⟩
  obtain ⟨a, ha⟩ := (isPreconnected_range hw).Icc_subset hmem.1 hmem.2 (Ioo_subset_Icc_self ⟨hy₀,hy₁⟩)
  have ha₀ : a ≠ chordStart := by
    intro he
    rw [he, hOut] at ha
    rcases hEnds with ⟨_, hh⟩ | ⟨hh, _⟩ <;> rw [hh] at ha <;> linarith [hy₀,hy₁]
  have ha₁ : a ≠ chordFinish := by
    intro he
    rw [he, hIn] at ha
    rcases hEnds with ⟨hh, _⟩ | ⟨_, hh⟩ <;> rw [hh] at ha <;> linarith [hy₀,hy₁]
  have haI : (a : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne a.property.1 (fun h ↦ ha₀ (Subtype.ext h.symm)),
     lt_of_le_of_ne a.property.2 (fun h ↦ ha₁ (Subtype.ext h))⟩
  refine ⟨finiteStripParameter a,?_⟩
  change (u.map (stripParameter (finiteStripParameter a), chordParameter t)).1.1.im = y
  rwa [stripParameter_finiteStripParameter a haI]

/-- A common interior time band remains sufficient for a genuine active
off-graph visit if the original strip has a common absolute real bound.
Only the split relation on the graph itself is used. -/
theorem cobordismFixedBoundary_crossIncoming_offGraph_inTimeBand
    {R : ℝ} (hR : 0 < R)
    (σ : ℝ → ℝ) (P' : Set (Pair × N)) (rest : Set N)
    {form : SmoothTwoForm IM M} (A : StripData form)
    {input output : HamiltonianChord A (cobordismFixedBoundaryLower σ P')
      (cobordismFixedBoundaryUpper hR rest)} (u : Strip A input output)
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (hEnds : (input.val chordStart).1.1.im = 0 ∧
         (output.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im ∨
       (output.val chordStart).1.1.im = 0 ∧
         (input.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im)
    (hJ : let π := cobordismFixedBoundary_planarProjection (N := N) (I := I)
      ∀ (t : ℝ) (x : M), (π x).im = σ (π x).re → ∀ v : TangentSpace IM x,
        mvfderiv IM π x (A.complexStructure.tangentEndomorphism (t,x) v) =
          Complex.I * mvfderiv IM π x v)
    {C a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hReal : ∀ p, |(u.map p).1.1.re| ≤ C) :
    ∃ z ∈ openStrip, z.2 ∈ Ioo a b ∧
      (stripMap u.map z).1.1 ∈ cobordismFixedBoundary_innerTransitionRegion C R ∧
      (stripMap u.map z).1.1.im ≠ σ (stripMap u.map z).1.1.re := by
  let π := cobordismFixedBoundary_planarProjection (N := N) (I := I)
  let O : Set ℂ := Complex.im ⁻¹' Ioo a b
  let f := NativePlanarBarrier.complexStripMap (NativePlanarProjection.projectedMap π u)
  have hf : Continuous f := NativePlanarBarrier.continuous_complexStripMap _
  have hO : IsOpen O := isOpen_Ioo.preimage Complex.continuous_im
  have hc : IsPreconnected O :=
    ((convex_Ioo (𝕜 := ℝ) a b).linear_preimage Complex.imLm).isPreconnected
  let t := (a+b)/2
  have ht : t ∈ Ioo a b := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  let Ht := 8 * R * horizontalTraceRotation.im
  have hH : 0 < Ht := mul_pos (mul_pos (by norm_num) hR) horizontalTraceRotation_im_pos
  obtain ⟨s₁, hs₁⟩ := cobordismFixedBoundary_crossIncoming_heightRange_atTime hR σ P' rest
    A u hZero hEnds (t := t) (y := Ht/3) ⟨by linarith, by change Ht/3 < Ht; linarith⟩
  obtain ⟨s₂, hs₂⟩ := cobordismFixedBoundary_crossIncoming_heightRange_atTime hR σ P' rest
    A u hZero hEnds (t := t) (y := 2*Ht/3) ⟨by linarith, by change 2*Ht/3 < Ht; linarith⟩
  let p₁ : ℂ := ⟨s₁,t⟩
  let p₂ : ℂ := ⟨s₂,t⟩
  have h₁ : (f p₁).im = Ht/3 := hs₁
  have h₂ : (f p₂).im = 2*Ht/3 := hs₂
  have hne : f p₁ ≠ f p₂ := by
    intro he
    have hh := congrArg Complex.im he
    rw [h₁,h₂] at hh
    linarith
  have hVisit : f p₁ ∈ cobordismFixedBoundary_innerTransitionRegion C R := by
    change ((f p₁).re ∈ Ioo (-(C+1)) (C+1) ∧ (f p₁).im ∈ Ioo 0 Ht) ∧
      (f p₁).im ∈ Ioo (Ht/4) (3*Ht/4)
    have hRe : |(f p₁).re| ≤ C := hReal (stripParameter s₁,chordParameter t)
    have hBounds := abs_le.mp hRe
    exact ⟨⟨⟨by linarith [hBounds.1],by linarith [hBounds.2]⟩,
       ⟨by rw [h₁]; linarith,by rw [h₁]; linarith⟩⟩,
      ⟨by rw [h₁]; linarith,by rw [h₁]; linarith⟩⟩
  have hInside (z : ℂ) (hz : z ∈ O) : (z.re,z.im) ∈ openStrip :=
    ⟨ha.trans hz.1,hz.2.trans hb⟩
  have hX (t : ℝ) (x : M) :
      mvfderiv IM π x (form.hamiltonianVectorField (fun y ↦ A.hamiltonian (t,y)) x) = 0 := by
    rw [funext (hZero t), SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, map_zero]
  obtain ⟨z,hz,hzW,hzGraph⟩ :=
    cobordismFixedBoundary_exists_planarVisit_off_heightGraph_of_graphDifferentiable
      hO hc hf.continuousOn (isOpen_cobordismFixedBoundary_innerTransitionRegion C R) σ
      ⟨p₁,ht,hVisit⟩ ⟨p₁,ht,p₂,ht,hne⟩
      (fun z hz hg ↦ NativePlanarProjection.projectedMap_differentiableAt π u (hInside z hz)
        (hJ z.im (stripMap u.map (z.re,z.im)) hg)
        (hX z.im (stripMap u.map (z.re,z.im))))
  exact ⟨(z.re,z.im),hInside z hz,hz,hzW,hzGraph⟩

/-- Strict real confinement for the visit needs no margin in the strip
image estimate: on the real faces the datum is frozen and split. -/
theorem cobordismFixedBoundary_crossIncoming_offGraph_inTimeBand_strictReal
    {R : ℝ} (hR : 0 < R)
    (σ : ℝ → ℝ) (P' : Set (Pair × N)) (rest : Set N)
    {form : SmoothTwoForm IM M} (A : StripData form)
    {input output : HamiltonianChord A (cobordismFixedBoundaryLower σ P')
      (cobordismFixedBoundaryUpper hR rest)} (u : Strip A input output)
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (hEnds : (input.val chordStart).1.1.im = 0 ∧
         (output.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im ∨
       (output.val chordStart).1.1.im = 0 ∧
         (input.val chordStart).1.1.im = 8 * R * horizontalTraceRotation.im)
    {C a b : ℝ} (hC : 0 < C) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hJ : let π := cobordismFixedBoundary_planarProjection (N := N) (I := I)
      ∀ (t : ℝ) (x : M), ((π x).im = σ (π x).re ∨ |(π x).re| = C) → ∀ v : TangentSpace IM x,
        mvfderiv IM π x (A.complexStructure.tangentEndomorphism (t,x) v) =
          Complex.I * mvfderiv IM π x v)
    (hReal : ∀ p, |(u.map p).1.1.re| ≤ C) :
    ∃ z ∈ openStrip, z.2 ∈ Ioo a b ∧
      |(stripMap u.map z).1.1.re| < C ∧
      (stripMap u.map z).1.1.im ∈ Ioo ((8 * R * horizontalTraceRotation.im)/4)
        (3*(8 * R * horizontalTraceRotation.im)/4) ∧
      (stripMap u.map z).1.1.im ≠ σ (stripMap u.map z).1.1.re := by
  let π := cobordismFixedBoundary_planarProjection (N := N) (I := I)
  let O : Set ℂ := Complex.im ⁻¹' Ioo a b
  let f := NativePlanarBarrier.complexStripMap (NativePlanarProjection.projectedMap π u)
  have hf : Continuous f := NativePlanarBarrier.continuous_complexStripMap _
  have hO : IsOpen O := isOpen_Ioo.preimage Complex.continuous_im
  have hc : IsPreconnected O :=
    ((convex_Ioo (𝕜 := ℝ) a b).linear_preimage Complex.imLm).isPreconnected
  let t := (a+b)/2
  have ht : t ∈ Ioo a b := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  let Ht := 8 * R * horizontalTraceRotation.im
  have hH : 0 < Ht := mul_pos (mul_pos (by norm_num) hR) horizontalTraceRotation_im_pos
  obtain ⟨s₁, hs₁⟩ := cobordismFixedBoundary_crossIncoming_heightRange_atTime hR σ P' rest
    A u hZero hEnds (t := t) (y := Ht/3) ⟨by linarith, by change Ht/3 < Ht; linarith⟩
  obtain ⟨s₂, hs₂⟩ := cobordismFixedBoundary_crossIncoming_heightRange_atTime hR σ P' rest
    A u hZero hEnds (t := t) (y := 2*Ht/3) ⟨by linarith, by change 2*Ht/3 < Ht; linarith⟩
  let p₁ : ℂ := ⟨s₁,t⟩
  let p₂ : ℂ := ⟨s₂,t⟩
  have h₁ : (f p₁).im = Ht/3 := hs₁
  have h₂ : (f p₂).im = 2*Ht/3 := hs₂
  have hne : f p₁ ≠ f p₂ := by
    intro he
    have hh := congrArg Complex.im he
    rw [h₁,h₂] at hh
    linarith
  let W : Set ℂ := Complex.im ⁻¹' Ioo (Ht/4) (3*Ht/4)
  have hW : IsOpen W := isOpen_Ioo.preimage Complex.continuous_im
  have hp₁ : f p₁ ∈ W := by
    change (f p₁).im ∈ Ioo (Ht/4) (3*Ht/4)
    rw [h₁]
    exact ⟨by linarith, by linarith⟩
  have hInside (z : ℂ) (hz : z ∈ O) : (z.re,z.im) ∈ openStrip :=
    ⟨ha.trans hz.1,hz.2.trans hb⟩
  have hX (t : ℝ) (x : M) :
      mvfderiv IM π x (form.hamiltonianVectorField (fun y ↦ A.hamiltonian (t,y)) x) = 0 := by
    rw [funext (hZero t), SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, map_zero]
  by_contra hn
  have hOnly (z : ℂ) (hz : z ∈ O) (hzW : f z ∈ W) :
      (f z).im = σ (f z).re ∨ |(f z).re| = C := by
    have hRe : |(f z).re| ≤ C := hReal (stripParameter z.re,chordParameter z.im)
    rcases lt_or_eq_of_le hRe with hlt | he
    · left
      by_contra hh
      exact hn ⟨(z.re,z.im),hInside z hz,hz,hlt,hzW,hh⟩
    · exact Or.inr he
  let V := O ∩ f ⁻¹' W
  have hV : IsOpen V := hO.inter (hW.preimage hf)
  have hd : DifferentiableOn ℂ f V := fun z hz ↦
    (NativePlanarProjection.projectedMap_differentiableAt π u (hInside z hz.1)
     (hJ z.im (stripMap u.map (z.re,z.im)) (hOnly z hz.1 hz.2))
     (hX z.im (stripMap u.map (z.re,z.im)))).differentiableWithinAt
  have him := PlanarBarrier.image_mem_nhds_of_analytic_fiber_on hO hc hf.continuousOn
    (show f p₁ ∈ f '' O from ⟨p₁,ht,rfl⟩) ⟨p₂,ht,hne.symm⟩
    (fun z hz he ↦ hd.analyticAt (hV.mem_nhds ⟨hz, show f z ∈ W by rwa [he]⟩))
  let S : Set ℂ := Complex.re ⁻¹' Ioo (-C) C
  have hS : IsOpen S := isOpen_Ioo.preimage Complex.continuous_re
  have hcl : f p₁ ∈ closure S := by
    change f p₁ ∈ closure (Complex.re ⁻¹' Ioo (-C) C)
    rw [Complex.closure_preimage_re,closure_Ioo (by linarith : -C ≠ C)]
    exact abs_le.mp (hReal (stripParameter s₁,chordParameter t))
  obtain ⟨G,hG,hGo,hGp⟩ := mem_nhds_iff.1 (inter_mem him (hW.mem_nhds hp₁))
  obtain ⟨w,hwG,hwS⟩ := mem_closure_iff.1 hcl G hGo hGp
  apply cobordismFixedBoundary_heightGraph_not_mem_nhds σ w
  refine mem_of_superset ((hGo.inter hS).mem_nhds ⟨hwG,hwS⟩) ?_
  intro v hv
  obtain ⟨z,hz,rfl⟩ := (hG hv.1).1
  have hzRe : |(f z).re| < C := abs_lt.mpr hv.2
  exact (hOnly z hz (hG hv.1).2).resolve_right (ne_of_lt hzRe)

end JainFirst.Pairwise
