module

public import JainFirst.Floer.Cards.ClassInvariant3Asymptotics
public import JainFirst.Floer.Cards.ClassInvariant3Collars
import all JainFirst.Floer.Cards.ClassInvariant3Transitions
import all JainFirst.Floer.Cards.ClassInvariant3Log
import all JainFirst.Floer.Cards.ClassInvariant3Germ
import all JainFirst.Floer.Cards.ClassInvariant3Collars
import all JainFirst.Floer.Cards.ClassInvariantEnds
import all JainFirst.Floer.Cards.ClassInvariantExtension
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Reparametrized end collars

The time asymptotics of the actual transition and uniform convergence of the target end
give a continuous collar for the reparametrized map. The added edge has the same normalized
parameter as the source collar, at both input and output ends.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

namespace StripLikeEnd

variable {n : ℕ} {d e : PolygonDomain n} {i : Fin (n + 1)}

private theorem positivePoint_eq_complexFun (a : StripLikeEnd d i)
    (s : ℝ) (t : ChordInterval) :
    a.positivePoint s t =
      a.complexFun (stripRectification (decide (i = 0)) (stripPoint s t)) := by
  rw [stripRectification_stripPoint]
  simp [positivePoint, complexFun, stripPoint]

private theorem eventually_rectifiedTransition_spec (a : StripLikeEnd d i)
    (b : StripLikeEnd e i) (f : DiscAutomorphism)
    (hf : ∀ j, f.toFun (d.puncture j) = e.puncture j) :
    ∀ᶠ s in atTop, ∀ t : ChordInterval,
      0 ≤ (a.rectifiedTransition b f (stripPoint s t)).re ∧
      (a.rectifiedTransition b f (stripPoint s t)).im ∈ Icc (0 : ℝ) 1 ∧
      b.positivePoint (a.rectifiedTransition b f (stripPoint s t)).re
        (chordParameter (a.rectifiedTransition b f (stripPoint s t)).im) =
          f.toFun (a.positivePoint s t) := by
  let out := decide (i = 0)
  have hs := eventually_rectified_length out (a.eventually_closedTransition_spec b f hf)
  obtain ⟨R, _, _, hb, _⟩ := a.rectified_tail b f hf
  filter_upwards [hs, a.rectified_escape b f hf 0, eventually_ge_atTop R]
    with s hs hesc hR t
  let z := stripPoint s (t : ℝ)
  let g := a.rectifiedTransition b f z
  have hband : g.im ∈ Icc (0 : ℝ) 1 :=
    hb z (by simpa [z, stripPoint] using hR) (by simp [z, stripPoint])
  have hw := hs _ (rectified_time_mem out t.property)
  have hmem : f.toFun (a.complexFun (stripRectification out z)) ∈
      b.toFun '' endHalfStrip out := by
    refine ⟨_, hw.1, ?_⟩
    change b.toFun _ = f.toFun (a.toFun _)
    simp only [rectification_re, rectification_im, z, stripPoint, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, mul_one, zero_add]
    exact hw.2
  have hraw : b.complexFun (a.closedComplexTransition b f (stripRectification out z)) =
      f.toFun (a.complexFun (stripRectification out z)) := by
    simpa [complexFun, closedComplexTransition, closedTransition, out,
      Complex.equivRealProdCLM_symm_apply]
      using invFunOn_eq hmem
  refine ⟨(hesc _ t.property).le, hband, ?_⟩
  change b.positivePoint g.re (chordParameter g.im) = f.toFun (a.positivePoint s t)
  have hparam : chordParameter g.im = ⟨g.im, hband⟩ :=
    projIcc_of_mem zero_le_one hband
  rw [hparam]
  rw [positivePoint_eq_complexFun, positivePoint_eq_complexFun]
  simp only [stripPoint_re_im]
  change b.complexFun (stripRectification out g) =
    f.toFun (a.complexFun (stripRectification out z))
  change b.complexFun (stripRectification out (stripRectification out
    (a.closedComplexTransition b f (stripRectification out z)))) = _
  rw [stripRectification_involutive]
  exact hraw

end StripLikeEnd

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d e : PolygonDomain n}
  {D : PolygonData d form} {D' : PolygonData e form}

namespace PolygonExpansion

/-- The reparametrized map along a positive end of the source expansion. -/
def reparametrizedEndMap (_P : PolygonExpansion D) (Q : PolygonExpansion D')
    (f : DiscAutomorphism) (hf : ∀ j, f.toFun (d.puncture j) = e.puncture j)
    (i : Fin (n + 1)) (s : ℝ) (t : ChordInterval) : closedDisc := by
  classical
  exact if h : (D.endChart i).positivePoint s t ∈ d.surface then
      Q.embed (f.surfaceHomeomorph hf ⟨_, h⟩)
    else Q.endBoundary i t

private theorem reparametrizedEndMap_eq (P : PolygonExpansion D) (Q : PolygonExpansion D')
    (f : DiscAutomorphism) (hf : ∀ j, f.toFun (d.puncture j) = e.puncture j)
    (i : Fin (n + 1)) {s : ℝ} (hs : 0 ≤ s) (t : ChordInterval) :
    P.reparametrizedEndMap Q f hf i s t = Q.embed (f.surfaceHomeomorph hf
      ⟨(D.endChart i).positivePoint s t, (D.endChart i).positivePoint_mem_surface hs t⟩) := by
  simp only [reparametrizedEndMap,
    dite_eq_left ((D.endChart i).positivePoint_mem_surface hs t)]

private theorem continuousOn_reparametrizedEndMap (P : PolygonExpansion D)
    (Q : PolygonExpansion D') (f : DiscAutomorphism)
    (hf : ∀ j, f.toFun (d.puncture j) = e.puncture j) (i : Fin (n + 1)) :
    ContinuousOn (fun p : ℝ × ChordInterval ↦ P.reparametrizedEndMap Q f hf i p.1 p.2)
      (Ici 0 ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let v : (Ici (0 : ℝ) ×ˢ (univ : Set ChordInterval)) → d.surface :=
    fun p ↦ ⟨(D.endChart i).positivePoint p.val.1 p.val.2,
      (D.endChart i).positivePoint_mem_surface p.property.1 p.val.2⟩
  have hv : Continuous v :=
    ((D.endChart i).continuousOn_positivePoint.comp_continuous
      continuous_subtype_val (fun p ↦ p.property)).subtype_mk _
  have heq : (fun p : (Ici (0 : ℝ) ×ˢ (univ : Set ChordInterval)) ↦
      P.reparametrizedEndMap Q f hf i p.val.1 p.val.2) =
        Q.embed ∘ f.surfaceHomeomorph hf ∘ v := by
    funext p
    exact P.reparametrizedEndMap_eq Q f hf i p.property.1 p.val.2
  change Continuous (fun p : (Ici (0 : ℝ) ×ˢ (univ : Set ChordInterval)) ↦
    P.reparametrizedEndMap Q f hf i p.val.1 p.val.2)
  rw [heq]
  exact Q.embed.continuous.comp ((f.surfaceHomeomorph hf).continuous.comp hv)

/-- A reparametrized end approaches the target interval with the same normalized parameter,
uniformly on the entire closed interval. -/
theorem tendstoUniformlyOn_reparametrizedEndMap (P : PolygonExpansion D)
    (Q : PolygonExpansion D') (f : DiscAutomorphism)
    (hf : ∀ j, f.toFun (d.puncture j) = e.puncture j) (i : Fin (n + 1)) :
    TendstoUniformlyOn (P.reparametrizedEndMap Q f hf i) (Q.endBoundary i) atTop univ := by
  let a := D.endChart i
  let b := D'.endChart i
  obtain ⟨_, _, ht⟩ := a.exists_tendstoUniformlyOn_rectifiedTransition b f hf
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (Q.endBoundary i).continuous)
      (ε / 2) (half_pos hε)
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp (Q.tendstoUniformlyOn_positiveEndMap i)
      (ε / 2) (half_pos hε))
  filter_upwards [a.eventually_rectifiedTransition_spec b f hf,
    a.rectified_escape b f hf R, Metric.tendstoUniformlyOn_iff.mp ht δ hδ,
    eventually_ge_atTop (0 : ℝ)] with s hspec hlen htime hs t _
  let g := a.rectifiedTransition b f (stripPoint s t)
  let u := chordParameter g.im
  have hu : (u : ℝ) = g.im := by
    exact congrArg Subtype.val (show chordParameter g.im = ⟨g.im, (hspec t).2.1⟩ from
      projIcc_of_mem zero_le_one (hspec t).2.1)
  have heq : P.reparametrizedEndMap Q f hf i s t = Q.positiveEndMap i g.re u := by
    rw [P.reparametrizedEndMap_eq Q f hf i hs t,
      Q.positiveEndMap_eq i (hspec t).1 u]
    congr 1
    apply Subtype.ext
    exact (hspec t).2.2.symm
  have hud : dist t u < δ := by
    simpa [Subtype.dist_eq, Real.dist_eq, hu, abs_sub_comm, g] using htime t t.property
  have h₁ := huc hud
  have h₂ := hR g.re (hlen t t.property).le u (mem_univ _)
  rw [heq]
  exact (dist_triangle _ (Q.endBoundary i u) _).trans_lt
    (by linarith [h₁, h₂])

/-- The continuous closed end collar of the reparametrized source map. -/
def reparametrizedEndCollar (P : PolygonExpansion D) (Q : PolygonExpansion D')
    (f : DiscAutomorphism) (hf : ∀ j, f.toFun (d.puncture j) = e.puncture j)
    (i : Fin (n + 1)) : C(ChordInterval × ChordInterval, closedDisc) :=
  ⟨attachUniformEnd (P.reparametrizedEndMap Q f hf i) (Q.endBoundary i),
    continuous_attachUniformEnd (P.continuousOn_reparametrizedEndMap Q f hf i)
      (P.tendstoUniformlyOn_reparametrizedEndMap Q f hf i)⟩

/-- The added edge of the reparametrized collar is affine with the original normalized
parameter, including both endpoints. -/
@[simp] theorem reparametrizedEndCollar_zero (P : PolygonExpansion D) (Q : PolygonExpansion D')
    (f : DiscAutomorphism) (hf : ∀ j, f.toFun (d.puncture j) = e.puncture j)
    (i : Fin (n + 1)) (t : ChordInterval) :
    P.reparametrizedEndCollar Q f hf i (0, t) = Q.endBoundary i t := by
  simp [reparametrizedEndCollar, attachUniformEnd]

/-- Off the added edge, the reparametrized collar is the actual marked change of source. -/
theorem reparametrizedEndCollar_of_ne (P : PolygonExpansion D) (Q : PolygonExpansion D')
    (f : DiscAutomorphism) (hf : ∀ j, f.toFun (d.puncture j) = e.puncture j)
    (i : Fin (n + 1)) {x : ChordInterval} (hx : x ≠ 0) (t : ChordInterval) :
    P.reparametrizedEndCollar Q f hf i (x, t) = Q.embed (f.surfaceHomeomorph hf
      ⟨(D.endChart i).positivePoint (-Real.log (x : ℝ)) t,
        (D.endChart i).positivePoint_mem_surface
          (neg_nonneg.mpr (Real.log_nonpos x.property.1 x.property.2)) t⟩) := by
  simp only [reparametrizedEndCollar, ContinuousMap.coe_mk, attachUniformEnd, hx, ↓reduceIte]
  exact P.reparametrizedEndMap_eq Q f hf i
    (neg_nonneg.mpr (Real.log_nonpos x.property.1 x.property.2)) t

end PolygonExpansion

end JainFirst.Floer
