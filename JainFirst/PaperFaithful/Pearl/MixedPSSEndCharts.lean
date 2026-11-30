module

public import JainFirst.Floer.StableEndPerturbations
public import JainFirst.Floer.V4.PolygonCharts.HalfStripReflection
import all JainFirst.Floer.Cards.ClassInvariantEnds
import all JainFirst.Floer.UnaryStripPerturbations

/-! The actual one-puncture chart, with either physical orientation of
its longitudinal coordinate. The positive chart is a holomorphic half-turn
of the original negative chart. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set
open scoped ContDiff Topology

namespace JainFirst.PaperFaithful.Pearl

open Floer Floer.StableEndHamiltonians

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- The physical mixed end coordinate. As in endHalfStrip, true denotes
the negative end and false the positive end. -/
def mixedPSSEndChart (d : PolygonDomain 0) (out : Bool) : ℝ × ℝ → ℂ :=
  if out then ((stableRadialEnds d).chart 0).toFun
  else ((stableRadialEnds d).chart 0).toFun ∘ V4.halfStripReflection

@[simp] theorem mixedPSSEndChart_negative (d : PolygonDomain 0) :
    mixedPSSEndChart d true = ((stableRadialEnds d).chart 0).toFun := rfl

@[simp] theorem mixedPSSEndChart_positive (d : PolygonDomain 0) :
    mixedPSSEndChart d false =
      ((stableRadialEnds d).chart 0).toFun ∘ V4.halfStripReflection := rfl

private theorem halfTurn_mapsTo_negative :
    MapsTo V4.halfStripReflection (endHalfStrip false) (endHalfStrip true) := by
  rintro ⟨s,t⟩ hp
  rw [V4.halfStripReflection_apply]
  exact ⟨neg_nonpos.mpr hp.1,V4.halfStripReflection_time_mem hp.2⟩

private theorem halfTurn_mapsTo_positive :
    MapsTo V4.halfStripReflection (endHalfStrip true) (endHalfStrip false) := by
  rintro ⟨s,t⟩ hp
  rw [V4.halfStripReflection_apply]
  exact ⟨neg_nonneg.mpr hp.1,V4.halfStripReflection_time_mem hp.2⟩

private theorem halfTurn_mapsTo_interior_negative :
    MapsTo V4.halfStripReflection (interior (endHalfStrip false)) (interior (endHalfStrip true)) := by
  rintro ⟨s,t⟩ hp
  obtain ⟨hs,ht⟩ := (mem_interior_endHalfStrip_iff false _).mp hp
  rw [V4.halfStripReflection_apply,mem_interior_endHalfStrip_iff]
  exact ⟨neg_lt_zero.mpr hs,V4.halfStripReflection_time_mem_interior ht⟩

theorem mixedPSSEndChart_smooth (d : PolygonDomain 0) (out : Bool) :
    ContDiffOn ℝ ∞ (mixedPSSEndChart d out) (endHalfStrip out) := by
  cases out
  · exact ((stableRadialEnds d).chart 0).smooth.comp
      V4.halfStripReflection_contDiff.contDiffOn halfTurn_mapsTo_negative
  · exact ((stableRadialEnds d).chart 0).smooth

theorem mixedPSSEndChart_injOn (d : PolygonDomain 0) (out : Bool) :
    InjOn (mixedPSSEndChart d out) (endHalfStrip out) := by
  cases out
  · intro p hp q hq hpq
    exact V4.halfStripReflection_involutive.injective (((stableRadialEnds d).chart 0).inj
      (halfTurn_mapsTo_negative hp) (halfTurn_mapsTo_negative hq) hpq)
  · exact ((stableRadialEnds d).chart 0).inj

theorem mixedPSSEndChart_mapsTo_surface (d : PolygonDomain 0) (out : Bool) :
    MapsTo (mixedPSSEndChart d out) (endHalfStrip out) d.surface := by
  cases out
  · exact ((stableRadialEnds d).chart 0).mapsTo_surface.comp halfTurn_mapsTo_negative
  · exact ((stableRadialEnds d).chart 0).mapsTo_surface

theorem mixedPSSEndChart_mapsTo_interior (d : PolygonDomain 0) (out : Bool) :
    MapsTo (mixedPSSEndChart d out) (interior (endHalfStrip out)) openDisc := by
  cases out
  · intro p hp
    exact ((stableRadialEnds d).chart 0).mapsTo_interior _ (halfTurn_mapsTo_interior_negative hp)
  · exact ((stableRadialEnds d).chart 0).mapsTo_interior

theorem mixedPSSEndChart_boundary (d : PolygonDomain 0) (out : Bool)
    {p : ℝ × ℝ} (hp : p ∈ endHalfStrip out) (ht : p.2 = 0 ∨ p.2 = 1) :
    mixedPSSEndChart d out p ∈ discBoundary := by
  cases out
  · apply ((stableRadialEnds d).chart 0).boundary _ (halfTurn_mapsTo_negative hp)
    rcases p with ⟨s,t⟩
    rw [V4.halfStripReflection_apply]
    rcases ht with rfl | rfl
    · exact Or.inr (sub_zero 1)
    · exact Or.inl (sub_self 1)
  · exact ((stableRadialEnds d).chart 0).boundary p hp ht

/-- The actual within derivative on the entire closed positive half-strip,
including its three edges, is the negative input to the negative chart derivative. -/
theorem mixedPSSEndChart_fderivWithin_positive (d : PolygonDomain 0)
    {p : ℝ × ℝ} (hp : p ∈ endHalfStrip false) (v : ℝ × ℝ) :
    fderivWithin ℝ (mixedPSSEndChart d false) (endHalfStrip false) p v =
      fderivWithin ℝ (mixedPSSEndChart d true) (endHalfStrip true) (V4.halfStripReflection p) (-v) := by
  have h := (((mixedPSSEndChart_smooth d true) _ (halfTurn_mapsTo_negative hp)).differentiableWithinAt
    (by simp)).hasFDerivWithinAt
  have hcomp := h.comp p (V4.halfStripReflection_hasFDerivAt p).hasFDerivWithinAt halfTurn_mapsTo_negative
  exact DFunLike.congr_fun
    (hcomp.fderivWithin (UnaryStrip.uniqueDiffOn_endHalfStrip false p hp)) v

theorem mixedPSSEndChart_conformal (d : PolygonDomain 0) (out : Bool)
    {p : ℝ × ℝ} (hp : p ∈ interior (endHalfStrip out)) :
    fderiv ℝ (mixedPSSEndChart d out) p (0,1) =
      Complex.I * fderiv ℝ (mixedPSSEndChart d out) p (1,0) := by
  cases out
  · have hR := halfTurn_mapsTo_interior_negative hp
    rw [← fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hp)]
    rw [mixedPSSEndChart_fderivWithin_positive d (interior_subset hp),
      mixedPSSEndChart_fderivWithin_positive d (interior_subset hp)]
    rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hR)]
    simp only [map_neg,mul_neg]
    exact congrArg Neg.neg (((stableRadialEnds d).chart 0).conformal _ hR)
  · exact ((stableRadialEnds d).chart 0).conformal p hp

theorem mixedPSSEndChart_tendsTo_puncture (d : PolygonDomain 0) (out : Bool) :
    TendstoUniformlyOn (fun s t ↦ mixedPSSEndChart d out (s,t)) (fun _ ↦ d.puncture 0)
      (endFilter out) (Icc (0 : ℝ) 1) := by
  have hneg : TendstoUniformlyOn (fun s t ↦ mixedPSSEndChart d true (s,t))
      (fun _ ↦ d.puncture 0) atBot (Icc (0 : ℝ) 1) :=
    ((stableRadialEnds d).chart 0).tendsTo_puncture
  cases out
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have h := Metric.tendstoUniformlyOn_iff.mp hneg ε hε
    have hturn : Tendsto (fun s : ℝ ↦ -s) atTop atBot := tendsto_neg_atTop_atBot
    exact (hturn.eventually h).mono fun s hs t ht ↦ by
      simpa only [mixedPSSEndChart_positive,mixedPSSEndChart_negative,Function.comp_apply,
        V4.halfStripReflection_apply] using hs (1-t) (V4.halfStripReflection_time_mem ht)
  · exact hneg

theorem mixedPSSEndChart_image (d : PolygonDomain 0) (out : Bool) :
    mixedPSSEndChart d out '' endHalfStrip out =
      mixedPSSEndChart d true '' endHalfStrip true := by
  cases out
  · ext z
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨V4.halfStripReflection p,halfTurn_mapsTo_negative hp,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      refine ⟨V4.halfStripReflection p,halfTurn_mapsTo_positive hp,?_⟩
      simp only [mixedPSSEndChart_positive,mixedPSSEndChart_negative,Function.comp_apply,
        V4.halfStripReflection_involutive p]
  · rfl

theorem mixedPSSEndChart_neighborhood (d : PolygonDomain 0) (out : Bool) :
    mixedPSSEndChart d out '' endHalfStrip out ∈ 𝓝[d.surface] (d.puncture 0) := by
  rw [mixedPSSEndChart_image]
  exact ((stableRadialEnds d).chart 0).neighborhood

end JainFirst.PaperFaithful.Pearl
