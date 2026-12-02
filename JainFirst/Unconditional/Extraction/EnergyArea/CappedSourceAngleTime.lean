module

public import JainFirst.Unconditional.Extraction.EnergyArea.CappedSourceCollapse
import JainFirst.Floer.V4.RelativeRescaling

/-!
# Smooth angular readout of a source cap

The time readout is smooth across the original puncture because the cutoff
makes it constant there. This yields a smooth real extension of each
endpoint-preserving boundary reparametrization.
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

open Floer JainFirst.Unconditional.Polygon.Index
open NativeInterface.PolygonEndLocalization (signedEndLength)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : PolygonDomain n}
  (D : PolygonData d form) (coord : ∀ i, ClosedEndCoordinates (D.endChart i))
  (L : ℝ) (i : Fin (n + 1))

/-- The real cap time read on the original disc, including the original puncture. -/
@[expose] def sourceRecapReadTime (z : ℂ) : ℝ := by
  classical
  exact if z = d.puncture i then 1 / 2 else
    sourceRecapTime L (signedEndLength i ((coord i).toFun z))
      (sourceEndTime i ((coord i).toFun z))

theorem sourceRecapReadTime_puncture : sourceRecapReadTime D coord L i (d.puncture i) = 1 / 2 := by
  simp [sourceRecapReadTime]

theorem sourceRecapReadTime_of_surface {z : ℂ} (hz : z ∈ d.surface) :
    sourceRecapReadTime D coord L i z =
      sourceRecapTime L (signedEndLength i ((coord i).toFun z))
        (sourceEndTime i ((coord i).toFun z)) := by
  rw [sourceRecapReadTime, ite_eq_right (fun h ↦ hz.2 ⟨i, h.symm⟩)]

theorem sourceRecapReadTime_mem {z : ℂ} (hz : z ∈ d.surface ∨ z = d.puncture i) :
    sourceRecapReadTime D coord L i z ∈ Icc (0 : ℝ) 1 := by
  rcases hz with h | rfl
  · rw [sourceRecapReadTime_of_surface D coord L i h]
    exact sourceRecapTime_mem _ _ (sourceEndTime_mem i ((coord i).mem_closedStrip z h))
  · rw [sourceRecapReadTime_puncture]
    constructor <;> norm_num

theorem sourceRecapReadTime_originalEndCollar (r t : ChordInterval) :
    sourceRecapReadTime D coord L i (originalEndCollar (D.endChart i) (r, t) : ℂ) =
      (sourceRecapCollarTime L r t : ℝ) := by
  by_cases hr : r = 0
  · rw [hr, originalEndCollar_zero, sourceRecapReadTime_puncture, sourceRecapCollarTime_zero]
  · have hq : (r, t).1 ≠ (0 : ChordInterval) := hr
    rw [originalEndCollar_eq_chart (D.endChart i) hq,
      sourceRecapReadTime_of_surface D coord L i
        ((D.endChart i).mapsTo_surface (collarStripPoint_mem i (r,t))),
      (coord i).toFun_chart _ (collarStripPoint_mem i (r,t)),
      signedEndLength_collarStripPoint, sourceEndTime_collarStripPoint,
      sourceRecapCollarTime_of_ne L hr t]

private theorem contDiffAt_sourceRecapReadTime {z : ℂ} (hz : z ∈ d.surface) :
    ContDiffAt ℝ ∞ (sourceRecapReadTime D coord L i) z := by
  have hc := (coord i).smooth z hz
  have hs := (contDiff_signedEndLength_for_recap i).contDiffAt.comp z hc
  have ht := (contDiff_sourceEndTime i).contDiffAt.comp z hc
  have h := (contDiff_sourceRecapTime L).contDiffAt.comp z (hs.prodMk ht)
  apply h.congr_of_eventuallyEq
  have hne : z ≠ d.puncture i := fun h' ↦ hz.2 ⟨i, h'.symm⟩
  have hnear : ∀ᶠ w in 𝓝 z, w ≠ d.puncture i := isOpen_ne.mem_nhds hne
  filter_upwards [hnear] with w hw
  simp only [sourceRecapReadTime, ite_eq_right hw, Function.comp_apply]

/-- On any smooth angular extension avoiding the other marked points,
the reparametrization through the cap is smooth, even at the filled puncture. -/
theorem contDiffOn_sourceRecapReadTime_comp {a : ℝ → ℂ} {W : Set ℝ}
    (hW : IsOpen W) (ha : ContDiffOn ℝ ∞ a W) (hdisc : MapsTo a W closedDisc)
    (havoid : ∀ x ∈ W, ∀ j, j ≠ i → a x ≠ d.puncture j) :
    ContDiffOn ℝ ∞ (sourceRecapReadTime D coord L i ∘ a) W := by
  have hS (x : ℝ) (hx : x ∈ W) (hn : a x ≠ d.puncture i) : a x ∈ d.surface := by
    refine ⟨hdisc hx, ?_⟩
    rintro ⟨j, hj⟩
    by_cases hji : j = i
    · exact hn (hj.symm.trans (congrArg d.puncture hji))
    · exact havoid x hx j hji hj.symm
  intro x hx
  have hw : W ∈ 𝓝 x := hW.mem_nhds hx
  have ha' := (ha x hx).contDiffAt hw
  by_cases hp : a x = d.puncture i
  · have hs : ∀ᶠ z in 𝓝 (a x), z ∈ d.surface → z ∈ sourceDeepCollar D coord (L + 2) i := by
      rw [hp]
      exact eventually_nhdsWithin_iff.mp (sourceDeepCollar_eventually_at_puncture D coord (L + 2) i)
    apply ContDiffAt.contDiffWithinAt (s := W)
    apply (contDiffAt_const (c := (1 / 2 : ℝ))).congr_of_eventuallyEq
    filter_upwards [ha'.continuousAt.eventually hs, hw] with y hy hyW
    by_cases hy' : a y = d.puncture i
    · change sourceRecapReadTime D coord L i (a y) = 1 / 2
      rw [hy', sourceRecapReadTime_puncture]
    · have hyl := hS y hyW hy'
      have hd := (hy hyl).2
      change sourceRecapReadTime D coord L i (a y) = 1 / 2
      rw [sourceRecapReadTime_of_surface D coord L i hyl, sourceRecapTime_eq_midpoint hd.le]
  · exact ((contDiffAt_sourceRecapReadTime D coord L i (hS x hx hp)).comp x ha').contDiffWithinAt

/-- A cap arc with the original seam endpoints reads the expanded chord with an
endpoint-preserving parameter admitting a smooth real extension. -/
theorem recapCollapse_cap_parameter (Q : PolygonExpansion D)
    (f : C(closedDisc, closedDisc)) (p : C(ChordInterval, closedDisc))
    (hCollapse : ∀ r t : ChordInterval, (r : ℝ) ≤ Real.exp (-L) →
      f (originalEndCollar (D.endChart i) (r,t)) = Q.endBoundary i (sourceRecapCollarTime L r t))
    (hCap : ∀ t : ChordInterval, ∃ r s : ChordInterval, (r : ℝ) ≤ Real.exp (-L) ∧
      p t = originalEndCollar (D.endChart i) (r,s))
    {c : ChordInterval} (hc : (c : ℝ) = Real.exp (-L))
    (hStart : p 0 = originalEndCollar (D.endChart i) (c,0))
    (hEnd : p 1 = originalEndCollar (D.endChart i) (c,1))
    (a : ℝ → ℂ) (ha : ContDiff ℝ ∞ a) (hDisc : ∀ x, a x ∈ closedDisc)
    (hAngular : ∀ t : ChordInterval, a t = (p t : ℂ)) :
    ∃ ρ : C(ChordInterval, ChordInterval), ρ 0 = 0 ∧ ρ 1 = 1 ∧
      (∀ t, f (p t) = Q.endBoundary i (ρ t)) ∧
      ∃ (W : Set ℝ), IsOpen W ∧ Icc 0 1 ⊆ W ∧
        ContDiffOn ℝ ∞ (sourceRecapReadTime D coord L i ∘ a) W ∧
        ∀ t : ChordInterval, (sourceRecapReadTime D coord L i ∘ a) t = (ρ t : ℝ) := by
  have hp (t : ChordInterval) : (p t : ℂ) ∈ d.surface ∨ (p t : ℂ) = d.puncture i := by
    obtain ⟨r,s,_,hr⟩ := hCap t
    rw [hr]
    by_cases h : r = 0
    · right
      rw [h, originalEndCollar_zero]
    · left
      have h' : (r,s).1 ≠ (0 : ChordInterval) := h
      rw [originalEndCollar_eq_chart (D.endChart i) h']
      exact (D.endChart i).mapsTo_surface (collarStripPoint_mem i _)
  let W : Set ℝ := {x | ∀ j, j ≠ i → a x ≠ d.puncture j}
  have hW : IsOpen W := by
    apply isOpen_iff_mem_nhds.2
    intro x hx
    have hN (j : Fin (n + 1)) : ∀ᶠ y in 𝓝 x, j ≠ i → a y ≠ d.puncture j := by
      by_cases hj : j = i
      · exact Eventually.of_forall fun _ h ↦ (h hj).elim
      · have hx' : a x ≠ d.puncture j := hx j hj
        have hNear : ∀ᶠ z in 𝓝 (a x), z ≠ d.puncture j := isOpen_ne.mem_nhds hx'
        exact (ha.continuous.continuousAt.eventually hNear).mono fun _ hz _ ↦ hz
    exact eventually_all.2 hN
  have hI : Icc (0 : ℝ) 1 ⊆ W := by
    intro x hx j hj
    rw [hAngular ⟨x,hx⟩]
    rcases hp ⟨x,hx⟩ with hs | he
    · exact fun hz ↦ hs.2 ⟨j,hz.symm⟩
    · exact fun hz ↦ hj (Floer.V4.polygonDomain_puncture_injective d (hz.symm.trans he))
  have hSmooth : ContDiffOn ℝ ∞ (sourceRecapReadTime D coord L i ∘ a) W :=
    contDiffOn_sourceRecapReadTime_comp D coord L i hW ha.contDiffOn
      (fun x _ ↦ hDisc x) (fun _ hx ↦ hx)
  let time (t : ChordInterval) : ℝ := sourceRecapReadTime D coord L i (p t : ℂ)
  have hTime : Continuous time := by
    have h := continuousOn_iff_continuous_domRestrict.mp (hSmooth.continuousOn.mono hI)
    exact h.congr (fun t ↦ congrArg (sourceRecapReadTime D coord L i) (hAngular t))
  let ρ : C(ChordInterval, ChordInterval) :=
    ⟨fun t ↦ ⟨time t, sourceRecapReadTime_mem D coord L i (hp t)⟩, hTime.subtype_mk _⟩
  refine ⟨ρ, ?_, ?_, ?_, W, hW, hI, hSmooth, ?_⟩
  · apply Subtype.ext
    change time 0 = 0
    simp only [time, hStart, sourceRecapReadTime_originalEndCollar,
      sourceRecapCollarTime_eq_time (le_of_eq hc.symm)]
    rfl
  · apply Subtype.ext
    change time 1 = 1
    simp only [time, hEnd, sourceRecapReadTime_originalEndCollar,
      sourceRecapCollarTime_eq_time (le_of_eq hc.symm)]
    rfl
  · intro t
    obtain ⟨r,s,hrs,he⟩ := hCap t
    have he' : ρ t = sourceRecapCollarTime L r s :=
      Subtype.ext (by change time t = _; simp only [time, he, sourceRecapReadTime_originalEndCollar])
    rw [he, hCollapse r s hrs, he']
  · exact fun t ↦ congrArg (sourceRecapReadTime D coord L i) (hAngular t)

end JainFirst.Unconditional.Extraction.EnergyArea
