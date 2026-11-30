module

public import JainFirst.NativeInterface.PolygonSourceFrame
public import JainFirst.NativeInterface.V2.PolygonCompactEndCore
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import all JainFirst.Floer.Cards.ClassInvariantEnds

/-! Bounded cylindrical features on the genuine polygon source. The
derivative coordinates are exactly the native first and second directions. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff Manifold Topology

namespace JainFirst.NativeInterface

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} (d : Domain n) (S : SobolevData)

/-- Finite features and their true two cylindrical first derivatives. -/
def polygonFeatureFirstJet (f : ℂ → Z) (w : ℂ) : Z × (Z × Z) :=
  (f w, fderivWithin ℝ f d.surface w (S.first w), fderivWithin ℝ f d.surface w (S.second w))

variable {d S}

theorem continuousOn_polygonFeatureFirstJet (hS : S.Valid d) {f : ℂ → Z}
    (hf : ContDiffOn ℝ 1 f d.surface) :
    ContinuousOn (polygonFeatureFirstJet d S f) d.surface := by
  have hd := hf.continuousOn_fderivWithin d.uniqueDiffOn_surface le_rfl
  exact hf.continuousOn.prodMk ((hd.clm_apply hS.1.continuousOn).prodMk
    (hd.clm_apply hS.2.1.continuousOn))

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

theorem polygonFeatureFirstJet_end (Q : Perturbation (form := form) d)
    {δ : ℝ} (hC : CylindricalOnEnds Q S δ) (i : Fin (n + 1)) {f : ℂ → Z}
    (hf : DifferentiableOn ℝ f d.surface) {q : ℝ × ℝ}
    (hq : q ∈ interior (endHalfStrip (decide (i = 0)))) :
    polygonFeatureFirstJet d S f ((Q.endChart i).toFun q) =
      ((f ∘ (Q.endChart i).toFun) q,
        fderiv ℝ (f ∘ (Q.endChart i).toFun) q (1, 0),
        fderiv ℝ (f ∘ (Q.endChart i).toFun) q (0, 1)) := by
  let a := Q.endChart i
  have ha := (a.smooth.differentiableOn (by simp)).differentiableAt
    (mem_interior_iff_mem_nhds.1 hq)
  have haD := a.mapsTo_interior q hq
  have hqD : d.surface ∈ 𝓝 (a.toFun q) :=
    mem_of_superset (isOpen_ball.mem_nhds haD) (DiscBoundaryExpansion.openDisc_subset_surface d)
  have hp := (hf.differentiableAt hqD).hasFDerivAt.comp q ha.hasFDerivAt
  obtain ⟨h₁, h₂, _, _⟩ := hC i q hq
  change (f (a.toFun q), fderivWithin ℝ f d.surface (a.toFun q) (S.first (a.toFun q)),
      fderivWithin ℝ f d.surface (a.toFun q) (S.second (a.toFun q))) = _
  rw [fderivWithin_of_mem_nhds hqD, h₁, h₂, hp.fderiv]
  rfl

/-- Actual bounded value and first-jet tail estimates yield the required
bounded continuous polygon background. Only the prescribed end frame is used. -/
theorem exists_polygonFeatureFirstJet_bounded (Q : Perturbation (form := form) d)
    (hS : S.Valid d) {δ : ℝ} (hC : CylindricalOnEnds Q S δ)
    {f : ℂ → Z} (hf : ContDiffOn ℝ 1 f d.surface) {R : ℝ} (hR : 0 ≤ R)
    (hBounds : ∀ i : Fin (n + 1), ∃ C : ℝ, ∀ q : ℝ × ℝ,
      q ∈ interior (endHalfStrip (decide (i = 0))) →
      (if i = 0 then q.1 < -R else R < q.1) →
      ‖((f ∘ (Q.endChart i).toFun) q,
          fderiv ℝ (f ∘ (Q.endChart i).toFun) q (1, 0),
          fderiv ℝ (f ∘ (Q.endChart i).toFun) q (0, 1))‖ ≤ C) :
    ∃ background : d.surface →ᵇ (Z × (Z × Z)),
      ∀ w : d.surface, background w = polygonFeatureFirstJet d S f w.val := by
  obtain ⟨K, hK, hKd, hCover⟩ := V2.exists_compact_core_of_stripEnds d Q.endChart R hR
  have hfj := continuousOn_polygonFeatureFirstJet hS hf
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn (hfj.mono hKd)
  choose C hC₁ using hBounds
  let B := max C₀ (∑ i, max (C i) 0)
  have hb (i : Fin (n + 1)) : C i ≤ B :=
    ((le_max_left _ _).trans (Finset.single_le_sum (fun j _ ↦ le_max_right (C j) 0)
      (Finset.mem_univ i))).trans (le_max_right _ _)
  have hGlobal (w : ℂ) (hw : w ∈ d.surface) : ‖polygonFeatureFirstJet d S f w‖ ≤ B := by
    by_cases hwK : w ∈ K
    · exact (hC₀ w hwK).trans (le_max_left _ _)
    obtain ⟨i, q, hq, hlen, rfl⟩ := hCover w hw hwK
    let a := Q.endChart i
    let g (t : ℝ) := ‖polygonFeatureFirstJet d S f (a.toFun (q.1, t))‖
    have hW : MapsTo (fun t : ℝ ↦ (q.1, t)) (Icc 0 1) (endHalfStrip (decide (i = 0))) :=
      fun _ ht ↦ ⟨hq.1, ht⟩
    have hg : ContinuousOn g (Icc 0 1) :=
      (hfj.comp (a.smooth.continuousOn.comp ((continuous_const.prodMk continuous_id).continuousOn)
        hW) (fun _ ht ↦ a.mapsTo_surface (hW ht))).norm
    have hgt (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : g t ≤ C i := by
      have Hq : (q.1, t) ∈ interior (endHalfStrip (decide (i = 0))) := by
        refine (mem_interior_endHalfStrip_iff _ _).2 ⟨?_, ht⟩
        by_cases hi : i = 0
        · simp [hi] at hlen
          simpa [hi] using hlen.trans_le (neg_nonpos.2 hR)
        · simp [hi] at hlen
          simpa [hi] using hR.trans_lt hlen
      dsimp only [g]
      rw [polygonFeatureFirstJet_end Q hC i (hf.differentiableOn one_ne_zero) Hq]
      exact hC₁ i (q.1, t) Hq hlen
    have hcl : q.2 ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; exact hq.2
    have hle := ContinuousWithinAt.closure_le hcl ((hg q.2 hq.2).mono Ioo_subset_Icc_self)
      continuousWithinAt_const hgt
    exact hle.trans (hb i)
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup
    (fun w : d.surface ↦ polygonFeatureFirstJet d S f w.val) hfj.domRestrict B
    (fun w ↦ hGlobal w w.property), fun _ ↦ rfl⟩

end JainFirst.NativeInterface
