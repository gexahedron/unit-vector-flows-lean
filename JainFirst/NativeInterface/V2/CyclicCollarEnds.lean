module

public import JainFirst.NativeInterface.V2.CyclicCollarFrame
public import JainFirst.NativeInterface.V2.OneNodeInheritedEndConvergence
import all JainFirst.NativeInterface.V2.CyclicCollarFrame
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.StableExtraction3Automorphisms
import all JainFirst.Floer.UnaryStripCharts
import all JainFirst.Floer.V4.Coherence
import Mathlib.Analysis.Real.Pi.Bounds

/-!
Transport a fixed deep half-strip by the genuine three-mark gauge at each
puncture. A singleton limiting cluster preserves this entire three-mark
frame, giving inherited-end convergence without length shifts.
-/

open Complex Filter Function Metric Set TauCeti Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.UnaryStrip

set_option backward.isDefEq.respectTransparency false

private def baseIndex {n : ℕ} (i : Fin (n + 3)) : Fin 2 := if i = 0 then 0 else 1

private theorem baseIndex_output {n : ℕ} (i : Fin (n + 3)) : (baseIndex i = 0) ↔ (i = 0) := by
  by_cases h : i = 0 <;> simp [baseIndex, h]

private def baseGauge (b : Fin 2) : DiscAutomorphism :=
  if b = 0 then DiscAutomorphism.refl else StableExtraction.rotationDisc (-1) (by simp)

private theorem baseGauge_mark (b : Fin 2) : (baseGauge b).toFun (canonicalDomain.puncture b) = 1 := by
  fin_cases b
  · simp [baseGauge, DiscAutomorphism.refl]
  · change (baseGauge 1).toFun (canonicalDomain.puncture 1) = 1
    rw [baseGauge, ite_eq_right (by decide : (1 : Fin 2) ≠ 0), puncture_one]
    change (-1 : ℂ) * (-1) = 1
    ring

private theorem inverseCayley_neg (z : ℂ) :
    inverseCayley (-z) = -(inverseCayley z)⁻¹ := by
  unfold inverseCayley
  rw [show 1 + -z = 1 - z by ring, show 1 - -z = 1 + z by ring, inv_div]
  calc
    _ = (I * (I * (1 - z))) / (I * (1 + z)) := (mul_div_mul_left _ _ I_ne_zero).symm
    _ = _ := by rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_div]

private theorem standardEnd_inverseCayley (b : Fin 2) {q : ℝ × ℝ}
    (hq : q ∈ endHalfStrip (decide (b = 0))) :
    inverseCayley ((canonicalEndChart b).toFun q) = stripExp (q.1 + endOffset b) q.2 := by
  rw [canonicalEndChart_apply, fullStripChart]
  exact inverseCayley_cayley (stripExp_im_nonneg hq.2)

private theorem standardEnd_baseCoordinate (b : Fin 2) {q : ℝ × ℝ}
    (hq : q ∈ endHalfStrip (decide (b = 0))) :
    let z := (baseGauge b).toFun ((canonicalEndChart b).toFun q)
    z ≠ 1 ∧ 4 ≤ ‖inverseCayley z‖ := by
  have h4 : (4 : ℝ) ≤ Real.exp Real.pi := by linarith [Real.pi_gt_three, Real.add_one_le_exp Real.pi]
  fin_cases b
  · have hq' : q ∈ endHalfStrip true := hq
    have hz := mem_canonicalSurface.mp ((canonicalEndChart 0).mapsTo_surface hq)
    change (baseGauge 0).toFun ((canonicalEndChart 0).toFun q) ≠ 1 ∧
      4 ≤ ‖inverseCayley ((baseGauge 0).toFun ((canonicalEndChart 0).toFun q))‖
    rw [baseGauge, ite_eq_left (rfl : (0 : Fin 2) = 0)]
    change (canonicalEndChart 0).toFun q ≠ 1 ∧ 4 ≤ ‖inverseCayley ((canonicalEndChart 0).toFun q)‖
    refine ⟨hz.2.1, h4.trans ?_⟩
    rw [standardEnd_inverseCayley 0 hq, norm_stripExp, endOffset, ite_eq_left (rfl : (0 : Fin 2) = 0)]
    exact Real.exp_le_exp.mpr (by nlinarith only [Real.pi_pos, hq'.1,
      mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hq'.1])
  · have hq' : q ∈ endHalfStrip false := hq
    have hz := mem_canonicalSurface.mp ((canonicalEndChart 1).mapsTo_surface hq)
    change (baseGauge 1).toFun ((canonicalEndChart 1).toFun q) ≠ 1 ∧
      4 ≤ ‖inverseCayley ((baseGauge 1).toFun ((canonicalEndChart 1).toFun q))‖
    rw [baseGauge, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    change (-1) * (canonicalEndChart 1).toFun q ≠ 1 ∧
      4 ≤ ‖inverseCayley ((-1) * (canonicalEndChart 1).toFun q)‖
    rw [neg_one_mul, inverseCayley_neg, norm_neg, norm_inv, standardEnd_inverseCayley 1 hq,
      norm_stripExp, ← Real.exp_neg, endOffset, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    refine ⟨fun he ↦ hz.2.2 (neg_eq_iff_eq_neg.mp he), h4.trans (Real.exp_le_exp.mpr ?_)⟩
    nlinarith only [Real.pi_pos, hq'.1, mul_nonneg Real.pi_pos.le hq'.1]

private def endGauge {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3)) : DiscAutomorphism :=
  (baseGauge (baseIndex i)).trans (cyclicCollarGauge d i).symm

private theorem endGauge_mark {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3)) :
    (endGauge d i).toFun (canonicalDomain.puncture (baseIndex i)) = d.puncture i := by
  change (cyclicCollarGauge d i).invFun ((baseGauge (baseIndex i)).toFun _) = _
  rw [baseGauge_mark]
  exact cyclicCollarGauge_inv_marks d i 0

private theorem endGauge_mapsTo_collar {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3)) :
    MapsTo ((endGauge d i).toFun ∘ (canonicalEndChart (baseIndex i)).toFun)
      (endHalfStrip (decide (baseIndex i = 0))) (cyclicCollarRegion d i) := by
  intro q hq
  let G := cyclicCollarGauge d i
  let w := (baseGauge (baseIndex i)).toFun ((canonicalEndChart (baseIndex i)).toFun q)
  have hw : w ∈ closedDisc := (baseGauge (baseIndex i)).mapsTo_closed
    ((canonicalEndChart (baseIndex i)).mapsTo_surface hq).1
  have hW : w ≠ 1 ∧ 4 ≤ ‖inverseCayley w‖ := standardEnd_baseCoordinate (baseIndex i) hq
  have hz : G.invFun w ∈ closedDisc := G.mapsTo_closed_inv hw
  have hzi : G.invFun w ≠ d.puncture i := by
    intro he
    have hmark : G.toFun (d.puncture i) = 1 := cyclicCollarGauge_marks d i 0
    exact hW.1 ((G.inverse.2 hw).symm.trans ((congrArg G.toFun he).trans hmark))
  refine ⟨hz, hzi, ?_⟩
  have he := cyclicCollarGauge_coordinate d i hz hzi
  change inverseCayley (G.toFun (G.invFun w)) = cyclicCollarCoordinate d i (G.invFun w) at he
  rw [G.inverse.2 hw] at he
  change 4 ≤ ‖cyclicCollarCoordinate d i (G.invFun w)‖
  rw [← he]
  exact hW.2

/-- The genuine inherited-end candidate at each stable marked point. -/
def cyclicEndChart {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3)) : StripLikeEnd d i :=
  (canonicalEndChart (baseIndex i)).transportMarked (endGauge d i) (endGauge_mark d i)
    (baseIndex_output i) (fun _ hq ↦ cyclicCollarRegion_subset_surface d i (endGauge_mapsTo_collar d i hq))

private theorem cyclicEndChart_apply {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3))
    (q : ℝ × ℝ) :
    (cyclicEndChart d i).toFun q = (cyclicCollarGauge d i).invFun
      ((baseGauge (baseIndex i)).toFun ((canonicalEndChart (baseIndex i)).toFun q)) := by
  rw [cyclicEndChart, StripLikeEnd.transportMarked_apply]
  rfl

theorem cyclicEndChart_mapsTo_collar {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3)) :
    MapsTo (cyclicEndChart d i).toFun (endHalfStrip (decide (i = 0))) (cyclicCollarRegion d i) := by
  intro q hq
  rw [cyclicEndChart_apply]
  exact endGauge_mapsTo_collar d i ((decide_eq_decide.mpr (baseIndex_output i)).symm ▸ hq)

theorem cyclicEndChart_separated {n : ℕ} (d : PolygonDomain (n + 2)) :
    Pairwise fun i j ↦
      Disjoint ((cyclicEndChart d i).toFun '' endHalfStrip (decide (i = 0)))
        ((cyclicEndChart d j).toFun '' endHalfStrip (decide (j = 0))) := by
  intro i j hij
  exact (cyclicCollarRegion_separated d hij).mono (cyclicEndChart_mapsTo_collar d i).image_subset
    (cyclicEndChart_mapsTo_collar d j).image_subset

/-- The actual inherited charts converge in every derivative, including on
the strip edges, at every singleton stable cluster of the same end type. -/
theorem cyclicEndChart_tendsto {O : Type} {n m : ℕ}
    (X : Fin (n + 3) → O) (Y : Fin (m + 3) → O)
    (ds : ℕ → PolygonDomain (n + 2)) (d : PolygonDomain (m + 2))
    (φ : ℕ → DiscAutomorphism) (π : Fin (n + 3) → Fin (m + 3))
    (hφ : V4.ComponentLimit X Y ds d φ π) {i : Fin (n + 3)}
    (hSingle : ∀ j, π j = π i → j = i) (hout : (i = 0) ↔ (π i = 0))
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKS : K ⊆ endHalfStrip (decide (i = 0))) (r : ℕ) :
    TendstoUniformlyOn
      (fun k ↦ iteratedFDerivWithin ℝ r ((φ k).invFun ∘ (cyclicEndChart (ds k) i).toFun)
        (endHalfStrip (decide (i = 0))))
      (iteratedFDerivWithin ℝ r (cyclicEndChart d (π i)).toFun (endHalfStrip (decide (i = 0)))) atTop K := by
  let G := cyclicCollarGauge d (π i)
  let Gs (k : ℕ) := cyclicCollarGauge (ds k) i
  let f (k : ℕ) := G.trans ((Gs k).symm.trans (φ k).symm)
  let p (a : Fin 3) := d.puncture (cyclicCollarFrameIndex (π i) a)
  let x (_ : ℕ) := p
  let y (k : ℕ) (a : Fin 3) := (φ k).invFun ((ds k).puncture (cyclicCollarFrameIndex i a))
  have hind (a : Fin 3) : π (cyclicCollarFrameIndex i a) = cyclicCollarFrameIndex (π i) a := by
    have h := componentLimit_cyclicNeighbours_of_singleton X Y ds d φ π hφ hSingle
    fin_cases a
    · rfl
    · exact h.1
    · exact h.2
  have hy (a : Fin 3) : Tendsto (fun k ↦ y k a) atTop (𝓝 (p a)) := by
    simpa only [y, p, hind] using hφ.2.2.1 (cyclicCollarFrameIndex i a)
  have hmatch (k : ℕ) (a : Fin 3) : (f k).toFun (x k a) = y k a := by
    change (φ k).invFun ((cyclicCollarGauge (ds k) i).invFun
      ((cyclicCollarGauge d (π i)).toFun (d.puncture (cyclicCollarFrameIndex (π i) a)))) = _
    rw [cyclicCollarGauge_marks, cyclicCollarGauge_inv_marks]
  have hbase : baseIndex i = baseIndex (π i) := by
    unfold baseIndex
    by_cases hi : i = 0
    · rw [ite_eq_left hi, ite_eq_left (hout.mp hi)]
    · have ha : π i ≠ 0 := fun h ↦ hi (hout.mpr h)
      rw [ite_eq_right hi, ite_eq_right ha]
  let S := endHalfStrip (decide (i = 0))
  have hS : endHalfStrip (decide (π i = 0)) = S := congrArg endHalfStrip (decide_eq_decide.mpr hout.symm)
  let A := cyclicEndChart d (π i)
  have he (k : ℕ) : EqOn ((f k).toFun ∘ A.toFun) ((φ k).invFun ∘ (cyclicEndChart (ds k) i).toFun) S := by
    intro q hq
    have hq' : q ∈ endHalfStrip (decide (baseIndex (π i) = 0)) :=
      (decide_eq_decide.mpr (baseIndex_output (π i))).symm ▸ hS.symm ▸ hq
    have hw := (baseGauge (baseIndex (π i))).mapsTo_closed
      ((canonicalEndChart (baseIndex (π i))).mapsTo_surface hq').1
    simp only [comp_apply, A, cyclicEndChart_apply, f, DiscAutomorphism.trans, DiscAutomorphism.symm]
    rw [G.inverse.2 hw, hbase]
  have ht := V4.discAutomorphism_tendsto_end_jets_of_three_matches f x y p
    ((V4.polygonDomain_puncture_injective d).comp (cyclicCollarFrameIndex_injective (π i)))
    (fun _ ↦ tendsto_const_nhds) hy
    (fun _ _ ↦ sphere_subset_closedBall (d.puncture_mem_discBoundary _)) hmatch
    A K hK (hS.symm ▸ hKS) r
  rw [hS] at ht
  exact ht.congr (Eventually.of_forall fun k q hq ↦ iteratedFDerivWithin_congr (he k) (hKS hq) r)

end JainFirst.NativeInterface.V2
