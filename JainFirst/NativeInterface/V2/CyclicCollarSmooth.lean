module

public import JainFirst.NativeInterface.V2.CyclicCollarEnds
public import JainFirst.NativeInterface.V2.StableNormalizationSmooth
public import JainFirst.Floer.StableMarkedRigidity
import all JainFirst.NativeInterface.V2.CyclicCollarEnds
import all JainFirst.NativeInterface.V2.CyclicCollarFrame
import all JainFirst.StableExtraction3Automorphisms

/-! Joint smoothness and exact marked equivariance of the cyclic collar end charts. -/

open Complex Function Metric Set TauCeti
open scoped ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.UnaryStrip

set_option backward.isDefEq.respectTransparency false

private def referenceDomain : PolygonDomain 2 :=
  (⟨![-1, 1], by intro i j h; fin_cases i <;> fin_cases j <;> simp_all ⟩ : RealBoundaryMarks 1).domain

private theorem referenceDomain_puncture (j : Fin 3) :
    referenceDomain.puncture j = cyclicCollarReference j := by
  fin_cases j
  · exact RealBoundaryMarks.puncture_zero _
  · exact RealBoundaryMarks.puncture_succ _ (0 : Fin 2)
  · exact RealBoundaryMarks.puncture_succ _ (1 : Fin 2)

private def collarTriangle {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3)) : PolygonDomain 2 := by
  have hn := angleFrom_mem d (cyclicNext_ne i)
  have hp := angleFrom_mem d (cyclicPrev_ne i)
  have hnp := angleFrom_lt d (i := i) (j := cyclicNext i) (k := cyclicPrev i)
    (by rw [cyclicRank_next, cyclicRank_prev]; omega)
  let angles := ![0, angleFrom d i (cyclicNext i), angleFrom d i (cyclicPrev i)]
  refine ⟨angles, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact le_rfl
    · exact hn.1.le
    · exact hp.1.le
  · intro j
    fin_cases j
    · exact Real.two_pi_pos
    · exact hn.2
    · exact hp.2
  · have hn' := hn.1
    have hp' := hp.1
    intro j k h
    fin_cases j <;> fin_cases k <;> simp_all [angles]

private theorem collarTriangle_puncture {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3))
    (j : Fin 3) : (collarTriangle d i).puncture j = (d.puncture i)⁻¹ *
      d.puncture (cyclicCollarFrameIndex i j) := by
  fin_cases j
  · change Complex.exp (0 * I) = (d.puncture i)⁻¹ * d.puncture i
    simp [mark_ne_zero d i]
  · exact (rotate_puncture d i (cyclicNext i)).symm
  · exact (rotate_puncture d i (cyclicPrev i)).symm

private theorem cyclicCollarGauge_inv_eq {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3)) :
    EqOn (cyclicCollarGauge d i).invFun
      (fun z ↦ d.puncture i * (triangleGauge referenceDomain (collarTriangle d i)).toFun z) closedDisc := by
  let g := cyclicCollarGauge d i
  let f := (triangleGauge referenceDomain (collarTriangle d i)).trans
    (StableExtraction.rotationDisc (d.puncture i) (mark_norm d i))
  let h := f.trans g
  have hfix (j : Fin 3) : h.toFun (referenceDomain.puncture j) = referenceDomain.puncture j := by
    change g.toFun (d.puncture i * (triangleGauge referenceDomain (collarTriangle d i)).toFun
      (referenceDomain.puncture j)) = _
    rw [triangleGauge_puncture, collarTriangle_puncture, ← mul_assoc, mul_inv_cancel₀ (mark_ne_zero d i),
      one_mul, referenceDomain_puncture]
    exact cyclicCollarGauge_marks d i j
  intro z hz
  have he := h.eqOn_id_of_fixed_triangle referenceDomain hfix hz
  change g.toFun (f.toFun z) = z at he
  have hcomp := congrArg g.invFun he
  rw [g.inverse.1 (f.mapsTo_closed hz)] at hcomp
  exact hcomp.symm

private theorem cyclicCollarGauge_inv_family_smooth {m n : ℕ}
    {d : (Fin m → ℝ) → PolygonDomain (n + 2)} {U : Set (Fin m → ℝ)}
    (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U) (i : Fin (n + 3)) :
    ContDiffOn ℝ ∞ (fun p : (Fin m → ℝ) × ℂ ↦ (cyclicCollarGauge (d p.1) i).invFun p.2)
      (U ×ˢ closedDisc) := by
  have hangle (j : Fin (n + 3)) : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle j) U :=
    (contDiff_apply ℝ (fun _ : Fin (n + 3) ↦ ℝ) j).comp_contDiffOn hd
  have hfrom (j : Fin (n + 3)) : ContDiffOn ℝ ∞ (fun a ↦ angleFrom (d a) i j) U := by
    by_cases h : j < i
    · simpa only [angleFrom, ite_eq_left h] using ((hangle j).add contDiffOn_const).sub (hangle i)
    · simpa only [angleFrom, ite_eq_right h] using (hangle j).sub (hangle i)
  have htriangle : ContDiffOn ℝ ∞ (fun a ↦ (collarTriangle (d a) i).angle) U := by
    apply contDiffOn_pi.mpr
    intro j
    fin_cases j
    · exact contDiffOn_const
    · exact hfrom (cyclicNext i)
    · exact hfrom (cyclicPrev i)
  have hgauge := triangleGauge_contDiffOn (d := fun _ : Fin m → ℝ ↦ referenceDomain)
    (e := fun a ↦ collarTriangle (d a) i) contDiffOn_const htriangle
  have hphase : ContDiff ℝ ∞ (fun t : ℝ ↦ Complex.exp ((t : ℂ) * I)) :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have hmark : ContDiffOn ℝ ∞ (fun p : (Fin m → ℝ) × ℂ ↦ (d p.1).puncture i) (U ×ˢ closedDisc) :=
    (hphase.comp_contDiffOn ((hangle i).comp contDiffOn_fst (fun _ hp ↦ hp.1)))
  exact (hmark.mul hgauge).congr (fun p hp ↦ cyclicCollarGauge_inv_eq (d p.1) i hp.2)

/-- The chosen end maps are jointly smooth on their full closed half-strips. -/
theorem cyclicEndChart_family_smooth {m n : ℕ} {d : (Fin m → ℝ) → PolygonDomain (n + 2)}
    {U : Set (Fin m → ℝ)} (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U) (i : Fin (n + 3)) :
    ContDiffOn ℝ ∞ (fun p : (Fin m → ℝ) × (ℝ × ℝ) ↦ (cyclicEndChart (d p.1) i).toFun p.2)
      (U ×ˢ endHalfStrip (decide (i = 0))) := by
  let b := baseIndex i
  let F := (baseGauge b).toFun ∘ (canonicalEndChart b).toFun
  let S := endHalfStrip (decide (i = 0))
  have he : endHalfStrip (decide (b = 0)) = S := congrArg endHalfStrip (decide_eq_decide.mpr (baseIndex_output i))
  have hbase : MapsTo (canonicalEndChart b).toFun S closedDisc :=
    fun _ hp ↦ ((canonicalEndChart b).mapsTo_surface (he.symm ▸ hp)).1
  have hF : ContDiffOn ℝ ∞ F S :=
    (baseGauge b).contDiffOn_closedDisc.comp (he ▸ (canonicalEndChart b).smooth) hbase
  let P (p : (Fin m → ℝ) × (ℝ × ℝ)) := (p.1, F p.2)
  have hP : ContDiffOn ℝ ∞ P (U ×ˢ S) :=
    contDiffOn_fst.prodMk (hF.comp contDiffOn_snd (fun _ hp ↦ hp.2))
  have hmap : MapsTo P (U ×ˢ S) (U ×ˢ closedDisc) :=
    fun _ hp ↦ ⟨hp.1, (baseGauge b).mapsTo_closed (hbase hp.2)⟩
  exact ((cyclicCollarGauge_inv_family_smooth hd i).comp hP hmap).congr
    (fun p _ ↦ cyclicEndChart_apply (d p.1) i p.2)

/-- Exact equivariance under any coordinate change preserving the labelled marks. -/
theorem cyclicEndChart_marked_equivariant {n : ℕ} (d e : PolygonDomain (n + 2)) (f : DiscAutomorphism)
    (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i) (i : Fin (n + 3)) :
    EqOn (f.toFun ∘ (cyclicEndChart d i).toFun) (cyclicEndChart e i).toFun (endHalfStrip (decide (i = 0))) := by
  let G := cyclicCollarGauge d i
  let H := cyclicCollarGauge e i
  let a := G.symm.trans (f.trans H)
  have hfix (j : Fin 3) : a.toFun (referenceDomain.puncture j) = referenceDomain.puncture j := by
    change H.toFun (f.toFun (G.invFun (referenceDomain.puncture j))) = referenceDomain.puncture j
    rw [referenceDomain_puncture, cyclicCollarGauge_inv_marks, hf, cyclicCollarGauge_marks]
  intro q hq
  let b := baseIndex i
  let w := (baseGauge b).toFun ((canonicalEndChart b).toFun q)
  have hq' : q ∈ endHalfStrip (decide (b = 0)) :=
    (decide_eq_decide.mpr (baseIndex_output i)).symm ▸ hq
  have hw : w ∈ closedDisc := (baseGauge b).mapsTo_closed ((canonicalEndChart b).mapsTo_surface hq').1
  have he := a.eqOn_id_of_fixed_triangle referenceDomain hfix hw
  change H.toFun (f.toFun (G.invFun w)) = w at he
  have he' := congrArg H.invFun he
  rw [H.inverse.1 (f.mapsTo_closed (G.mapsTo_closed_inv hw))] at he'
  simpa only [comp_apply, cyclicEndChart_apply] using he'

end JainFirst.NativeInterface.V2
