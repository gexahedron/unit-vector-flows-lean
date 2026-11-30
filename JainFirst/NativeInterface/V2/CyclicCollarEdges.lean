module

public import JainFirst.NativeInterface.V2.CyclicCollarEnds
import all JainFirst.NativeInterface.V2.CyclicCollarEnds
import all JainFirst.NativeInterface.V2.CyclicCollarFrame
import all JainFirst.NativeInterface.V2.ComponentClusterNeighbours
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.Floer.StableStripEdges
import all JainFirst.Floer.UnaryStripCharts
import all JainFirst.StableExtraction3Automorphisms
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-! The cyclic collar edges enter the ordered source sides. -/

open Complex Filter Function Metric Set TauCeti Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.UnaryStrip

set_option backward.isDefEq.respectTransparency false

/-- The actual cylinder expression in each selected Cayley coordinate. -/
theorem cyclicEndChart_coordinate_apply {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3))
    {q : ℝ × ℝ} (hq : q ∈ endHalfStrip (decide (i = 0))) :
    cyclicCollarCoordinate d i ((cyclicEndChart d i).toFun q) =
      if i = 0 then stripExp (q.1 - 1) q.2 else -(stripExp (q.1 + 1) q.2)⁻¹ := by
  let b := baseIndex i
  let G := cyclicCollarGauge d i
  let w := (baseGauge b).toFun ((canonicalEndChart b).toFun q)
  have hq' : q ∈ endHalfStrip (decide (b = 0)) := (decide_eq_decide.mpr (baseIndex_output i)).symm ▸ hq
  have hw : w ∈ closedDisc := (baseGauge b).mapsTo_closed ((canonicalEndChart b).mapsTo_surface hq').1
  have hz := cyclicEndChart_mapsTo_collar d i hq
  have he := cyclicCollarGauge_coordinate d i hz.1 hz.2.1
  rw [cyclicEndChart_apply] at he
  change inverseCayley (G.toFun (G.invFun w)) = cyclicCollarCoordinate d i (G.invFun w) at he
  rw [G.inverse.2 hw] at he
  rw [cyclicEndChart_apply, ← he]
  have hraw := standardEnd_inverseCayley b hq'
  change inverseCayley ((baseGauge b).toFun ((canonicalEndChart b).toFun q)) = _
  by_cases hi : i = 0
  · have hb : b = 0 := (baseIndex_output i).2 hi
    rw [hb, ite_eq_left hi]
    change inverseCayley ((canonicalEndChart 0).toFun q) = _
    rw [hb, endOffset, ite_eq_left (rfl : (0 : Fin 2) = 0)] at hraw
    simpa only [sub_eq_add_neg] using hraw
  · have hb : b = 1 := by rw [show b = baseIndex i from rfl, baseIndex, ite_eq_right hi]
    rw [hb, ite_eq_right hi]
    change inverseCayley ((-1) * ((canonicalEndChart 1).toFun q)) = _
    rw [hb, endOffset, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] at hraw
    rw [neg_one_mul, inverseCayley_neg, hraw]

private def exteriorAngle {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3)) (x : ℝ) : ℝ :=
  boundaryCayleyAngle ((x - (cyclicCollarAffine d i).offset) / (cyclicCollarAffine d i).scale)

private theorem cyclicCollarGauge_inv_real {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3)) (x : ℝ) :
    (cyclicCollarGauge d i).invFun (realBoundaryPoint x) = phase (d.angle i + exteriorAngle d i x) := by
  let r := StableExtraction.rotationDisc (d.puncture i) (mark_norm d i)
  let f := cyclicCollarAffine d i
  let t := (x - f.offset) / f.scale
  let z := realBoundaryPoint t
  have hz : z ∈ closedDisc := (bijOn_sub_I_div_add_I_im_nonneg.mapsTo
    (show 0 ≤ (t : ℂ).im by simp)).1
  have he : (cyclicCollarGauge d i).toFun (r.toFun z) = realBoundaryPoint x := by
    change f.gauge.toFun (r.invFun (r.toFun z)) = _
    rw [r.inverse.1 hz, BoundaryAffine.gauge_real]
    congr 1
    unfold BoundaryAffine.apply t
    field_simp [f.scale_pos.ne']
    ring
  rw [← he, (cyclicCollarGauge d i).inverse.1 (r.mapsTo_closed hz)]
  change d.puncture i * realBoundaryPoint t = phase (d.angle i + boundaryCayleyAngle t)
  rw [phase_add, phase_boundaryCayleyAngle]
  rfl

private theorem exteriorAngle_after {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3))
    {x : ℝ} (hx : x < -1) : exteriorAngle d i x < angleFrom d i (cyclicNext i) := by
  let f := cyclicCollarAffine d i
  have h := sub_pos.mpr (hx.trans_eq (cyclicCollarAffine_next d i).symm)
  have ht : (x - f.offset) / f.scale < finiteMark d i (cyclicNext i) := by
    apply (div_lt_iff₀ f.scale_pos).2
    change 0 < f.scale * finiteMark d i (cyclicNext i) + f.offset - x at h
    linarith
  simpa only [exteriorAngle, finiteMark, boundaryCayleyAngle_coordinate (angleFrom_mem d (cyclicNext_ne i))] using
    strictMono_boundaryCayleyAngle ht

private theorem exteriorAngle_before {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3))
    {x : ℝ} (hx : 1 < x) : angleFrom d i (cyclicPrev i) < exteriorAngle d i x := by
  let f := cyclicCollarAffine d i
  have h := sub_pos.mpr ((cyclicCollarAffine_prev d i).trans_lt hx)
  have ht : finiteMark d i (cyclicPrev i) < (x - f.offset) / f.scale := by
    apply (lt_div_iff₀ f.scale_pos).2
    change 0 < x - (f.scale * finiteMark d i (cyclicPrev i) + f.offset) at h
    linarith
  simpa only [exteriorAngle, finiteMark, boundaryCayleyAngle_coordinate (angleFrom_mem d (cyclicPrev_ne i))] using
    strictMono_boundaryCayleyAngle ht

private theorem cyclicCollarGauge_inv_after {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3))
    {x : ℝ} (hx : x < -1) : (cyclicCollarGauge d i).invFun (realBoundaryPoint x) ∈ d.side (cyclicNext i) := by
  have ha := exteriorAngle_after d i hx
  have hs := (boundaryCayleyAngle_mem ((x - (cyclicCollarAffine d i).offset) / (cyclicCollarAffine d i).scale)).1
  change 0 < exteriorAngle d i x at hs
  rw [cyclicCollarGauge_inv_real]
  by_cases h : i.val + 1 < n + 3
  · have hi : ¬ cyclicNext i < i := by simp only [cyclicNext, dite_eq_left h, Fin.lt_def]; omega
    rw [angleFrom, ite_eq_right hi] at ha
    have hv : (cyclicNext i).val ≠ 0 := by simp [cyclicNext, h]
    have hp : (⟨(cyclicNext i).val - 1, (Nat.sub_le _ _).trans_lt (cyclicNext i).isLt⟩ : Fin (n + 3)) = i :=
      Fin.ext (by simp [cyclicNext, h])
    unfold PolygonDomain.side
    rw [ite_eq_right hv, hp]
    exact ⟨d.angle i + exteriorAngle d i x, ⟨by linarith, by linarith⟩, rfl⟩
  · have hi : i = Fin.last (n + 2) := Fin.ext (by simp only [Fin.val_last]; omega)
    have hn : cyclicNext i = 0 := by rw [cyclicNext, dite_eq_right h]
    have h0 : (0 : Fin (n + 3)) < i := by rw [hi]; simp [Fin.lt_def]
    rw [hn, angleFrom, ite_eq_left h0] at ha
    rw [hn, PolygonDomain.side, ite_eq_left (show (0 : Fin (n + 3)).val = 0 from rfl), ← hi]
    refine ⟨d.angle i + exteriorAngle d i x - 2 * Real.pi, ⟨by linarith, by linarith⟩, ?_⟩
    change phase (d.angle i + exteriorAngle d i x - 2 * Real.pi) = phase (d.angle i + exteriorAngle d i x)
    rw [← phase_add_turn (d.angle i + exteriorAngle d i x - 2 * Real.pi), sub_add_cancel]

private theorem cyclicCollarGauge_inv_before {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3))
    {x : ℝ} (hx : 1 < x) : (cyclicCollarGauge d i).invFun (realBoundaryPoint x) ∈ d.side i := by
  have ha := exteriorAngle_before d i hx
  have hs := (boundaryCayleyAngle_mem ((x - (cyclicCollarAffine d i).offset) / (cyclicCollarAffine d i).scale)).2
  change exteriorAngle d i x < 2 * Real.pi at hs
  rw [cyclicCollarGauge_inv_real]
  let a := d.angle i + exteriorAngle d i x - 2 * Real.pi
  have hphase : phase a = phase (d.angle i + exteriorAngle d i x) := by
    simp only [a, ← phase_add_turn (d.angle i + exteriorAngle d i x - 2 * Real.pi), sub_add_cancel]
  by_cases h : i.val = 0
  · have hi : i = 0 := Fin.ext h
    have hp : cyclicPrev i = Fin.last (n + 2) := by simp [cyclicPrev, h]
    have hpi : ¬cyclicPrev i < i := by simp [hi]
    rw [angleFrom, ite_eq_right hpi, hp] at ha
    unfold PolygonDomain.side
    rw [ite_eq_left h]
    exact ⟨a, ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩, hphase⟩
  · have hv : 0 < i.val := Nat.pos_of_ne_zero h
    have hpi : cyclicPrev i < i := by simp only [cyclicPrev, dite_eq_left hv, Fin.lt_def]; omega
    rw [angleFrom, ite_eq_left hpi] at ha
    unfold PolygonDomain.side
    rw [ite_eq_right h]
    change phase (d.angle i + exteriorAngle d i x) ∈ phase '' Ioo
      (d.angle ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩) (d.angle i)
    rw [show (⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩ : Fin (n + 3)) = cyclicPrev i by
      rw [cyclicPrev, dite_eq_left hv]]
    exact ⟨a, ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩, hphase⟩

private theorem baseRealBoundaryPoint (b : Fin 2) {q : ℝ × ℝ}
    (hq : q ∈ endHalfStrip (decide (b = 0))) {x : ℝ}
    (hx : inverseCayley ((baseGauge b).toFun ((canonicalEndChart b).toFun q)) = (x : ℂ)) :
    (baseGauge b).toFun ((canonicalEndChart b).toFun q) = realBoundaryPoint x ∧ 4 ≤ |x| := by
  have h := standardEnd_baseCoordinate b hq
  have he := cayley_inverseCayley h.1
  rw [hx] at he
  exact ⟨he.symm, by simpa only [hx, norm_real, Real.norm_eq_abs] using h.2⟩

private theorem baseCayley_edges (b : Fin 2) {s : ℝ} (h : (s, 0) ∈ endHalfStrip (decide (b = 0))) :
    (∃ x < (-1 : ℝ), (baseGauge b).toFun ((canonicalEndChart b).toFun
      (s, if b = 0 then 0 else 1)) = realBoundaryPoint x) ∧
    (∃ x > (1 : ℝ), (baseGauge b).toFun ((canonicalEndChart b).toFun
      (s, if b = 0 then 1 else 0)) = realBoundaryPoint x) := by
  have h₁ : (s, 1) ∈ endHalfStrip (decide (b = 0)) := ⟨h.1, by norm_num⟩
  let r := Real.exp (-Real.pi * (s + endOffset b))
  have hr : 0 < r := Real.exp_pos _
  fin_cases b
  · have he₀ : inverseCayley ((baseGauge 0).toFun ((canonicalEndChart 0).toFun (s, 0))) = (-r : ℝ) := by
      change inverseCayley ((canonicalEndChart 0).toFun (s, 0)) = _
      rw [standardEnd_inverseCayley 0 h, Floer.StableStrip.stripExp_edge_zero, ofReal_neg]
      rfl
    have he₁ : inverseCayley ((baseGauge 0).toFun ((canonicalEndChart 0).toFun (s, 1))) = (r : ℂ) := by
      change inverseCayley ((canonicalEndChart 0).toFun (s, 1)) = _
      rw [standardEnd_inverseCayley 0 h₁, Floer.StableStrip.stripExp_edge_one]
      rfl
    have ha := baseRealBoundaryPoint 0 h he₀
    have hb := baseRealBoundaryPoint 0 h₁ he₁
    exact ⟨⟨-r, by linarith [abs_of_neg (neg_lt_zero.mpr hr), ha.2], ha.1⟩,
      ⟨r, by linarith [abs_of_pos hr, hb.2], hb.1⟩⟩
  · have he₀ : inverseCayley ((baseGauge 1).toFun ((canonicalEndChart 1).toFun (s, 0))) = (r⁻¹ : ℝ) := by
      change inverseCayley ((-1) * ((canonicalEndChart 1).toFun (s, 0))) = _
      rw [neg_one_mul, inverseCayley_neg, standardEnd_inverseCayley 1 h,
        Floer.StableStrip.stripExp_edge_zero, inv_neg, neg_neg, ofReal_inv]
      rfl
    have he₁ : inverseCayley ((baseGauge 1).toFun ((canonicalEndChart 1).toFun (s, 1))) = (-r⁻¹ : ℝ) := by
      change inverseCayley ((-1) * ((canonicalEndChart 1).toFun (s, 1))) = _
      rw [neg_one_mul, inverseCayley_neg, standardEnd_inverseCayley 1 h₁,
        Floer.StableStrip.stripExp_edge_one, ofReal_neg, ofReal_inv]
      rfl
    have ha := baseRealBoundaryPoint 1 h₁ he₁
    have hb := baseRealBoundaryPoint 1 h he₀
    have hr' := inv_pos.mpr hr
    exact ⟨⟨-r⁻¹, by linarith [abs_of_neg (neg_lt_zero.mpr hr'), ha.2], ha.1⟩,
      ⟨r⁻¹, by linarith [abs_of_pos hr', hb.2], hb.1⟩⟩

/-- Lower and upper labels follow the usual reversed order at the output. -/
theorem cyclicEndChart_boundarySides {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3))
    {s : ℝ} (hs : (s, 0) ∈ endHalfStrip (decide (i = 0))) :
    (cyclicEndChart d i).toFun (s, 0) ∈ d.side (if i = 0 then cyclicNext i else i) ∧
    (cyclicEndChart d i).toFun (s, 1) ∈ d.side (if i = 0 then i else cyclicNext i) := by
  let b := baseIndex i
  have hs' : (s, 0) ∈ endHalfStrip (decide (b = 0)) :=
    (decide_eq_decide.mpr (baseIndex_output i)).symm ▸ hs
  obtain ⟨⟨x, hx, he₀⟩, ⟨y, hy, he₁⟩⟩ := baseCayley_edges b hs'
  have ha := cyclicCollarGauge_inv_after d i hx
  have hb := cyclicCollarGauge_inv_before d i hy
  by_cases h : i = 0
  · have hb₀ : b = 0 := (baseIndex_output i).2 h
    simp only [ite_eq_left hb₀] at he₀ he₁
    simp only [ite_eq_left h, cyclicEndChart_apply]
    rw [he₀, he₁]
    exact ⟨ha, hb⟩
  · have hb₁ : b ≠ 0 := fun he ↦ h ((baseIndex_output i).1 he)
    simp only [ite_eq_right hb₁] at he₀ he₁
    simp only [ite_eq_right h, cyclicEndChart_apply]
    rw [he₁, he₀]
    exact ⟨hb, ha⟩

/-- The conformal differential is nonzero on the interior of the end. -/
theorem cyclicEndChart_fderiv_ne_zero {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3))
    {p : ℝ × ℝ} (hp : p ∈ interior (endHalfStrip (decide (i = 0)))) :
    fderiv ℝ (cyclicEndChart d i).toFun p (1, 0) ≠ 0 := by
  let b := baseIndex i
  let g := endGauge d i
  let L := Complex.equivRealProdCLM
  let z := L.symm p
  let S := L ⁻¹' endHalfStrip (decide (i = 0))
  let f := shiftedComplexChart (endOffset b)
  let F := g.toFun ∘ f
  have hchart : (cyclicEndChart d i).toFun = F ∘ L.symm := by
    funext q
    rw [cyclicEndChart_apply]
    rfl
  have hbb : decide (b = 0) = decide (i = 0) := decide_eq_decide.mpr (baseIndex_output i)
  have hp' : p ∈ interior (endHalfStrip (decide (b = 0))) := hbb.symm ▸ hp
  have hf : AnalyticAt ℂ f z := analyticAt_shiftedComplexChart _ (interior_subset hp').2
  have hz : f z ∈ openDisc := (canonicalEndChart b).mapsTo_interior p hp'
  have hF : AnalyticAt ℂ F z := (g.holomorphic.analyticAt (isOpen_ball.mem_nhds hz)).comp hf
  have hL : Tendsto L (𝓝 z) (𝓝 p) := by
    simpa only [z, ContinuousLinearEquiv.apply_symm_apply] using
      (L.continuous.continuousAt (x := z)).tendsto
  have hS : S ∈ 𝓝 z := hL.eventually (mem_interior_iff_mem_nhds.mp hp)
  have hInj : InjOn F S := by
    intro x hx y hy he
    apply L.injective
    apply (cyclicEndChart d i).inj hx hy
    simpa only [hchart, comp_apply, ContinuousLinearEquiv.symm_apply_apply] using he
  have hd := (exists_injOn_nhds_iff_deriv_ne_zero hF).1 ⟨S, hS, hInj⟩
  have he := (hF.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp p L.symm.hasFDerivAt
  rw [hchart, he.fderiv]
  simpa [L, ContinuousLinearMap.comp_apply, Complex.equivRealProdCLM_symm_apply, smul_eq_mul] using hd

end JainFirst.NativeInterface.V2
