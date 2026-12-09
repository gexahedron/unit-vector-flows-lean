module

public import JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
public import JainFirst.Floer.ConsecutiveBlockMarkedReadback
public import JainFirst.NativeInterface.V2.AffineDomainTransportCoordinates
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.Floer.StableStripEdges
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Floer.GeometricCounts
import all JainFirst.NativeInterface.V2.AffineRealMarkSides

/-! The selected harmonic half-strips have the literal polygon boundary labels. -/

public noncomputable section

open Complex Function Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

private theorem rotate_output {n : ℕ} :
    finRotate (n+2) (0 : Fin (n+2)) = (0 : Fin (n+1)).succ := by
  have h : (0 : Fin (n+2)) ≠ Fin.last (n+1) := by
    intro he
    have hh := congrArg Fin.val he
    simp only [Fin.val_zero,Fin.val_last] at hh
    omega
  apply Fin.ext
  rw [coe_finRotate_of_ne_last h]
  rfl

private theorem succ_last {n : ℕ} : (Fin.last n).succ = Fin.last (n+1) := Fin.ext rfl

private def nextInput {n : ℕ} (j : Fin (n+1)) (hj : j ≠ Fin.last n) : Fin (n+1) :=
  ⟨j.val+1, by
    have h := lt_of_le_of_ne (Fin.le_last j) hj
    change j.val < n at h
    omega⟩

private theorem rotate_input {n : ℕ} (j : Fin (n+1)) (hj : j ≠ Fin.last n) :
    finRotate (n+2) j.succ = (nextInput j hj).succ := by
  have h : j.succ ≠ Fin.last (n+1) := fun he ↦ hj (Fin.succ_inj.mp (he.trans succ_last.symm))
  apply Fin.ext
  rw [coe_finRotate_of_ne_last h]
  rfl

private theorem previous_nextInput {n : ℕ} (j : Fin (n+1)) (hj : j ≠ Fin.last n) :
    RealBoundaryMarks.previous (nextInput j hj) = j := by
  apply Fin.ext
  change j.val+1-1 = j.val
  omega

namespace MarkedAffineSplice.AffineEndRadii

variable {n : ℕ} {d : PolygonDomain (n+1)} {hn : 1 ≤ n+1}
  (R : AffineEndRadii d hn)

private theorem coordinate_mem_side {i : Fin (n+2)} {z : ℂ} {t : ℝ}
    (hz : z ∈ d.surface) (hcoord : outputHalfPlaneCoordinate d z = (t : ℂ))
    (ht : t ∈ (realBoundaryMarks d).interval i) : z ∈ d.side i := by
  have hImage : (t : ℂ) ∈ outputHalfPlaneCoordinate d '' d.side i := by
    rw [outputHalfPlane_image_side]
    exact mem_image_of_mem _ ht
  obtain ⟨y,hy,he⟩ := hImage
  have he' := (outputHalfPlane_bijOn d).injOn (d.side_subset_surface i hy) hz (he.trans hcoord.symm)
  exact he' ▸ hy

private theorem chart_edge_coordinates (i : Fin (n+2)) (s : ℝ) :
    outputHalfPlaneCoordinate d ((R.chart i).toFun (s,0)) =
      ((R.center i - R.radius i * Real.exp (-Real.pi*s) : ℝ) : ℂ) ∧
    outputHalfPlaneCoordinate d ((R.chart i).toFun (s,1)) =
      ((R.center i + R.radius i * Real.exp (-Real.pi*s) : ℝ) : ℂ) := by
  have h₀ : (s,(0 : ℝ)) ∈ closedStrip := by simp [closedStrip,mem_Icc]
  have h₁ : (s,(1 : ℝ)) ∈ closedStrip := by simp [closedStrip,mem_Icc]
  constructor
  · rw [R.chart_apply i h₀,R.strip_coordinate i h₀,StableStrip.stripExp_edge_zero,ofReal_sub,ofReal_mul,mul_neg,sub_eq_add_neg]
  · rw [R.chart_apply i h₁,R.strip_coordinate i h₁,StableStrip.stripExp_edge_one,ofReal_add,ofReal_mul]

private theorem inputGap_clearance {i j : Fin (n+1)} (h : i < j) :
    R.input i + R.input j < finiteCoordinate d j - finiteCoordinate d i := by
  have hgap := R.input_separated j i h.ne'
  have hz := sub_pos.mpr (coordinate_strictMono d h)
  rw [← ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_pos hz] at hgap
  linarith [R.input_pos i,R.input_pos j]

set_option maxHeartbeats 2200000 in
/-- The actual chosen half-strip edges meet the ordered adjacent sides, with the output
running from the following side to the preceding side. -/
theorem chart_boundarySides (i : Fin (n+2)) {s : ℝ}
    (hs : (s,0) ∈ endHalfStrip (decide (i = 0))) :
    (R.chart i).toFun (s,0) ∈ d.side (if i = 0 then finRotate (n+2) i else i) ∧
    (R.chart i).toFun (s,1) ∈ d.side (if i = 0 then i else finRotate (n+2) i) := by
  have h₁ : (s,1) ∈ endHalfStrip (decide (i = 0)) := ⟨hs.1,by simp [mem_Icc]⟩
  have hz₀ := (R.chart i).mapsTo_surface hs
  have hz₁ := (R.chart i).mapsTo_surface h₁
  obtain ⟨hc₀,hc₁⟩ := R.chart_edge_coordinates i s
  let e := Real.exp (-Real.pi * s)
  have he : 0 < e := Real.exp_pos _
  cases i using Fin.cases with
  | zero =>
    have hlen : s ≤ 0 := hs.1
    have hExp : 1 ≤ e := Real.one_le_exp_iff.mpr
      (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr Real.pi_pos.le) hlen)
    have hOut : 0 < R.output := R.radius_pos 0
    have hD : R.output ≤ R.output * e := (mul_one R.output).symm.trans_le
      (mul_le_mul_of_nonneg_left hExp hOut.le)
    have hL : finiteCoordinate d 0 ≤ finiteCoordinate d (Fin.last n) :=
      (coordinate_strictMono d).monotone (Fin.zero_le _)
    have hClear := R.output_wide (Fin.last n)
    change ‖(finiteCoordinate d (Fin.last n) : ℂ) - (finiteCoordinate d 0 : ℂ)‖ +
      2 * R.input (Fin.last n) < R.output at hClear
    rw [← ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hL)] at hClear
    simp only [rotate_output]
    refine ⟨coordinate_mem_side hz₀ hc₀ ?_,coordinate_mem_side hz₁ hc₁ ?_⟩
    · change finiteCoordinate d 0 - R.output * e < finiteCoordinate d 0
      exact sub_lt_self _ (mul_pos hOut he)
    · change finiteCoordinate d (Fin.last n) < finiteCoordinate d 0 + R.output * e
      linarith [R.input_pos (Fin.last n)]
  | succ j =>
    have hlen : 0 ≤ s := by simpa [j.succ_ne_zero] using hs.1
    have hExp : e ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) hlen)
    have hD : R.input j * e ≤ R.input j :=
      (mul_le_mul_of_nonneg_left hExp (R.input_pos j).le).trans_eq (mul_one _)
    have hp : 0 < R.input j * e := mul_pos (R.input_pos j) he
    simp only [ite_eq_right j.succ_ne_zero]
    refine ⟨coordinate_mem_side hz₀ hc₀ ?_,coordinate_mem_side hz₁ hc₁ ?_⟩
    · change finiteCoordinate d j - R.input j * e ∈
        (if j.val = 0 then Iio (finiteCoordinate d j)
          else Ioo (finiteCoordinate d (RealBoundaryMarks.previous j)) (finiteCoordinate d j))
      split
      · exact sub_lt_self _ hp
      · rename_i hj
        have hi : RealBoundaryMarks.previous j < j := by
          change j.val-1 < j.val
          omega
        refine ⟨?_,sub_lt_self _ hp⟩
        linarith [R.inputGap_clearance hi,R.input_pos (RealBoundaryMarks.previous j)]
    · by_cases hj : j = Fin.last n
      · subst j
        rw [succ_last,finRotate_last]
        change finiteCoordinate d (Fin.last n) < finiteCoordinate d (Fin.last n) + R.input (Fin.last n) * e
        exact lt_add_of_pos_right _ hp
      · rw [rotate_input j hj]
        let k := nextInput j hj
        have hk : k.val ≠ 0 := by change j.val+1 ≠ 0; omega
        have hjk : j < k := by change j.val < j.val+1; omega
        change finiteCoordinate d j + R.input j * e ∈
          (if k.val = 0 then Iio (finiteCoordinate d k)
            else Ioo (finiteCoordinate d (RealBoundaryMarks.previous k)) (finiteCoordinate d k))
        rw [ite_eq_right hk,show RealBoundaryMarks.previous k = j from previous_nextInput j hj]
        refine ⟨lt_add_of_pos_right _ hp,?_⟩
        linarith [R.inputGap_clearance hjk,R.input_pos k]

end MarkedAffineSplice.AffineEndRadii

private theorem harmonicEnd_sideLabels_succ {O : Type} {n : ℕ} (X : Fin (n+2) → O) (i : Fin (n+2)) :
    FloerGeometry.sideLabels X (if i = 0 then finRotate (n+2) i else i) =
      Fin.cases (X 0) (fun j ↦ X j.castSucc) i ∧
    FloerGeometry.sideLabels X (if i = 0 then i else finRotate (n+2) i) =
      Fin.cases (X (Fin.last (n+1))) (fun j ↦ X j.succ) i := by
  cases i using Fin.cases with
  | zero =>
    rw [ite_eq_left rfl,ite_eq_left rfl,rotate_output]
    exact ⟨rfl,rfl⟩
  | succ j =>
    rw [ite_eq_right j.succ_ne_zero,ite_eq_right j.succ_ne_zero]
    refine ⟨rfl,?_⟩
    by_cases hj : j = Fin.last n
    · subst j
      rw [succ_last,finRotate_last,← succ_last]
      rfl
    · rw [rotate_input j hj]
      change X (nextInput j hj).castSucc = X j.succ
      exact congrArg X (Fin.ext rfl)

/-- The lower and upper edge labels are the ordered pair used at the puncture. -/
theorem harmonicEnd_sideLabels {O : Type} {n : ℕ} (hn : 1 ≤ n)
    (X : Fin (n+1) → O) (i : Fin (n+1)) :
    FloerGeometry.sideLabels X (if i = 0 then finRotate (n+1) i else i) =
      Fin.cases (X 0) (fun j ↦ X j.castSucc) i ∧
    FloerGeometry.sideLabels X (if i = 0 then i else finRotate (n+1) i) =
      Fin.cases (X (Fin.last n)) (fun j ↦ X j.succ) i := by
  rcases n with _ | n
  · omega
  · exact harmonicEnd_sideLabels_succ X i

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M}
  (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (L a) (L b) → ZMod 2)
  {n : ℕ} (hn : 2 ≤ n) (X : Fin (n+1) → O) (d : PolygonDomain n)

local notation "Base" => blockFloerGeometry P J hJ degree

include hn in
/-- The selected stable polygon data meet the same labelled sides in their original representative. -/
theorem blockFloerGeometry_chart_boundarySides (i : Fin (n+1)) {s : ℝ}
    (hs : (s,0) ∈ endHalfStrip (decide (i=0))) :
    (((Base).polygonData n X d).endChart i).toFun (s,0) ∈ d.side (if i=0 then finRotate (n+1) i else i) ∧
    (((Base).polygonData n X d).endChart i).toFun (s,1) ∈ d.side (if i=0 then i else finRotate (n+1) i) := by
  have h₁ : (s,(1 : ℝ)) ∈ closedStrip := by simp [closedStrip,mem_Icc]
  rw [blockFloerGeometry_chart d hn P X J hJ degree i hs.2,blockFloerGeometry_chart d hn P X J hJ degree i h₁]
  rcases n with _ | n
  · omega
  · exact (harmonicAffineEndRadii d hn).chart_boundarySides i hs

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  (η : ℕ → A → ℂ → M → ℂ →L[ℝ] ℝ)
  (hη : ∀ r v, ContMDiff (𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
    (fun p : A × ℂ × M ↦ η r p.1 p.2.1 p.2.2 v))

include hn in
/-- The actual selected parameter family uses these exact same labelled end charts. -/
theorem blockSeedParameterGeometry_chart_boundarySides (a : A) (i : Fin (n+1)) {s : ℝ}
    (hs : (s,0) ∈ endHalfStrip (decide (i=0))) :
    let C := ((blockSeedParameterGeometry η hη (Base) a).polygonData n X d).endChart i
    C.toFun (s,0) ∈ d.side (if i=0 then finRotate (n+1) i else i) ∧
    C.toFun (s,1) ∈ d.side (if i=0 then i else finRotate (n+1) i) := by
  simpa only [blockSeedParameterGeometry,blockSeedFamilyFloerGeometry_chart] using
    blockFloerGeometry_chart_boundarySides P J hJ degree hn X d i hs

include hn in
/-- The actual polygon boundary condition gives the two ordered strip conditions
at the selected harmonic end of a parameterized polygon. -/
theorem blockSeedParameterGeometry_polygon_end_edges (a : A)
    {ends : Fin (n+1) → C(ChordInterval,M)}
    (u : Polygon ((blockSeedParameterGeometry η hη (Base) a).polygonData n X d)
      (L ∘ FloerGeometry.sideLabels X) ends)
    (i : Fin (n+1)) {s : ℝ} (hs : (s,0) ∈ endHalfStrip (decide (i=0))) :
    let C := ((blockSeedParameterGeometry η hη (Base) a).polygonData n X d).endChart i
    u.toFun (C.toFun (s,0)) ∈ L (Fin.cases (X 0) (fun j ↦ X j.castSucc) i) ∧
    u.toFun (C.toFun (s,1)) ∈ L (Fin.cases (X (Fin.last n)) (fun j ↦ X j.succ) i) := by
  intro C
  have hSides := blockSeedParameterGeometry_chart_boundarySides P J hJ degree hn X d η hη a i hs
  have hLabels := harmonicEnd_sideLabels ((by decide : 1 ≤ 2).trans hn) X i
  constructor
  · rw [← hLabels.1]
    exact u.onSide _ hSides.1
  · rw [← hLabels.2]
    exact u.onSide _ hSides.2

end JainFirst.NativeInterface.V2
