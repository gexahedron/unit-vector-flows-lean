module

public import JainFirst.Floer.CenteredCayleyTime
public import JainFirst.Floer.QuadrilateralCayleyBaseline
public import JainFirst.Floer.PolygonCalculus
import all JainFirst.Floer.CenteredCayleyEndCharts
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.Floer.QuadrilateralCayleyBaseline
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-!
# A centered Hamiltonian extension on a normalized quadrilateral

Finite inputs use disjoint small Cayley disks. The output cutoff uses the
reciprocal Cayley coordinate, so its support lies outside the disks.
-/

public noncomputable section

open Complex Function Metric Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer Floer.CayleyEnds

private def capBump : ContDiffBump (0 : ℂ) := ⟨1, 2, by norm_num, by norm_num⟩

private def capCoordinate (d : NormalizedDomain 3) (ε : ℝ) (i : Fin 4) (z : ℂ) : ℂ :=
  let w := halfPlaneCoordinate z - (quadrilateralCayleyCenter d i : ℂ)
  if i = 0 then quadrilateralOutputRadius ε • w⁻¹
  else (quadrilateralInputRadius d ε)⁻¹ • w

private def capWeight (d : NormalizedDomain 3) (ε : ℝ) (i : Fin 4) (z : ℂ) : ℝ :=
  capBump (capCoordinate d ε i z)

private theorem output_ne_one (d : NormalizedDomain 3) {z : ℂ} (hz : z ∈ d.val.surface) :
    z ≠ 1 := fun h ↦ hz.2 ⟨0, (normalizedOutput_one d).trans h.symm⟩

private theorem cayleyOffset_ne_zero (d : NormalizedDomain 3) (i : Fin 4) {z : ℂ} (hz : z ∈ d.val.surface) :
    halfPlaneCoordinate z - (quadrilateralCayleyCenter d i : ℂ) ≠ 0 := by
  intro hw
  have h₁ : cayley (halfPlaneCoordinate z) = z := cayley_inverseCayley (output_ne_one d hz)
  rw [sub_eq_zero.mp hw] at h₁
  have hi : quadrilateralCayleyCenter d i = quadrilateralCayleyCenter d (if i = 0 then 1 else i) := by
    by_cases hi : i = 0
    · subst i
      rfl
    · rw [ite_eq_right hi]
  have hi₀ : (if i = 0 then 1 else i) ≠ (0 : Fin 4) := by
    by_cases hi : i = 0 <;> simp [hi]
  rw [hi, ← finitePuncture_cayley d hi₀] at h₁
  exact hz.2 ⟨_, h₁⟩

private theorem capCoordinate_norm_output (d : NormalizedDomain 3) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ‖capCoordinate d ε 0 z‖ = quadrilateralOutputRadius ε / ‖halfPlaneCoordinate z - (a : ℂ)‖ := by
  have hR : 0 < quadrilateralOutputRadius ε := cayleyRadius_pos d hε 0
  change ‖quadrilateralOutputRadius ε • (halfPlaneCoordinate z - (a : ℂ))⁻¹‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, norm_inv, div_eq_mul_inv]

private theorem capCoordinate_norm_input (d : NormalizedDomain 3) {ε : ℝ} (hε : 0 < ε) {i : Fin 4}
    (hi : i ≠ 0) (z : ℂ) :
    ‖capCoordinate d ε i z‖ =
      ‖halfPlaneCoordinate z - (quadrilateralCayleyCenter d i : ℂ)‖ / quadrilateralInputRadius d ε := by
  rw [capCoordinate, ite_eq_right hi, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (quadrilateralInputRadius_pos d hε)), div_eq_inv_mul]

private theorem capWeight_chart (d : NormalizedDomain 3) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (i : Fin 4) {p : ℝ × ℝ} (hp : p ∈ endHalfStrip (decide (i = 0))) :
    capWeight d ε i ((quadrilateralCayleyEndChart d ε hε hε₁ i).toFun p) = 1 := by
  rw [quadrilateralCayleyEndChart_apply d ε hε hε₁ i hp.2]
  apply capBump.one_of_mem_closedBall
  rw [mem_closedBall_zero_iff]
  change ‖capCoordinate d ε i (centeredStrip _ _ p)‖ ≤ (1 : ℝ)
  by_cases hi : i = 0
  · obtain rfl := hi
    have h := outputDisplacement d hε 0 rfl hp
    have hn := (cayleyRadius_pos d hε 0).trans_le h
    rw [capCoordinate_norm_output d hε, div_le_one hn]
    exact h
  · rw [capCoordinate_norm_input d hε hi, div_le_one (quadrilateralInputRadius_pos d hε)]
    exact inputDisplacement d hε i hi hp

private theorem capWeight_other_chart (d : NormalizedDomain 3) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (i j : Fin 4) (hji : j ≠ i) {p : ℝ × ℝ} (hp : p ∈ endHalfStrip (decide (i = 0))) :
    capWeight d ε j ((quadrilateralCayleyEndChart d ε hε hε₁ i).toFun p) = 0 := by
  let z := (quadrilateralCayleyEndChart d ε hε hε₁ i).toFun p
  let w := halfPlaneCoordinate z
  let ρ := quadrilateralInputRadius d ε
  let Δ := oneNodeCayleyGap
  have hz := (quadrilateralCayleyEndChart d ε hε hε₁ i).mapsTo_surface hp
  have hρΔ : 16 * ρ ≤ Δ := inputRadius_le_gap d hε hε₁
  have hRo : 4 * Δ < quadrilateralOutputRadius ε := quadrilateralOutputRadius_gt ε hε
  have hA : ‖w - (a : ℂ)‖ ≤ ‖w - (quadrilateralCayleyCenter d i : ℂ)‖ + Δ := by
    have he := norm_add_le (w - (quadrilateralCayleyCenter d i : ℂ))
      ((quadrilateralCayleyCenter d i : ℂ) - (a : ℂ))
    rw [sub_add_sub_cancel] at he
    exact he.trans (add_le_add_right (fromAnchor_norm_le_gap d i) _)
  apply capBump.zero_of_le_dist
  rw [dist_zero_right]
  change (2 : ℝ) ≤ ‖capCoordinate d ε j z‖
  by_cases hj : j = 0
  · subst j
    have hd := inputDisplacement d hε i (Ne.symm hji) hp
    rw [← quadrilateralCayleyEndChart_apply d ε hε hε₁ i hp.2] at hd
    have hw : 0 < ‖w - (a : ℂ)‖ := norm_pos_iff.mpr (cayleyOffset_ne_zero d 0 hz)
    rw [capCoordinate_norm_output d hε, le_div_iff₀ hw]
    change ‖w - (quadrilateralCayleyCenter d i : ℂ)‖ ≤ ρ at hd
    linarith [oneNodeCayleyGap_pos, quadrilateralInputRadius_pos d hε]
  · rw [capCoordinate_norm_input d hε hj, le_div_iff₀ (quadrilateralInputRadius_pos d hε)]
    change 2 * ρ ≤ ‖w - (quadrilateralCayleyCenter d j : ℂ)‖
    by_cases hi : i = 0
    · have hd := outputDisplacement d hε i hi hp
      rw [← quadrilateralCayleyEndChart_apply d ε hε hε₁ i hp.2] at hd
      have he := norm_add_le (w - (quadrilateralCayleyCenter d j : ℂ))
        ((quadrilateralCayleyCenter d j : ℂ) - (a : ℂ))
      rw [sub_add_sub_cancel] at he
      change quadrilateralOutputRadius ε ≤ ‖w - (a : ℂ)‖ at hd
      linarith [fromAnchor_norm_le_gap d j, oneNodeCayleyGap_pos]
    · have hd := inputDisplacement d hε i hi hp
      rw [← quadrilateralCayleyEndChart_apply d ε hε hε₁ i hp.2] at hd
      have he := norm_add_le ((quadrilateralCayleyCenter d j : ℂ) - w)
        (w - (quadrilateralCayleyCenter d i : ℂ))
      rw [sub_add_sub_cancel, norm_sub_rev (quadrilateralCayleyCenter d j : ℂ) w] at he
      change ‖w - (quadrilateralCayleyCenter d i : ℂ)‖ ≤ ρ at hd
      linarith [finiteCenter_gap d hε hε₁ hj hi hji, quadrilateralInputRadius_pos d hε]

private theorem capWeight_contDiffAt (d : NormalizedDomain 3) (ε : ℝ) (i : Fin 4)
    {z : ℂ} (hz : z ∈ d.val.surface) : ContDiffAt ℝ ∞ (capWeight d ε i) z := by
  let W : ℂ → ℂ := fun z ↦ halfPlaneCoordinate z - (quadrilateralCayleyCenter d i : ℂ)
  have hW : ContDiffAt ℝ ∞ W z := (halfPlaneCoordinate_contDiffAt (output_ne_one d hz)).sub contDiffAt_const
  apply capBump.contDiffAt.comp z
  by_cases hi : i = 0
  · have he : capCoordinate d ε i = fun q ↦ quadrilateralOutputRadius ε • (W q)⁻¹ := by
      funext q
      exact ite_eq_left hi
    rw [he]
    have hv := UnaryStrip.contDiffAt_complex_div (contDiffAt_const (c := (1 : ℂ))) hW
      (cayleyOffset_ne_zero d i hz)
    simpa only [one_div] using hv.const_smul (quadrilateralOutputRadius ε)
  · have he : capCoordinate d ε i = fun q ↦ (quadrilateralInputRadius d ε)⁻¹ • W q := by
      funext q
      exact ite_eq_right hi
    rw [he]
    exact hW.const_smul _

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

private def capCovector (d : NormalizedDomain 3) (ε : ℝ) (P : Fin 4 → StripData form)
    (i : Fin 4) (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  let T := centeredTime (quadrilateralCayleyCenter d i)
  (capWeight d ε i z * (P i).hamiltonian (T z, x)) • fderiv ℝ T z

private def baselineForm (d : NormalizedDomain 3) (ε : ℝ) (P : Fin 4 → StripData form)
    (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ := ∑ i, capCovector d ε P i z x

private theorem capCovector_smooth (d : NormalizedDomain 3) (ε : ℝ) (P : Fin 4 → StripData form)
    (i : Fin 4) (v : ℂ) : ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞
      (fun p : ℂ × M ↦ capCovector d ε P i p.1 p.2 v) (d.val.surface ×ˢ univ) := by
  intro p hp
  have ht := centeredTime_contDiffAt (quadrilateralCayleyCenter d i) hp.1.1
    (output_ne_one d hp.1) (cayleyOffset_ne_zero d i hp.1)
  have hT := ht.contMDiffAt.comp p (contMDiffAt_fst :
    ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ) ∞ Prod.fst p)
  have hH := (P i).hamiltonian.contMDiff.contMDiffAt.comp p (hT.prodMk contMDiffAt_snd)
  have hW := (capWeight_contDiffAt d ε i hp.1).contMDiffAt.comp p
    (contMDiffAt_fst : ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ) ∞ Prod.fst p)
  have hD := (((ht.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := v))).contMDiffAt).comp p
    (contMDiffAt_fst : ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ) ∞ Prod.fst p)
  exact ((hW.mul hH).mul hD).contMDiffWithinAt.congr_of_mem
    (fun _ _ ↦ by simp [capCovector, smul_eq_mul, Function.comp_def]) hp

private theorem baselineForm_smooth (d : NormalizedDomain 3) (ε : ℝ) (P : Fin 4 → StripData form)
    (v : ℂ) : ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞
      (fun p : ℂ × M ↦ baselineForm d ε P p.1 p.2 v) (d.val.surface ×ˢ univ) := by
  simp only [baselineForm, sum_apply]
  exact contMDiffOn_finsetSum fun i _ ↦ capCovector_smooth d ε P i v

/-- The centered perturbation, extending all four given strip Hamiltonians. -/
def quadrilateralBaselinePolygonData (d : NormalizedDomain 3) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (P : Fin 4 → StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) :
    PolygonData d.val form where
  hamiltonianReal z x := baselineForm d ε P z x 1
  hamiltonianImag z x := baselineForm d ε P z x Complex.I
  smoothReal := baselineForm_smooth d ε P 1
  smoothImag := baselineForm_smooth d ε P Complex.I
  complexStructure _ := J
  smoothStructure := J.toEndomorphism.contMDiff.comp_contMDiffOn contMDiffOn_snd
  compatible _ _ := hJ
  endChart := quadrilateralCayleyEndChart d ε hε hε₁
  separatedEnds := quadrilateralCayleyEndChart_separated d ε hε hε₁

@[simp] theorem quadrilateralBaselinePolygonData_endChart
    (d : NormalizedDomain 3) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) (P : Fin 4 → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (i : Fin 4) :
    (quadrilateralBaselinePolygonData d ε hε hε₁ P J hJ).endChart i = quadrilateralCayleyEndChart d ε hε hε₁ i := by
  unfold quadrilateralBaselinePolygonData
  rfl

@[simp] theorem quadrilateralBaselinePolygonData_complexStructure
    (d : NormalizedDomain 3) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) (P : Fin 4 → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (z : ℂ) :
    (quadrilateralBaselinePolygonData d ε hε hε₁ P J hJ).complexStructure z = J := by
  unfold quadrilateralBaselinePolygonData
  rfl

private theorem quadrilateralBaselinePolygonData_form
    (d : NormalizedDomain 3) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) (P : Fin 4 → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (z : ℂ) (x : M) :
    (quadrilateralBaselinePolygonData d ε hε hε₁ P J hJ).hamiltonianForm z x = baselineForm d ε P z x := by
  ext v
  let A := baselineForm d ε P z x
  have hv : v.re • (1 : ℂ) + v.im • Complex.I = v := by
    apply Complex.ext <;> simp [Complex.real_smul]
  rw [PolygonData.hamiltonianForm_apply]
  change v.re * A 1 + v.im * A Complex.I = A v
  calc
    _ = A (v.re • (1 : ℂ) + v.im • Complex.I) := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    _ = _ := congrArg A hv

/-- Exact prescribed coefficients hold on the entire closed selected half-strip. -/
theorem quadrilateralBaselinePolygonData_matchesEnds
    (d : NormalizedDomain 3) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) (P : Fin 4 → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (i : Fin 4)
    {p : ℝ × ℝ} (hp : p ∈ endHalfStrip (decide (i = 0))) (x : M) (v : ℝ × ℝ) :
    let D := quadrilateralBaselinePolygonData d ε hε hε₁ P J hJ
    let A := D.endChart i
    D.hamiltonianForm (A.toFun p) x
      (fderivWithin ℝ A.toFun (endHalfStrip (decide (i = 0))) p v) =
      v.2 * (P i).hamiltonian (p.2, x) := by
  dsimp only
  rw [quadrilateralBaselinePolygonData_endChart, quadrilateralBaselinePolygonData_form]
  let A := quadrilateralCayleyEndChart d ε hε hε₁ i
  let z := A.toFun p
  let w := fderivWithin ℝ A.toFun (endHalfStrip (decide (i = 0))) p v
  change baselineForm d ε P z x w = _
  have hA : EqOn A.toFun (centeredStrip (quadrilateralCayleyCenter d i) (quadrilateralCayleyRadius d ε i))
      (endHalfStrip (decide (i = 0))) := fun _ hq ↦ quadrilateralCayleyEndChart_apply d ε hε hε₁ i hq.2
  have hρ := cayleyRadius_pos d hε i
  have ht : centeredTime (quadrilateralCayleyCenter d i) z = p.2 :=
    (congrArg _ (hA hp)).trans (centeredTime_centeredStrip _ hρ hp.2)
  have hd := centeredTime_differential_endChart A hρ hA hp v
  simp only [baselineForm, sum_apply]
  rw [Finset.sum_eq_single i]
  · change (capWeight d ε i z * (P i).hamiltonian (centeredTime (quadrilateralCayleyCenter d i) z, x)) *
      fderiv ℝ (centeredTime (quadrilateralCayleyCenter d i)) z w = _
    rw [capWeight_chart d hε hε₁ i hp, one_mul, ht, hd, mul_comm]
  · intro j _ hji
    have hzero : capWeight d ε j z = 0 := capWeight_other_chart d hε hε₁ i j hji hp
    simp [capCovector, hzero]
  · simp

theorem quadrilateralBaselinePolygonData_tangent
    (d : NormalizedDomain 3) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) (P : Fin 4 → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) {z : ℂ}
    (hz : z ∈ d.val.surface) (hb : z ∈ discBoundary) (x : M) :
    (quadrilateralBaselinePolygonData d ε hε hε₁ P J hJ).hamiltonianForm z x (Complex.I * z) = 0 := by
  rw [quadrilateralBaselinePolygonData_form]
  simp only [baselineForm, sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  simp [capCovector, centeredTime_tangent (quadrilateralCayleyCenter d i) hb
    (output_ne_one d hz) (cayleyOffset_ne_zero d i hz)]

end JainFirst.NativeInterface.V2
