module

public import JainFirst.Floer.OneNodeHamiltonianModel
public import JainFirst.NativeInterface.V2.OneNodeSecondNodalEnd
import all JainFirst.Floer.OneNodeHamiltonianCoordinates
import all JainFirst.Floer.OneNodeHamiltonianModel
import all JainFirst.Floer.StableEndHamiltonians
import all JainFirst.NativeInterface.V2.OneNodeSecondNodalEnd
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Triangle perturbations for both input collars

The third cylindrical form is inserted near the second input. On its support
the earlier input and output weights vanish. The same triangle assignment
can therefore be used for either node-facing input and for a child output.
-/

public noncomputable section

open Complex Function Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer Floer.StableStrip Floer.UnaryStrip

private def secondInputBump : ContDiffBump (0 : ℂ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- The coefficient of the cylindrical form near the second input. -/
def secondInputWeight (z : ℂ) : ℝ :=
  secondInputBump (oneNodeCayleyGap⁻¹ • oneNodeSecondRootCoordinate z)

private theorem norm_rescaled_secondInput (z : ℂ) :
    ‖oneNodeCayleyGap⁻¹ • oneNodeSecondRootCoordinate z‖ =
      ‖oneNodeSecondRootCoordinate z‖ / oneNodeCayleyGap := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr oneNodeCayleyGap_pos), div_eq_inv_mul]

theorem secondInputWeight_one {z : ℂ} (hz : ‖oneNodeSecondRootCoordinate z‖ ≤ oneNodeCayleyGap / 8) :
    secondInputWeight z = 1 := by
  apply secondInputBump.one_of_mem_closedBall
  rw [mem_closedBall_zero_iff, norm_rescaled_secondInput, div_le_iff₀ oneNodeCayleyGap_pos]
  change ‖oneNodeSecondRootCoordinate z‖ ≤ 1 / 8 * oneNodeCayleyGap
  linarith

theorem secondInputWeight_zero {z : ℂ} (hz : oneNodeCayleyGap / 4 ≤ ‖oneNodeSecondRootCoordinate z‖) :
    secondInputWeight z = 0 := by
  apply secondInputBump.zero_of_le_dist
  rw [dist_zero_right, norm_rescaled_secondInput, le_div_iff₀ oneNodeCayleyGap_pos]
  change 1 / 4 * oneNodeCayleyGap ≤ ‖oneNodeSecondRootCoordinate z‖
  linarith

private theorem secondInputWeight_contDiffAt {z : ℂ} (hz : z ≠ 1) :
    ContDiffAt ℝ ∞ secondInputWeight z := by
  have h : ContDiffAt ℝ ∞ oneNodeSecondRootCoordinate z := by
    unfold oneNodeSecondRootCoordinate
    exact (oneNodeRootCoordinate_contDiffAt hz).sub contDiffAt_const
  exact secondInputBump.contDiffAt.comp z (h.const_smul _)

private theorem first_offset_bounds (z : ℂ) :
    oneNodeCayleyGap ≤ ‖oneNodeRootCoordinate z‖ + ‖oneNodeSecondRootCoordinate z‖ ∧
    ‖oneNodeRootCoordinate z‖ ≤ oneNodeCayleyGap + ‖oneNodeSecondRootCoordinate z‖ := by
  have he : oneNodeRootCoordinate z - oneNodeSecondRootCoordinate z = (oneNodeCayleyGap : ℂ) := by
    unfold oneNodeSecondRootCoordinate
    ring
  have hn : ‖(oneNodeCayleyGap : ℂ)‖ = oneNodeCayleyGap := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos oneNodeCayleyGap_pos]
  refine ⟨?_, ?_⟩
  · simpa only [he, hn] using norm_sub_le (oneNodeRootCoordinate z) (oneNodeSecondRootCoordinate z)
  · have h := norm_add_le (oneNodeCayleyGap : ℂ) (oneNodeSecondRootCoordinate z)
    rw [hn, ← he, sub_add_cancel] at h
    exact h

/-- The new input cutoff is zero throughout both earlier cylindrical regions. -/
theorem secondInputWeight_zero_on_firstCollars {z : ℂ} :
    (‖oneNodeRootCoordinate z‖ ≤ oneNodeCayleyGap / 2 → secondInputWeight z = 0) ∧
    (2 * oneNodeCayleyGap ≤ ‖oneNodeRootCoordinate z‖ → secondInputWeight z = 0) := by
  obtain ⟨hlo, hhi⟩ := first_offset_bounds z
  exact ⟨fun hz ↦ secondInputWeight_zero (by linarith [oneNodeCayleyGap_pos]),
    fun hz ↦ secondInputWeight_zero (by linarith [oneNodeCayleyGap_pos])⟩

private theorem first_weights_vanish_near_second {z : ℂ}
    (hz : ‖oneNodeSecondRootCoordinate z‖ ≤ oneNodeCayleyGap / 4) :
    3 * oneNodeCayleyGap / 4 ≤ ‖oneNodeRootCoordinate z‖ ∧
    ‖oneNodeRootCoordinate z‖ ≤ 5 * oneNodeCayleyGap / 4 := by
  obtain ⟨hlo, hhi⟩ := first_offset_bounds z
  exact ⟨by linarith, by linarith⟩

/-- Put the three strip-like ends on the corresponding fixed collars. -/
def twoInputTriangleEndChart (i : Fin 3) : StripLikeEnd normalizedTriangle i :=
  if hi : i = 2 then hi.symm ▸ oneNodeSecondNodalChart else oneNodeAlignedTriangleChart i

@[simp] theorem twoInputTriangleEndChart_zero :
    twoInputTriangleEndChart 0 = oneNodeNodalChart 0 := by simp [twoInputTriangleEndChart]

@[simp] theorem twoInputTriangleEndChart_one :
    twoInputTriangleEndChart 1 = oneNodeNodalChart 1 := by simp [twoInputTriangleEndChart]

@[simp] theorem twoInputTriangleEndChart_two :
    twoInputTriangleEndChart 2 = oneNodeSecondNodalChart := by simp [twoInputTriangleEndChart]

theorem twoInputTriangleEndChart_mapsTo_outerCollar (i : Fin 3) :
    MapsTo (twoInputTriangleEndChart i).toFun (endHalfStrip (decide (i = 0))) (oneNodeOuterCollar i) := by
  by_cases h : i = 2
  · subst i
    rw [twoInputTriangleEndChart_two]
    exact oneNodeSecondNodalChart_mapsTo_outerCollar
  · rw [twoInputTriangleEndChart, dite_eq_right h]
    exact oneNodeAlignedTriangleChart_mapsTo_outerCollar i

theorem twoInputTriangleEndChart_separated :
    Pairwise fun i j ↦ Disjoint ((twoInputTriangleEndChart i).toFun '' endHalfStrip (decide (i = 0)))
      ((twoInputTriangleEndChart j).toFun '' endHalfStrip (decide (j = 0))) := by
  intro i j hij
  exact (oneNodeOuterCollar_separated hij).mono (twoInputTriangleEndChart_mapsTo_outerCollar i).image_subset
    (twoInputTriangleEndChart_mapsTo_outerCollar j).image_subset

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

def oneNodeSecondNeckPolygonData (D : StripData form) : PolygonData oneNodeSecondNeckDomain form :=
  UnaryStrip.polygonData D oneNodeSecondNeckDomain

theorem oneNodeSecondNeckPolygonData_form (D : StripData form) (z v : ℂ) (x : M) :
    (oneNodeSecondNeckPolygonData D).hamiltonianForm z x v = oneNodeSecondNeckForm D.hamiltonian z v x := by
  rw [oneNodeSecondNeckPolygonData, PolygonData.hamiltonianForm_apply, UnaryStrip.polygonData_oneForm]
  unfold oneNodeSecondNeckForm oneNodeSecondNeckTime
  rfl

/-- The second-input splice pulls the root neck form back to the fixed child neck form. -/
theorem oneNodeSecondNeckPolygonData_crossGauge (D : StripData form) (s : ℝ) (hs : 0 < s)
    {z : ℂ} (hz : z ∈ oneNodeNeckDomain.surface) (v : ℂ) (x : M) :
    (oneNodeSecondNeckPolygonData D).hamiltonianForm ((oneNodeSecondNeckGauge s hs).toFun z) x
      (fderivWithin ℝ (oneNodeSecondNeckGauge s hs).toFun closedDisc z v) =
    (oneNodeNeckPolygonData D).hamiltonianForm z x v := by
  rw [oneNodeSecondNeckPolygonData_form, oneNodeNeckPolygonData_form]
  exact oneNodeSecondNeckForm_crossGauge D.hamiltonian s hs hz v x

theorem oneNodeSecondNeckPolygonData_tangent (D : StripData form) {z : ℂ}
    (hz : z ∈ oneNodeSecondNeckDomain.surface) (hb : z ∈ discBoundary) (x : M) :
    (oneNodeSecondNeckPolygonData D).hamiltonianForm z x (Complex.I * z) = 0 := by
  let g := (normalizeUnaryDomain oneNodeSecondNeckDomain).symm
  have hg : ∀ i, g.toFun (oneNodeSecondNeckDomain.puncture i) = canonicalDomain.puncture i :=
    (normalizeUnaryDomain oneNodeSecondNeckDomain).inv_puncture
      (normalizeUnaryDomain_puncture oneNodeSecondNeckDomain)
  have hm := oneNodeSecondNeckDomain.mapsTo_surface_of_punctures g hg hz
  obtain ⟨r, hr⟩ := g.fderivWithin_boundary_tangent hb
  have hd := unaryTime_differential_automorphism oneNodeSecondNeckDomain canonicalDomain g hg hz (Complex.I * z)
  rw [hr, map_smul, StableEndHamiltonians.canonicalTime_tangent hm (g.boundary hb), smul_zero] at hd
  rw [oneNodeSecondNeckPolygonData, PolygonData.hamiltonianForm_apply, UnaryStrip.polygonData_oneForm, ← hd, zero_mul]

private def secondInputTriangleForm (P : O → O → StripData form) (X : Fin 3 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  let T := oneNodeTrianglePolygonData P X J hJ
  let R := StableEndHamiltonians.stablePolygonData normalizedTriangle (pathStripData P X) J hJ
  let N := oneNodeSecondNeckPolygonData (pathStripData P X 2)
  T.hamiltonianForm z x + secondInputWeight z • (N.hamiltonianForm z x - R.hamiltonianForm z x)

private theorem secondInputTriangleForm_smooth (P : O → O → StripData form) (X : Fin 3 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (v : ℂ) :
    ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞
      (fun p : ℂ × M ↦ secondInputTriangleForm P X J hJ p.1 p.2 v) (normalizedTriangle.surface ×ˢ univ) := by
  let S : Set (ℂ × M) := normalizedTriangle.surface ×ˢ univ
  have h : ContDiffOn ℝ ∞ secondInputWeight normalizedTriangle.surface :=
    fun _ hz ↦ (secondInputWeight_contDiffAt (contour_ne_one hz)).contDiffWithinAt
  have hw : ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ secondInputWeight p.1) S :=
    h.contMDiffOn.comp contMDiffOn_fst (fun _ hp ↦ hp.1)
  have hT := hamiltonianForm_smooth (oneNodeTrianglePolygonData P X J hJ) v
  have hR := hamiltonianForm_smooth
    (StableEndHamiltonians.stablePolygonData normalizedTriangle (pathStripData P X) J hJ) v
  have hN := (hamiltonianForm_smooth (oneNodeSecondNeckPolygonData (pathStripData P X 2)) v).mono
    (prod_mono oneNodeTriangle_surface_subset_secondNeck subset_rfl)
  exact (hT.add (hw.mul (hN.sub hR))).congr fun p _ ↦ by simp [secondInputTriangleForm, smul_eq_mul]

/-- One fixed triangle uses the same three assignments in all component roles. -/
def twoInputTrianglePolygonData (P : O → O → StripData form) (X : Fin 3 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) : PolygonData normalizedTriangle form where
  hamiltonianReal z x := secondInputTriangleForm P X J hJ z x 1
  hamiltonianImag z x := secondInputTriangleForm P X J hJ z x Complex.I
  smoothReal := secondInputTriangleForm_smooth P X J hJ 1
  smoothImag := secondInputTriangleForm_smooth P X J hJ Complex.I
  complexStructure _ := J
  smoothStructure := J.toEndomorphism.contMDiff.comp_contMDiffOn contMDiffOn_snd
  compatible _ _ := hJ
  endChart := twoInputTriangleEndChart
  separatedEnds := twoInputTriangleEndChart_separated

@[simp] theorem twoInputTrianglePolygonData_endChart (P : O → O → StripData form) (X : Fin 3 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (i : Fin 3) :
    (twoInputTrianglePolygonData P X J hJ).endChart i = twoInputTriangleEndChart i := by
  unfold twoInputTrianglePolygonData
  rfl

@[simp] theorem twoInputTrianglePolygonData_complexStructure (P : O → O → StripData form) (X : Fin 3 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (z : ℂ) :
    (twoInputTrianglePolygonData P X J hJ).complexStructure z = J := by
  unfold twoInputTrianglePolygonData
  rfl

private theorem twoInputTrianglePolygonData_form (P : O → O → StripData form) (X : Fin 3 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (z : ℂ) (x : M) :
    (twoInputTrianglePolygonData P X J hJ).hamiltonianForm z x = secondInputTriangleForm P X J hJ z x := by
  ext v
  let F := secondInputTriangleForm P X J hJ z x
  have hv : v.re • (1 : ℂ) + v.im • Complex.I = v := by
    apply Complex.ext <;> simp [Complex.real_smul]
  rw [PolygonData.hamiltonianForm_apply]
  change v.re * F 1 + v.im * F Complex.I = F v
  calc
    _ = F (v.re • (1 : ℂ) + v.im • Complex.I) := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    _ = _ := congrArg F hv

private theorem twoInputTriangleForm_eq_previous (P : O → O → StripData form) (X : Fin 3 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) {z : ℂ}
    (hz : secondInputWeight z = 0) (x : M) :
    (twoInputTrianglePolygonData P X J hJ).hamiltonianForm z x =
      (oneNodeTrianglePolygonData P X J hJ).hamiltonianForm z x := by
  simp [twoInputTrianglePolygonData_form, secondInputTriangleForm, hz]

theorem twoInputTrianglePolygonData_input_one (P : O → O → StripData form) (X : Fin 3 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) {z : ℂ}
    (hz : ‖oneNodeRootCoordinate z‖ ≤ oneNodeCayleyGap / 2) (x : M) :
    (twoInputTrianglePolygonData P X J hJ).hamiltonianForm z x =
      (oneNodeNeckPolygonData (pathStripData P X 1)).hamiltonianForm z x := by
  rw [twoInputTriangleForm_eq_previous P X J hJ (secondInputWeight_zero_on_firstCollars.1 hz),
    oneNodeTrianglePolygonData_input P X J hJ hz]

theorem twoInputTrianglePolygonData_output (P : O → O → StripData form) (X : Fin 3 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) {z : ℂ}
    (hz : 2 * oneNodeCayleyGap ≤ ‖oneNodeRootCoordinate z‖) (x : M) :
    (twoInputTrianglePolygonData P X J hJ).hamiltonianForm z x =
      (oneNodeNeckPolygonData (pathStripData P X 0)).hamiltonianForm z x := by
  rw [twoInputTriangleForm_eq_previous P X J hJ (secondInputWeight_zero_on_firstCollars.2 hz),
    oneNodeTrianglePolygonData_output P X J hJ hz]

theorem twoInputTrianglePolygonData_input_two (P : O → O → StripData form) (X : Fin 3 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) {z : ℂ}
    (hz : ‖oneNodeSecondRootCoordinate z‖ ≤ oneNodeCayleyGap / 8) (x : M) :
    (twoInputTrianglePolygonData P X J hJ).hamiltonianForm z x =
      (oneNodeSecondNeckPolygonData (pathStripData P X 2)).hamiltonianForm z x := by
  have hwide : ‖oneNodeSecondRootCoordinate z‖ ≤ oneNodeCayleyGap / 4 :=
    hz.trans (by linarith [oneNodeCayleyGap_pos])
  obtain ⟨hlo, hhi⟩ := first_weights_vanish_near_second hwide
  have hR : (oneNodeTrianglePolygonData P X J hJ).hamiltonianForm z x =
      (StableEndHamiltonians.stablePolygonData normalizedTriangle (pathStripData P X) J hJ).hamiltonianForm z x := by
    unfold oneNodeTrianglePolygonData
    exact oneNodeComponentPolygonData_external _ _ _ J hJ _ _ hlo hhi x
  rw [twoInputTrianglePolygonData_form]
  simp [secondInputTriangleForm, hR, secondInputWeight_one hz]

theorem twoInputTrianglePolygonData_tangent (P : O → O → StripData form) (X : Fin 3 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) {z : ℂ}
    (hz : z ∈ normalizedTriangle.surface) (hb : z ∈ discBoundary) (x : M) :
    (twoInputTrianglePolygonData P X J hJ).hamiltonianForm z x (Complex.I * z) = 0 := by
  simp [twoInputTrianglePolygonData_form, secondInputTriangleForm,
    oneNodeTrianglePolygonData_tangent P X J hJ hz hb x,
    oneNodeRadialTriangle_tangent (pathStripData P X) J hJ hz hb x,
    oneNodeSecondNeckPolygonData_tangent (pathStripData P X 2) (oneNodeTriangle_surface_subset_secondNeck hz) hb x]

/-- The three actual half-strips give their prescribed strip Hamiltonian and common structure. -/
theorem twoInputTrianglePolygonData_matchesEnds (P : O → O → StripData form) (X : Fin 3 → O)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (hP : ∀ a b t x, (P a b).complexStructure.tangentEndomorphism (t, x) = J.toEndomorphism x)
    (i : Fin 3) {q : ℝ × ℝ} (hq : q ∈ endHalfStrip (decide (i = 0))) (x : M) :
    let Q := twoInputTrianglePolygonData P X J hJ
    let A := Q.endChart i
    (∀ v : ℝ × ℝ, Q.hamiltonianForm (A.toFun q) x
        (fderivWithin ℝ A.toFun (endHalfStrip (decide (i = 0))) q v) =
      v.2 * (pathStripData P X i).hamiltonian (q.2, x)) ∧
    (Q.complexStructure (A.toFun q)).toEndomorphism x =
      (pathStripData P X i).complexStructure.tangentEndomorphism (q.2, x) := by
  dsimp only
  refine ⟨fun v ↦ ?_, ?_⟩
  · rw [twoInputTrianglePolygonData_endChart]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · rw [twoInputTriangleEndChart_zero,
        twoInputTrianglePolygonData_output P X J hJ (oneNodeNodalChart_child_plateau hq),
        oneNodeNeckPolygonData_form]
      exact oneNodeNodalChart_form _ 0 hq v x
    · rw [twoInputTriangleEndChart_one,
        twoInputTrianglePolygonData_input_one P X J hJ (oneNodeNodalChart_root_plateau hq),
        oneNodeNeckPolygonData_form]
      exact oneNodeNodalChart_form _ 1 hq v x
    · rw [twoInputTriangleEndChart_two,
        twoInputTrianglePolygonData_input_two P X J hJ (oneNodeSecondNodalChart_plateau hq),
        oneNodeSecondNeckPolygonData_form]
      exact oneNodeSecondNodalChart_form _ hq v x
  · rw [twoInputTrianglePolygonData_complexStructure, pathStripData_structure P J hP X i q.2 x]

end JainFirst.NativeInterface.V2
