module

public import JainFirst.Floer.AffinePreparedHamiltonians
public import JainFirst.Floer.AffineMarginHamiltonianBounds
public import JainFirst.Floer.AffineEndRadiiExistence
public import JainFirst.NativeInterface.V2.SewingHamiltonianGluing
import all JainFirst.Floer.AffineNeckHamiltonian
import all JainFirst.Floer.OneNodeHamiltonianCoordinates
import all JainFirst.NativeInterface.V2.AffineSpliceCuts
import all JainFirst.NativeInterface.V2.AffineSpliceMargin
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.SewingHamiltonianGluing

/-! The actual one-edge affine splice, with exact Hamiltonian agreement on both repaired cuts. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

open Floer

variable {p c : ℕ}
variable (d : Domain p) (e : Domain c) (a : Fin p) {hp : 1 ≤ p} (hc : 1 ≤ c)
  (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4)

/-- Every root puncture is represented in the joined domain. The inserted
first child input retains the position of the original node. -/
theorem mergedDomain_inv_mapsTo_root :
    MapsTo (outputFrame d).invFun (mergedDomain d e a hc r hr (hr'.trans (by norm_num))).surface d.surface :=
  fun _ hz ↦ inv_mem_surface_of_mark_image d _ _ (parent_mark_mapsTo_merged d e a hc r hr _) hz

/-- The child inverse on the joined domain avoids all original child marks. -/
theorem mergedDomain_inv_mapsTo_child :
    MapsTo (childGauge d e a hc r hr).invFun (mergedDomain d e a hc r hr (hr'.trans (by norm_num))).surface e.surface :=
  fun _ hz ↦ inv_mem_surface_of_mark_image e _ _ (child_mark_mapsTo_merged d e a hc r hr _) hz

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

private theorem neckPolygonData_form (P : StripData form) (d : Domain p) (a : Fin p) (z : ℂ) (x : M) :
    (UnaryStrip.polygonData P (affineNeckDomain d a)).hamiltonianForm z x =
      affineNeckCovector P.hamiltonian d a z x := by
  ext w
  rw [PolygonData.hamiltonianForm_apply, UnaryStrip.polygonData_oneForm, affineNeckCovector, smul_apply, smul_eq_mul]
  exact mul_comm _ _

variable (R : AffineEndRadii d hp) (C : AffineEndRadii e hc)
  (P : Fin (p + 1) → StripData form) (Q : Fin (c + 1) → StripData form)
  (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)

/-- The two transported covectors with their common neck counted once. -/
def marginSewnHamiltonianForm (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  sewingImageHamiltonianForm (R.polygonData P J hJ) (outputFrame d) z x +
  sewingImageHamiltonianForm (C.polygonData Q J hJ) (childGauge d e a hc r hr) z x -
  sewingImageHamiltonianForm (UnaryStrip.polygonData (P a.succ) (affineNeckDomain d a)) (outputFrame d) z x

theorem marginSewnHamiltonianForm_smooth (v : ℂ) :
    ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (fun q : ℂ × M ↦ marginSewnHamiltonianForm d e a hc r hr R C P Q J hJ q.1 q.2 v)
      ((mergedDomain d e a hc r hr (hr'.trans (by norm_num))).surface ×ˢ univ) := by
  have hR := hamiltonianForm_pullback_smooth (R.polygonData P J hJ) (outputFrame d).symm
    (mergedDomain_inv_mapsTo_root d e a hc r hr hr') v
  have hC := hamiltonianForm_pullback_smooth (C.polygonData Q J hJ) (childGauge d e a hc r hr).symm
    (mergedDomain_inv_mapsTo_child d e a hc r hr hr') v
  have hN := hamiltonianForm_pullback_smooth (UnaryStrip.polygonData (P a.succ) (affineNeckDomain d a))
    (outputFrame d).symm (fun _ h ↦ surface_subset_affineNeck d a (mergedDomain_inv_mapsTo_root d e a hc r hr hr' h)) v
  exact ((hR.add hC).sub hN).congr fun q _ ↦ by
    simp [marginSewnHamiltonianForm, sewingImageHamiltonianForm, DiscAutomorphism.symm]

include hr' in
/-- Exact agreement on the entire repaired root cut. -/
theorem marginSewnHamiltonianForm_root (hpair : Q 0 = P a.succ)
    (hC : ∀ j, 2 * C.input j ≤ childInputMargin d e a hc) {z : ℂ} (hz : z ∈ parentCutWithMargin d a r)
    (x : M) (v : ℂ) :
    marginSewnHamiltonianForm d e a hc r hr R C P Q J hJ ((outputFrame d).toFun z) x
      (fderivWithin ℝ (outputFrame d).toFun closedDisc z v) = (R.polygonData P J hJ).hamiltonianForm z x v := by
  let G := outputFrame d
  let F := childGauge d e a hc r hr
  let y := G.toFun z
  let w := fderivWithin ℝ G.toFun closedDisc z v
  have hyS := parentCut_mapsTo d e a hc r hr hr' (parentCutWithMargin_subset d a r hr hz)
  have hy : y ∈ closedDisc := hyS.1
  have hw := mergedDomain_inv_mapsTo_child d e a hc r hr hr' hyS
  have hO : innerRadiusWithMargin d a r < ‖rootOffset d a r (F.toFun (F.invFun y))‖ := by
    rw [F.inverse.2 hy]
    exact hz.2
  have hplateau (j : Fin c) : 2 * C.input j ≤ ‖outputHalfPlaneCoordinate e (F.invFun y) - (finiteCoordinate e j : ℂ)‖ :=
    (hC j).trans (childInputMargin_lt_of_rootCut d e a hc r hr j hw hO).le
  have hEq : sewingImageHamiltonianForm (C.polygonData Q J hJ) F y x w =
      sewingImageHamiltonianForm (UnaryStrip.polygonData (P a.succ) (affineNeckDomain d a)) G y x w := by
    change (C.polygonData Q J hJ).hamiltonianForm (F.invFun y) x (fderivWithin ℝ F.invFun closedDisc y w) =
      (UnaryStrip.polygonData (P a.succ) (affineNeckDomain d a)).hamiltonianForm (G.invFun y) x
        (fderivWithin ℝ G.invFun closedDisc y w)
    rw [C.polygonData_form, C.preparedForm_exterior Q x hplateau, hpair, neckPolygonData_form]
    symm
    have h := affineRelativeChildGauge_neckForm (P a.succ).hamiltonian d e a hc r hr
      (surface_subset_affineNeck e ⟨0,hc⟩ hw) (fderivWithin ℝ F.invFun closedDisc y w) x
    change affineNeckCovector (P a.succ).hamiltonian d a ((F.trans G.symm).toFun (F.invFun y)) x
      (fderivWithin ℝ (F.trans G.symm).toFun closedDisc (F.invFun y)
        (fderivWithin ℝ F.invFun closedDisc y w)) = _ at h
    rwa [on_image_transition hy, on_image_transition_derivative F G hy w] at h
  change marginSewnHamiltonianForm d e a hc r hr R C P Q J hJ y x w = _
  rw [marginSewnHamiltonianForm, sub_apply, add_apply, hEq, add_sub_cancel_right]
  change (R.polygonData P J hJ).hamiltonianForm (G.invFun (G.toFun z)) x
    (fderivWithin ℝ G.invFun closedDisc (G.toFun z) (fderivWithin ℝ G.toFun closedDisc z v)) = _
  rw [G.inverse.1 hz.1.1, inverse_differential G hz.1.1 v]

/-- Exact agreement on the entire outer child cut. -/
theorem marginSewnHamiltonianForm_child (hR : outerRadius d a r + innerRadius d a r ≤ R.input a)
    {z : ℂ} (hz : z ∈ childCut d e a hc r hr) (x : M) (v : ℂ) :
    marginSewnHamiltonianForm d e a hc r hr R C P Q J hJ ((childGauge d e a hc r hr).toFun z) x
      (fderivWithin ℝ (childGauge d e a hc r hr).toFun closedDisc z v) = (C.polygonData Q J hJ).hamiltonianForm z x v := by
  let G := outputFrame d
  let F := childGauge d e a hc r hr
  let y := F.toFun z
  let w := fderivWithin ℝ F.toFun closedDisc z v
  have hplateau : ‖outputHalfPlaneCoordinate d (G.invFun y) - (finiteCoordinate d a : ℂ)‖ ≤ R.input a :=
    (rootNodeCoordinate_lt_of_childCut d e a hc r hr hz).le.trans hR
  have hEq : sewingImageHamiltonianForm (R.polygonData P J hJ) G y x w =
      sewingImageHamiltonianForm (UnaryStrip.polygonData (P a.succ) (affineNeckDomain d a)) G y x w := by
    change (R.polygonData P J hJ).hamiltonianForm (G.invFun y) x (fderivWithin ℝ G.invFun closedDisc y w) =
      (UnaryStrip.polygonData (P a.succ) (affineNeckDomain d a)).hamiltonianForm (G.invFun y) x
        (fderivWithin ℝ G.invFun closedDisc y w)
    rw [R.polygonData_form, R.preparedForm_input P a x hplateau, neckPolygonData_form]
  change marginSewnHamiltonianForm d e a hc r hr R C P Q J hJ y x w = _
  rw [marginSewnHamiltonianForm, sub_apply, add_apply, hEq, add_sub_cancel_left]
  change (C.polygonData Q J hJ).hamiltonianForm (F.invFun (F.toFun z)) x
    (fderivWithin ℝ F.invFun closedDisc (F.toFun z) (fderivWithin ℝ F.toFun closedDisc z v)) = _
  rw [F.inverse.1 hz.1.1, inverse_differential F hz.1.1 v]

end JainFirst.NativeInterface.V2.MarkedAffineSplice
