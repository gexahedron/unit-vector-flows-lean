module

public import JainFirst.NativeInterface.V2.CommonOutputSewingCoordinates
import all JainFirst.NativeInterface.V2.CommonOutputSewingGaugeFormula
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.OneNodeSecondNodalEnd
import all JainFirst.NativeInterface.V2.OneNodeSecondInput
import all JainFirst.NativeInterface.V2.OneNodeWideCollars
import all JainFirst.Floer.SecondInputHamiltonianRegions

/-! The actual two common-source component patches, including their nodal fibres. -/

open Complex Function Metric Set TauCeti Topology
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.CommonOutputSewing

open Floer

set_option backward.isDefEq.respectTransparency false

private abbrev TotalPoint := SewingParameters 1 0 × ℂ

private def cutCondition (s : ℝ) (v : Fin 2) (z : ℂ) : Prop :=
  Fin.cases (2 * oneNodeCayleyGap * |s| < ‖oneNodeSecondRootCoordinate z‖)
    (fun _ ↦ |s| * ‖oneNodeRootCoordinate z‖ < oneNodeCayleyGap / 8) v

private def totalRegion (v : Fin 2) : Set TotalPoint :=
  {w | w.2 ∈ normalizedTriangle.surface ∧
    cutCondition (secondInputSewingDilation w.1) v w.2 ∧
    secondInputRationalDenominator (secondInputSewingDilation w.1) v w.2 ≠ 0}

private def thinCondition (v : Fin 2) (z : ℂ) : Prop :=
  Fin.cases
    (‖oneNodeSecondRootCoordinate z‖ ≤ oneNodeCayleyGap / 8 ∨
      2 * oneNodeCayleyGap ≤ ‖oneNodeSecondRootCoordinate z‖ ∨
      ‖oneNodeRootCoordinate z‖ ≤ oneNodeCayleyGap / 8)
    (fun _ ↦ 2 * oneNodeCayleyGap ≤ ‖oneNodeRootCoordinate z‖ ∨
      ‖oneNodeRootCoordinate z‖ ≤ oneNodeCayleyGap / 8 ∨
      ‖oneNodeSecondRootCoordinate z‖ ≤ oneNodeCayleyGap / 8) v

/-- The second input is sewn in the same child-output frame as the first. -/
def secondInputSewingPatch {O : Type} (X Y : Fin 3 → O) (v : Fin 2) : SewingPatch O 1 0 3 2 where
  parentLabels := ![X 0, X 1, Y 1, X 2]
  componentLabels := ![X, Y] v
  parentDomain u := (secondInputSewingChart u).val
  componentDomain _ := normalizedTriangle
  region := totalRegion v
  thin := totalRegion v ∩ {w | thinCondition v w.2}
  embed u z := secondInputRationalEmbed (secondInputSewingDilation u) v z

@[simp] theorem secondInputSewingPatch_parentLabels {O : Type} (X Y : Fin 3 → O) (v : Fin 2) :
    (secondInputSewingPatch X Y v).parentLabels = ![X 0, X 1, Y 1, X 2] := by
  unfold secondInputSewingPatch
  rfl

@[simp] theorem secondInputSewingPatch_componentLabels {O : Type} (X Y : Fin 3 → O) (v : Fin 2) :
    (secondInputSewingPatch X Y v).componentLabels = ![X, Y] v := by
  unfold secondInputSewingPatch
  rfl

@[simp] theorem secondInputSewingPatch_componentDomain {O : Type} (X Y : Fin 3 → O) (v : Fin 2)
    (u : SewingParameters 1 0) :
    (secondInputSewingPatch X Y v).componentDomain u = normalizedTriangle := by
  unfold secondInputSewingPatch
  rfl

theorem secondInputSewingPatch_parentDomain_of_positive {O : Type} (X Y : Fin 3 → O) (v : Fin 2)
    (u : SewingParameters 1 0) (hu : SewingPositive u) :
    (secondInputSewingPatch X Y v).parentDomain u =
      (secondInputParent (secondInputSewingRadius u) (secondInputSewingRadius_pos u hu)
        (secondInputSewingRadius_lt u)).val :=
  secondInputSewingChart_apply_of_positive u hu

theorem secondInputSewingPatch_region_surface {O : Type} (X Y : Fin 3 → O) (v : Fin 2)
    {w : SewingParameters 1 0 × ℂ} (hw : w ∈ (secondInputSewingPatch X Y v).region) :
    w.2 ∈ normalizedTriangle.surface :=
  (show w ∈ totalRegion v from hw).1

theorem secondInputSewingPatch_thin_subset_region {O : Type} (X Y : Fin 3 → O) (v : Fin 2) :
    (secondInputSewingPatch X Y v).thin ⊆ (secondInputSewingPatch X Y v).region :=
  inter_subset_left

theorem secondInputSewingPatch_region_iff {O : Type} (X Y : Fin 3 → O) (v : Fin 2)
    (u : SewingParameters 1 0) (hu : SewingPositive u) (z : ℂ) :
    (u, z) ∈ (secondInputSewingPatch X Y v).region ↔
      z ∈ secondInputComponentRegion (secondInputSewingRadius u)
        (secondInputSewingRadius_pos u hu) v := by
  let s := secondInputSewingDilation u
  have hs : 0 < s := secondInputSewingDilation_pos u hu
  have he : s = secondInputDilation (secondInputSewingRadius u) (secondInputSewingRadius_pos u hu) :=
    secondInputSewingDilation_eq u hu
  have hcut : (z ∈ normalizedTriangle.surface ∧ cutCondition s v z) ↔
      z ∈ secondInputComponentRegion (secondInputSewingRadius u)
        (secondInputSewingRadius_pos u hu) v := by
    fin_cases v
    · change (z ∈ normalizedTriangle.surface ∧
        2 * oneNodeCayleyGap * |s| < ‖oneNodeSecondRootCoordinate z‖) ↔ _
      rw [abs_of_pos hs, he]
      exact Iff.rfl
    · change (z ∈ normalizedTriangle.surface ∧
        |s| * ‖oneNodeRootCoordinate z‖ < oneNodeCayleyGap / 8) ↔ _
      rw [abs_of_pos hs, he]
      exact Iff.rfl
  constructor
  · intro hz
    have h : (u, z) ∈ totalRegion v := hz
    exact hcut.mp ⟨h.1, h.2.1⟩
  · intro hz
    obtain ⟨hzT, h⟩ := hcut.mpr hz
    exact ⟨hzT, h, secondInputRationalDenominator_ne_zero hs.le v hzT.1 (contour_ne_one hzT)⟩

theorem secondInputSewingPatch_eq_componentGauge {O : Type} (X Y : Fin 3 → O) (v : Fin 2)
    (u : SewingParameters 1 0) (hu : SewingPositive u) :
    EqOn ((secondInputSewingPatch X Y v).embed u)
      (secondInputComponentGauge (secondInputSewingRadius u) (secondInputSewingRadius_pos u hu)
        (secondInputSewingRadius_lt u) v).toFun normalizedTriangle.surface := by
  intro z hz
  change secondInputRationalEmbed (secondInputSewingDilation u) v z = _
  rw [secondInputSewingDilation_eq u hu]
  fin_cases v
  · exact secondInputRationalEmbed_root_eq _ _ _ hz.1 (contour_ne_one hz)
  · exact secondInputRationalEmbed_child_eq _ _ _ hz.1 (contour_ne_one hz)

private theorem secondCoordinate_ne_zero {z : ℂ} (hz : z ∈ normalizedTriangle.surface) :
    oneNodeSecondRootCoordinate z ≠ 0 := by
  intro h
  rw [secondRootCoordinate_center] at h
  have he := sub_eq_zero.mp h
  apply hz.2
  refine ⟨2, ?_⟩
  rw [triangle_puncture_2, realCayley, ← he, cayley_inverseCayley (contour_ne_one hz)]

theorem secondInputSewingPatch_nodal_region {O : Type} (X Y : Fin 3 → O) (v : Fin 2)
    {u : SewingParameters 1 0} (hu : SewingNodal u) {z : ℂ} (hz : z ∈ normalizedTriangle.surface) :
    (u, z) ∈ (secondInputSewingPatch X Y v).region := by
  change z ∈ normalizedTriangle.surface ∧ cutCondition (secondInputSewingDilation u) v z ∧
    secondInputRationalDenominator (secondInputSewingDilation u) v z ≠ 0
  rw [secondInputSewingDilation_zero hu]
  refine ⟨hz, ?_, secondInputRationalDenominator_ne_zero le_rfl v hz.1 (contour_ne_one hz)⟩
  fin_cases v
  · change 2 * oneNodeCayleyGap * |(0 : ℝ)| < ‖oneNodeSecondRootCoordinate z‖
    simpa only [abs_zero, mul_zero] using norm_pos_iff.mpr (secondCoordinate_ne_zero hz)
  · change |(0 : ℝ)| * ‖oneNodeRootCoordinate z‖ < oneNodeCayleyGap / 8
    simpa only [abs_zero, zero_mul] using div_pos oneNodeCayleyGap_pos (by norm_num : (0 : ℝ) < 8)

theorem secondInputSewingPatch_nodal_root {O : Type} (X Y : Fin 3 → O)
    {u : SewingParameters 1 0} (hu : SewingNodal u) {z : ℂ} (hz : z ∈ normalizedTriangle.surface) :
    (secondInputSewingPatch X Y 0).embed u z = z := by
  change secondInputRationalEmbed (secondInputSewingDilation u) 0 z = z
  rw [secondInputSewingDilation_zero hu]
  exact secondInputRationalEmbed_zero_root (contour_ne_one hz)

theorem secondInputSewingPatch_nodal_child {O : Type} (X Y : Fin 3 → O)
    {u : SewingParameters 1 0} (hu : SewingNodal u) (z : ℂ) :
    (secondInputSewingPatch X Y 1).embed u z = normalizedTriangle.puncture 2 := by
  change secondInputRationalEmbed (secondInputSewingDilation u) 1 z = _
  rw [secondInputSewingDilation_zero hu, secondInputRationalEmbed_zero_child]

private abbrev SurfacePoint := {w : TotalPoint // w.2 ∈ normalizedTriangle.surface}

theorem secondInputSewingPatch_isOpen_region {O : Type} (X Y : Fin 3 → O) (v : Fin 2) :
    IsOpen {w : {w : SewingParameters 1 0 × ℂ //
      w.2 ∈ ((secondInputSewingPatch X Y v).componentDomain w.1).surface} |
        w.val ∈ (secondInputSewingPatch X Y v).region} := by
  change IsOpen {w : SurfacePoint | w.val ∈ totalRegion v}
  have hs : Continuous (fun w : SurfacePoint ↦ secondInputSewingDilation w.val.1) :=
    contDiff_secondInputSewingDilation.continuous.comp (continuous_fst.comp continuous_subtype_val)
  have hsc : Continuous (fun w : SurfacePoint ↦ (secondInputSewingDilation w.val.1 : ℂ)) :=
    Complex.continuous_ofReal.comp hs
  have hU : Continuous (fun w : SurfacePoint ↦ inverseCayley w.val.2) :=
    continuous_surface_inverseCayley
  have h0 : Continuous (fun w : SurfacePoint ↦ oneNodeRootCoordinate w.val.2) :=
    hU.sub continuous_const
  have h1 : Continuous (fun w : SurfacePoint ↦ oneNodeSecondRootCoordinate w.val.2) :=
    h0.sub continuous_const
  have hcut : IsOpen {w : SurfacePoint | cutCondition (secondInputSewingDilation w.val.1) v w.val.2} := by
    fin_cases v
    · exact isOpen_lt (continuous_const.mul hs.abs) h1.norm
    · exact isOpen_lt (hs.abs.mul h0.norm) continuous_const
  have hK : Continuous (fun w : SurfacePoint ↦ ((1 + secondInputSewingDilation w.val.1 : ℝ) : ℂ) * I) :=
    (Complex.continuous_ofReal.comp (continuous_const.add hs)).mul continuous_const
  have hW : Continuous (fun w : SurfacePoint ↦ scaledUpper (secondInputSewingDilation w.val.1) v w.val.2) := by
    fin_cases v
    · exact hU.add (hsc.mul continuous_const)
    · exact continuous_const.add (hsc.mul hU)
  have hD : Continuous (fun w : SurfacePoint ↦
      secondInputRationalDenominator (secondInputSewingDilation w.val.1) v w.val.2) :=
    hW.add hK
  have heq : {w : SurfacePoint | w.val ∈ totalRegion v} =
      {w : SurfacePoint | cutCondition (secondInputSewingDilation w.val.1) v w.val.2} ∩
      {w : SurfacePoint | secondInputRationalDenominator
        (secondInputSewingDilation w.val.1) v w.val.2 ≠ 0} := by
    ext w
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨w.property, h⟩⟩
  rw [heq]
  exact hcut.inter (isOpen_ne_fun hD continuous_const)

theorem secondInputSewingPatch_contDiffOn {O : Type} (X Y : Fin 3 → O) (v : Fin 2) :
    ContDiffOn ℝ ∞ (fun w : SewingParameters 1 0 × ℂ ↦ (secondInputSewingPatch X Y v).embed w.1 w.2)
      (secondInputSewingPatch X Y v).region := by
  let g (w : TotalPoint) : ℝ × ℂ := (secondInputSewingDilation w.1, w.2)
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_secondInputSewingDilation.comp contDiff_fst).prodMk contDiff_snd
  intro w hw
  have h : w ∈ totalRegion v := hw
  have hF := contDiffAt_secondInputRationalEmbed v (p := g w) (contour_ne_one h.1) h.2.2
  exact (hF.comp w hg.contDiffAt).contDiffWithinAt

set_option maxHeartbeats 500000 in
theorem secondInputSewingPatch_positive_fibre {O : Type} (X Y : Fin 3 → O) (v : Fin 2)
    (u : SewingParameters 1 0) (hu : SewingPositive u) :
    let C := secondInputSewingPatch X Y v
    let R := {z | (u, z) ∈ C.region}
    ContDiffOn ℝ ∞ (C.embed u) R ∧ InjOn (C.embed u) R ∧
      R ⊆ (C.componentDomain u).surface ∧ MapsTo (C.embed u) R (C.parentDomain u).surface := by
  let C := secondInputSewingPatch X Y v
  let R := {z | (u, z) ∈ C.region}
  let r := secondInputSewingRadius u
  let g := secondInputComponentGauge r (secondInputSewingRadius_pos u hu) (secondInputSewingRadius_lt u) v
  have hS : R ⊆ normalizedTriangle.surface := fun _ hz ↦ secondInputSewingPatch_region_surface X Y v hz
  have hEq : EqOn (C.embed u) g.toFun R :=
    (secondInputSewingPatch_eq_componentGauge X Y v u hu).mono hS
  have hg : ContDiffOn ℝ ∞ (C.embed u) R :=
    g.contDiffOn_closedDisc.congr_mono (fun _ hz ↦ hEq hz) (fun _ hz ↦ (hS hz).1)
  change ContDiffOn ℝ ∞ (C.embed u) R ∧ InjOn (C.embed u) R ∧
    R ⊆ (C.componentDomain u).surface ∧ MapsTo (C.embed u) R (C.parentDomain u).surface
  refine ⟨hg, ?_, hS, ?_⟩
  · intro z hz w hw he
    exact g.inverse.1.injOn (hS hz).1 (hS hw).1 ((hEq hz).symm.trans (he.trans (hEq hw)))
  · intro z hz
    rw [show C.parentDomain u = _ from secondInputSewingPatch_parentDomain_of_positive X Y v u hu, hEq hz]
    exact secondInputComponent_mapsTo_parent_surface r (secondInputSewingRadius_pos u hu)
      (secondInputSewingRadius_lt u) v ((secondInputSewingPatch_region_iff X Y v u hu z).mp hz)

theorem secondInputSewingPatch_component_angles {O : Type} (X Y : Fin 3 → O) (v : Fin 2) (i : Fin 3) :
    ContDiff ℝ ∞ (fun u ↦ ((secondInputSewingPatch X Y v).componentDomain u).angle i) := by
  simp only [secondInputSewingPatch_componentDomain, contDiff_const]

theorem secondInputSewingPatch_representsVertex {O : Type} (X Y : Fin 3 → O) (v : Fin 2) :
    RepresentsVertex (secondInputSewingPatch X Y v) (twoTriangleTree 1 X Y) v :=
  ⟨rfl, oneNodeParameter 0, oneNodeParameter_nodal, rfl, fun _ ↦ rfl⟩

/-- Both patches use the same actual open chart and contain the nodal face. -/
theorem secondInputSewingPatch_coordinates {O : Type} (X Y : Fin 3 → O) (v : Fin 2) :
    (1 : ℕ) + 0 = 3 - 2 ∧
      ∃ e : OpenPartialHomeomorph (SewingParameters 1 0) (NormalizedDomain 3),
        e.source = {u | SewingPositive u} ∧
        (∀ u ∈ e.source, SewingPositive u ∧ (secondInputSewingPatch X Y v).parentDomain u = (e u).val) ∧
        ∀ u z, (u, z) ∈ (secondInputSewingPatch X Y v).region →
          (∀ i, 0 ≤ u.1 i) → u ∈ closure e.source := by
  refine ⟨rfl, secondInputSewingChart, secondInputSewingChart_source, ?_, ?_⟩
  · intro u hu
    rw [secondInputSewingChart_source] at hu
    exact ⟨hu, rfl⟩
  · intro u z _ hu
    rw [secondInputSewingChart_source]
    exact parameter_mem_closure hu

/-- The actual component image in the common sewn parent. -/
def secondInputSewingPatchImage {O : Type} (X Y : Fin 3 → O) (v : Fin 2)
    (u : SewingParameters 1 0) : Set ℂ :=
  (secondInputSewingPatch X Y v).embed u '' {z | (u, z) ∈ (secondInputSewingPatch X Y v).region}

private theorem secondInputSewingPatchImage_eq {O : Type} (X Y : Fin 3 → O) (v : Fin 2)
    (u : SewingParameters 1 0) (hu : SewingPositive u) :
    secondInputSewingPatchImage X Y v u =
      (secondInputComponentGauge (secondInputSewingRadius u) (secondInputSewingRadius_pos u hu)
        (secondInputSewingRadius_lt u) v).toFun ''
      secondInputComponentRegion (secondInputSewingRadius u) (secondInputSewingRadius_pos u hu) v := by
  have hr : {z | (u, z) ∈ (secondInputSewingPatch X Y v).region} =
      secondInputComponentRegion (secondInputSewingRadius u) (secondInputSewingRadius_pos u hu) v :=
    Set.ext (secondInputSewingPatch_region_iff X Y v u hu)
  unfold secondInputSewingPatchImage
  rw [hr]
  exact ((secondInputSewingPatch_eq_componentGauge X Y v u hu).mono
    (fun _ hz ↦ secondInputSewingPatch_region_surface X Y v
      ((secondInputSewingPatch_region_iff X Y v u hu _).mpr hz))).image_eq

theorem secondInputSewingPatch_cover {O : Type} (X Y : Fin 3 → O)
    (u : SewingParameters 1 0) (hu : SewingPositive u) :
    secondInputSewingPatchImage X Y 0 u ∪ secondInputSewingPatchImage X Y 1 u =
      ((secondInputSewingPatch X Y 0).parentDomain u).surface := by
  rw [secondInputSewingPatchImage_eq X Y 0 u hu, secondInputSewingPatchImage_eq X Y 1 u hu,
    secondInputSewingPatch_parentDomain_of_positive X Y 0 u hu]
  exact (secondInputComponentRegions_cover (secondInputSewingRadius u) (secondInputSewingRadius_pos u hu)
    (secondInputSewingRadius_lt u) (secondInputSewingRadius_dilation u hu)).symm

/-- The entire actual image overlap pulls back to the nodal thin collars
on both components. -/
theorem secondInputSewingPatch_overlap_thin {O : Type} (X Y : Fin 3 → O)
    (u : SewingParameters 1 0) (hu : SewingPositive u) {z : ℂ}
    (hz : z ∈ secondInputSewingPatchImage X Y 0 u ∩ secondInputSewingPatchImage X Y 1 u) :
    z ∈ (secondInputSewingPatch X Y 0).embed u '' {x | (u, x) ∈ (secondInputSewingPatch X Y 0).thin} ∧
    z ∈ (secondInputSewingPatch X Y 1).embed u '' {x | (u, x) ∈ (secondInputSewingPatch X Y 1).thin} := by
  obtain ⟨⟨x, hx, hxe⟩, ⟨y, hy, hye⟩⟩ := hz
  let r := secondInputSewingRadius u
  let hr := secondInputSewingRadius_pos u hu
  let hr' := secondInputSewingRadius_lt u
  let s := secondInputDilation r hr
  let R := secondInputRootGauge r hr hr'
  let C := secondInputChildGauge r hr hr'
  have hx₀ : x ∈ secondInputRootRegion r hr :=
    (secondInputSewingPatch_region_iff X Y 0 u hu x).mp hx
  have hy₁ : y ∈ secondInputChildRegion r hr :=
    (secondInputSewingPatch_region_iff X Y 1 u hu y).mp hy
  have hRx : R.toFun x = z :=
    ((secondInputSewingPatch_eq_componentGauge X Y 0 u hu) hx₀.1).symm.trans hxe
  have hCy : C.toFun y = z :=
    ((secondInputSewingPatch_eq_componentGauge X Y 1 u hu) hy₁.1).symm.trans hye
  have hrel : R.invFun (C.toFun y) = x := by
    rw [hCy, ← hRx, R.inverse.1 hx₀.1.1]
  have hn := secondInputRelativeGauge_norm r hr hr' hy₁.1.1 (contour_ne_one hy₁.1)
  change ‖oneNodeSecondRootCoordinate (R.invFun (C.toFun y))‖ = s * ‖oneNodeRootCoordinate y‖ at hn
  rw [hrel] at hn
  have hRthin : ‖oneNodeSecondRootCoordinate x‖ ≤ oneNodeCayleyGap / 8 :=
    hn.trans_lt hy₁.2 |>.le
  have hCthin : 2 * oneNodeCayleyGap ≤ ‖oneNodeRootCoordinate y‖ := by
    have hcut : 2 * oneNodeCayleyGap * s < ‖oneNodeSecondRootCoordinate x‖ := hx₀.2
    rw [hn, mul_comm (2 * oneNodeCayleyGap)] at hcut
    exact (lt_of_mul_lt_mul_left hcut (secondInputDilation_pos r hr).le).le
  exact ⟨⟨x, ⟨hx, Or.inl hRthin⟩, hxe⟩, ⟨y, ⟨hy, Or.inl hCthin⟩, hye⟩⟩

/-- Equal positive parents have the same parameter and the actual relative
disc automorphism gives the coordinate transition on the overlap. -/
theorem secondInputSewingPatch_transition {O : Type} (X Y : Fin 3 → O) (v w : Fin 2)
    (u u' : SewingParameters 1 0) (hu : SewingPositive u) (hu' : SewingPositive u')
    (he : (secondInputSewingPatch X Y v).parentDomain u =
      (secondInputSewingPatch X Y w).parentDomain u') :
    u = u' ∧ ∃ φ : DiscAutomorphism, ∀ z,
      (u, z) ∈ (secondInputSewingPatch X Y v).region →
      (u', φ.toFun z) ∈ (secondInputSewingPatch X Y w).region →
        (secondInputSewingPatch X Y v).embed u z =
          (secondInputSewingPatch X Y w).embed u' (φ.toFun z) := by
  have hp : u = u' := secondInputSewingChart.injOn
    (by rwa [secondInputSewingChart_source]) (by rwa [secondInputSewingChart_source]) (Subtype.ext he)
  subst u'
  let r := secondInputSewingRadius u
  let hr := secondInputSewingRadius_pos u hu
  let hr' := secondInputSewingRadius_lt u
  let f := secondInputComponentGauge r hr hr' v
  let g := secondInputComponentGauge r hr hr' w
  refine ⟨rfl, f.trans g.symm, ?_⟩
  intro z hz hw
  have hz' := secondInputSewingPatch_region_surface X Y v hz
  have hw' := secondInputSewingPatch_region_surface X Y w hw
  calc
    (secondInputSewingPatch X Y v).embed u z = f.toFun z :=
      secondInputSewingPatch_eq_componentGauge X Y v u hu hz'
    _ = g.toFun (g.invFun (f.toFun z)) :=
      (g.inverse.2 (f.mapsTo_closed hz'.1)).symm
    _ = (secondInputSewingPatch X Y w).embed u ((f.trans g.symm).toFun z) :=
      (secondInputSewingPatch_eq_componentGauge X Y w u hu hw').symm

end JainFirst.NativeInterface.V2.CommonOutputSewing
