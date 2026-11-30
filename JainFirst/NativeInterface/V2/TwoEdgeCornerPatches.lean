module

public import JainFirst.NativeInterface.V2.TwoEdgeCornerChart
import all JainFirst.NativeInterface.V2.TwoEdgeCornerChart
import all JainFirst.NativeInterface.V2.TwoEdgeCorner
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.OneNodeSecondInput
import all JainFirst.NativeInterface.V2.QuadrilateralReflection
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Polygon

/-!
The root cut is the intersection of the two one-node root cuts. Each
child retains its original one-node region and collar. Their images use
the same five-marked parent and cover its whole punctured surface.
-/

open Complex Filter Function Metric Set TauCeti Topology
open scoped ComplexConjugate ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.TwoEdgeCorner

open Floer

set_option backward.isDefEq.respectTransparency false

private abbrev StarPoint := SewingParameters 2 0 × ℂ

private def edgeParameter (e : Fin 2) (p : SewingParameters 2 0) : SewingParameters 1 0 :=
  oneNodeParameter (p.1 e)

private def edgePoint (e : Fin 2) (w : StarPoint) : SewingParameters 1 0 × ℂ :=
  (edgeParameter e w.1, w.2)

private theorem edgeParameter_positive {p : SewingParameters 2 0} (hp : SewingPositive p) (e : Fin 2) :
    SewingPositive (edgeParameter e p) := fun _ ↦ hp e

private theorem edgeParameter_nodal {p : SewingParameters 2 0} (hp : SewingNodal p) (e : Fin 2) :
    SewingNodal (edgeParameter e p) := fun _ ↦ hp e

private theorem contDiff_edgePoint (e : Fin 2) : ContDiff ℝ ∞ (edgePoint e) := by
  have h : ContDiff ℝ ∞ (fun w : StarPoint ↦ w.1.1 e) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) e).comp (contDiff_fst.comp contDiff_fst)
  exact ((contDiff_pi.mpr fun _ : Fin 1 ↦ h).prodMk contDiff_const).prodMk contDiff_snd

private def leftRadius (z : ℂ) : ℝ := ‖realOffset z‖
private def rightRadius (z : ℂ) : ℝ := ‖realOffset (conj z)‖

private theorem inverseCayley_conjugate (z : ℂ) :
    inverseCayley (conj z) = -conj (inverseCayley z) := by
  unfold inverseCayley
  simp only [map_div₀, map_mul, conj_I, map_add, map_one, map_sub, neg_mul, neg_div, neg_neg]

private theorem rightRadius_eq (z : ℂ) : rightRadius z = ‖inverseCayley z - (b : ℂ)‖ := by
  rw [rightRadius, realOffset, inverseCayley_conjugate, ← norm_neg]
  rw [show -(-conj (inverseCayley z) - (a : ℂ)) = conj (inverseCayley z - (b : ℂ)) by
    rw [map_sub, conj_ofReal, b_eq_neg_a, ofReal_neg]
    ring, Complex.norm_conj]

private theorem rightRadius_conj (z : ℂ) : rightRadius (conj z) = leftRadius z := by
  simp only [rightRadius, leftRadius, conj_conj]

private theorem separation_le_radius_sum (z : ℂ) : separation ≤ leftRadius z + rightRadius z := by
  have h := dist_triangle (a : ℂ) (inverseCayley z) (b : ℂ)
  rw [dist_comm (a : ℂ) (inverseCayley z), dist_comm (a : ℂ) (b : ℂ), dist_eq_norm,
    ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr a_lt_b), dist_eq_norm,
    dist_eq_norm, ← rightRadius_eq] at h
  exact h

private theorem leftRadius_realCayley (x : ℝ) : leftRadius (realCayley x) = |x - a| :=
  norm_realOffset_realCayley x

private theorem rightRadius_realCayley (x : ℝ) : rightRadius (realCayley x) = |x - b| := by
  rw [rightRadius_eq, realCayley, inverseCayley_cayley (show 0 ≤ (x : ℂ).im by simp),
    ← ofReal_sub, norm_real, Real.norm_eq_abs]

private theorem cut_lt_half (p : SewingParameters 2 0) (e : Fin 2) :
    2 * separation * scale p e < separation / 2 := by
  have h := mul_lt_mul_of_pos_left (scale_lt p e) (show 0 < 2 * separation by positivity [separation_pos])
  linarith

private theorem parent_surface_eq_intersection {p : SewingParameters 2 0} (hp : SewingPositive p) :
    (parentDomain p).surface = (leftMergedDomain (p.1 0)).surface ∩ (rightMergedDomain (p.1 1)).surface := by
  let d := normalizedParent p
  have hL : (leftQuadrilateral d).val = leftMergedDomain (p.1 0) :=
    congrArg Subtype.val (leftQuadrilateral_parent hp)
  have hR : (rightQuadrilateral d).val = rightMergedDomain (p.1 1) :=
    congrArg Subtype.val (rightQuadrilateral_parent hp)
  rw [← hL, ← hR]
  ext z
  change (z ∈ closedDisc ∧ z ∉ range d.val.puncture) ↔
    (z ∈ closedDisc ∧ z ∉ range (leftQuadrilateral d).val.puncture) ∧
    (z ∈ closedDisc ∧ z ∉ range (rightQuadrilateral d).val.puncture)
  constructor
  · intro hz
    exact ⟨⟨hz.1, fun ⟨i, hi⟩ ↦ hz.2 ⟨leftIndices i, hi⟩⟩,
      ⟨hz.1, fun ⟨i, hi⟩ ↦ hz.2 ⟨rightIndices i, hi⟩⟩⟩
  · rintro ⟨hL, hR⟩
    refine ⟨hL.1, ?_⟩
    rintro ⟨i, hi⟩
    fin_cases i
    · exact hL.2 ⟨0, hi⟩
    · exact hL.2 ⟨1, hi⟩
    · exact hL.2 ⟨2, hi⟩
    · exact hR.2 ⟨2, hi⟩
    · exact hL.2 ⟨3, hi⟩

private theorem leftSurface_near_left {p : SewingParameters 2 0} (hp : SewingPositive p)
    {z : ℂ} (hz : z ∈ (leftMergedDomain (p.1 0)).surface)
    (hcut : leftRadius z < separation / 2) : z ∈ (parentDomain p).surface := by
  let d := normalizedParent p
  have hL : (leftQuadrilateral d).val = leftMergedDomain (p.1 0) :=
    congrArg Subtype.val (leftQuadrilateral_parent hp)
  rw [← hL] at hz
  refine ⟨hz.1, ?_⟩
  rintro ⟨i, hi⟩
  fin_cases i
  · exact hz.2 ⟨0, hi⟩
  · exact hz.2 ⟨1, hi⟩
  · exact hz.2 ⟨2, hi⟩
  · change (parentDomain p).puncture 3 = z at hi
    rw [parentDomain_positive hp, pentagon_puncture_3] at hi
    rw [← hi, leftRadius_realCayley, movingRight] at hcut
    have ht := mul_lt_mul_of_pos_right (scale_lt p 1) separation_pos
    have hab : separation = b - a := rfl
    have hdiff : 0 < b - scale p 1 * separation - a := by linarith [separation_pos]
    rw [abs_of_pos hdiff] at hcut
    linarith [separation_pos]
  · exact hz.2 ⟨3, hi⟩

private theorem rightSurface_near_right {p : SewingParameters 2 0} (hp : SewingPositive p)
    {z : ℂ} (hz : z ∈ (rightMergedDomain (p.1 1)).surface)
    (hcut : rightRadius z < separation / 2) : z ∈ (parentDomain p).surface := by
  let d := normalizedParent p
  have hR : (rightQuadrilateral d).val = rightMergedDomain (p.1 1) :=
    congrArg Subtype.val (rightQuadrilateral_parent hp)
  rw [← hR] at hz
  refine ⟨hz.1, ?_⟩
  rintro ⟨i, hi⟩
  fin_cases i
  · exact hz.2 ⟨0, hi⟩
  · exact hz.2 ⟨1, hi⟩
  · change (parentDomain p).puncture 2 = z at hi
    rw [parentDomain_positive hp, pentagon_puncture_2] at hi
    rw [← hi, rightRadius_realCayley, movingMark] at hcut
    have hs := mul_lt_mul_of_pos_right (scale_lt p 0) separation_pos
    have hab : separation = b - a := rfl
    have hdiff : a + scale p 0 * separation - b < 0 := by linarith [separation_pos]
    rw [abs_of_neg hdiff] at hcut
    linarith [separation_pos]
  · exact hz.2 ⟨2, hi⟩
  · exact hz.2 ⟨3, hi⟩

private def starRootRegion {O : Type} (X Y Z : Fin 3 → O) : Set StarPoint :=
  edgePoint 0 ⁻¹' (oneNodeSewingPatch X Y 0).region ∩ edgePoint 1 ⁻¹' (oneNodeSecondSewingPatch X Z 0).region

/-- The three actual cut patches of the star. Both child embeddings use the
same parent pentagon and the root embedding is the identity. -/
def patch {O : Type} (X Y Z : Fin 3 → O) (v : Fin 3) : SewingPatch O 2 0 4 2 where
  parentLabels := parentLabels X Y Z
  componentLabels := ![X, Y, Z] v
  parentDomain := parentDomain
  componentDomain _ := normalizedTriangle
  region := Fin.cases (starRootRegion X Y Z)
    (fun e ↦ Fin.cases (edgePoint 0 ⁻¹' (oneNodeSewingPatch X Y 1).region)
      (fun _ ↦ edgePoint 1 ⁻¹' (oneNodeSecondSewingPatch X Z 1).region) e) v
  thin := Fin.cases (starRootRegion X Y Z ∩ {w | leftRadius w.2 ≤ separation / 2 ∨
      rightRadius w.2 ≤ separation / 2 ∨ 2 * separation ≤ leftRadius w.2})
    (fun e ↦ Fin.cases (edgePoint 0 ⁻¹' (oneNodeSewingPatch X Y 1).thin)
      (fun _ ↦ edgePoint 1 ⁻¹' (oneNodeSecondSewingPatch X Z 1).thin) e) v
  embed := Fin.cases (fun _ z ↦ z)
    (fun e ↦ Fin.cases (fun p z ↦ (oneNodeSewingPatch X Y 1).embed (edgeParameter 0 p) z)
      (fun _ p z ↦ (oneNodeSecondSewingPatch X Z 1).embed (edgeParameter 1 p) z) e) v

theorem patch_representsVertex {O : Type} (X Y Z : Fin 3 → O) (v : Fin 3) :
    RepresentsVertex (patch X Y Z v) (tree X Y Z) v :=
  ⟨rfl, parameter 0 0, fun e ↦ by fin_cases e <;> rfl, rfl, fun _ ↦ rfl⟩

theorem patch_thin_subset_region {O : Type} (X Y Z : Fin 3 → O) (v : Fin 3) :
    (patch X Y Z v).thin ⊆ (patch X Y Z v).region := by
  fin_cases v
  · exact inter_subset_left
  · exact preimage_mono (oneNodeSewingPatch_thin_subset_region X Y 1)
  · exact preimage_mono (oneNodeSecondSewingPatch_geometry X Z 1).2.1

theorem patch_nodal_region {O : Type} (X Y Z : Fin 3 → O) (v : Fin 3)
    {p : SewingParameters 2 0} (hp : SewingNodal p) :
    ∀ z ∈ normalizedTriangle.surface, (p, z) ∈ (patch X Y Z v).region := by
  intro z hz
  fin_cases v
  · exact ⟨oneNodeSewingPatch_nodal_region X Y 0 (edgeParameter_nodal hp 0) z hz,
      (oneNodeSecondSewingPatch_geometry X Z 0).2.2.1 _ (edgeParameter_nodal hp 1) z hz⟩
  · exact oneNodeSewingPatch_nodal_region X Y 1 (edgeParameter_nodal hp 0) z hz
  · exact (oneNodeSecondSewingPatch_geometry X Z 1).2.2.1 _ (edgeParameter_nodal hp 1) z hz

theorem patch_region_surface {O : Type} (X Y Z : Fin 3 → O) (v : Fin 3)
    (p : SewingParameters 2 0) :
    {z | (p, z) ∈ (patch X Y Z v).region} ⊆ normalizedTriangle.surface := by
  intro z hz
  fin_cases v
  · exact oneNodeSewingPatch_region_surface X Y 0 (p := edgeParameter 0 p) hz.1
  · exact oneNodeSewingPatch_region_surface X Y 1 (p := edgeParameter 0 p) hz
  · exact secondPatch_region_surface X Z 1 (p := edgeParameter 1 p) hz

theorem patch_eq_gauge {O : Type} (X Y Z : Fin 3 → O) (v : Fin 3)
    {p : SewingParameters 2 0} (hp : SewingPositive p) :
    EqOn ((patch X Y Z v).embed p) (sewingGauge v p).toFun
      {z | (p, z) ∈ (patch X Y Z v).region} := by
  intro z hz
  rw [sewingGauge, dite_eq_left hp]
  fin_cases v
  · rfl
  · have h := oneNodeSewingPatch_eq_gauge X Y 1 (edgeParameter_positive hp 0) hz
    rwa [oneNodeSewingGauge, dite_eq_left (edgeParameter_positive hp 0)] at h
  · have h := oneNodeSecondSewingPatch_eq_gauge X Z 1 (edgeParameter_positive hp 1) hz
    rwa [oneNodeSecondGauge, oneNodeSewingGauge, dite_eq_left (edgeParameter_positive hp 1)] at h

/-- The image of one cut chart at a fixed sewing parameter. -/
def patchImage {O : Type} (X Y Z : Fin 3 → O) (v : Fin 3) (p : SewingParameters 2 0) : Set ℂ :=
  (patch X Y Z v).embed p '' {z | (p, z) ∈ (patch X Y Z v).region}

private theorem secondPatchImage_iff {O : Type} (X Z : Fin 3 → O) (v : Fin 2)
    {q : SewingParameters 1 0} (hq : SewingPositive q) {z : ℂ} :
    z ∈ oneNodeSecondSewingPatchImage X Z v q ↔ z ∈ (oneNodeSecondParentDomain q).surface ∧
      (Fin.cases (2 * separation * scaleAt q < rightRadius z)
        (fun _ ↦ rightRadius z < separation / 2) v) := by
  rw [oneNodeSecondSewingPatchImage_eq]
  change _ ↔ z ∈ (reflectQuadrilateral ⟨oneNodeParentDomain q, oneNodeParentDomain_normalized q⟩).val.surface ∧ _
  rw [← reflectQuadrilateral_image_surface]
  have h (S : Set ℂ) : z ∈ (conj : ℂ → ℂ) '' S ↔ conj z ∈ S := by
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa only [conj_conj] using hw
    · intro hz
      exact ⟨conj z, hz, conj_conj z⟩
  rw [h, h]
  fin_cases v
  · exact rootImage_iff _ _ hq
  · exact childImage_iff _ _ hq

private theorem rootPatchImage_iff {O : Type} (X Y Z : Fin 3 → O)
    {p : SewingParameters 2 0} (hp : SewingPositive p) {z : ℂ} :
    z ∈ patchImage X Y Z 0 p ↔ z ∈ (parentDomain p).surface ∧
      2 * separation * scale p 0 < leftRadius z ∧ 2 * separation * scale p 1 < rightRadius z := by
  have hL : z ∈ oneNodeSewingPatchImage X Y 0 (edgeParameter 0 p) ↔
      z ∈ (leftMergedDomain (p.1 0)).surface ∧ 2 * separation * scale p 0 < leftRadius z :=
    rootImage_iff X Y (edgeParameter_positive hp 0)
  have hR : z ∈ oneNodeSecondSewingPatchImage X Z 0 (edgeParameter 1 p) ↔
      z ∈ (rightMergedDomain (p.1 1)).surface ∧ 2 * separation * scale p 1 < rightRadius z :=
    secondPatchImage_iff X Z 0 (edgeParameter_positive hp 1)
  have heq : z ∈ patchImage X Y Z 0 p ↔
      z ∈ oneNodeSewingPatchImage X Y 0 (edgeParameter 0 p) ∧
      z ∈ oneNodeSecondSewingPatchImage X Z 0 (edgeParameter 1 p) := by
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw.1, rfl⟩, ⟨w, hw.2, by change conj (conj w) = w; exact conj_conj w⟩⟩
    · rintro ⟨⟨x, hx, he⟩, ⟨y, hy, hf⟩⟩
      change x = z at he
      change conj (conj y) = z at hf
      rw [conj_conj] at hf
      exact ⟨z, ⟨he ▸ hx, hf ▸ hy⟩, rfl⟩
  rw [heq, hL, hR, parent_surface_eq_intersection hp, mem_inter_iff]
  tauto

private theorem leftPatchImage_iff {O : Type} (X Y Z : Fin 3 → O)
    {p : SewingParameters 2 0} (hp : SewingPositive p) {z : ℂ} :
    z ∈ patchImage X Y Z 1 p ↔ z ∈ (parentDomain p).surface ∧ leftRadius z < separation / 2 := by
  change z ∈ oneNodeSewingPatchImage X Y 1 (edgeParameter 0 p) ↔ _
  rw [childImage_iff X Y (edgeParameter_positive hp 0)]
  constructor
  · exact fun h ↦ ⟨leftSurface_near_left hp h.1 h.2, h.2⟩
  · rintro ⟨hz, hcut⟩
    rw [parent_surface_eq_intersection hp] at hz
    exact ⟨hz.1, hcut⟩

private theorem rightPatchImage_iff {O : Type} (X Y Z : Fin 3 → O)
    {p : SewingParameters 2 0} (hp : SewingPositive p) {z : ℂ} :
    z ∈ patchImage X Y Z 2 p ↔ z ∈ (parentDomain p).surface ∧ rightRadius z < separation / 2 := by
  change z ∈ oneNodeSecondSewingPatchImage X Z 1 (edgeParameter 1 p) ↔ _
  rw [secondPatchImage_iff X Z 1 (edgeParameter_positive hp 1)]
  constructor
  · exact fun h ↦ ⟨rightSurface_near_right hp h.1 h.2, h.2⟩
  · rintro ⟨hz, hcut⟩
    rw [parent_surface_eq_intersection hp] at hz
    exact ⟨hz.2, hcut⟩

/-- The three component inclusions cover every point of the positive
pentagon, including every open boundary arc. -/
theorem patchImage_covers {O : Type} (X Y Z : Fin 3 → O)
    {p : SewingParameters 2 0} (hp : SewingPositive p) :
    patchImage X Y Z 0 p ∪ patchImage X Y Z 1 p ∪ patchImage X Y Z 2 p = (parentDomain p).surface := by
  ext z
  rw [mem_union, mem_union, rootPatchImage_iff X Y Z hp, leftPatchImage_iff X Y Z hp, rightPatchImage_iff X Y Z hp]
  constructor
  · rintro ((h | h) | h) <;> exact h.1
  · intro hz
    by_cases hl : 2 * separation * scale p 0 < leftRadius z
    · by_cases hr : 2 * separation * scale p 1 < rightRadius z
      · exact Or.inl (Or.inl ⟨hz, hl, hr⟩)
      · exact Or.inr ⟨hz, (le_of_not_gt hr).trans_lt (cut_lt_half p 1)⟩
    · exact Or.inl (Or.inr ⟨hz, (le_of_not_gt hl).trans_lt (cut_lt_half p 0)⟩)

theorem patchImage_children_disjoint {O : Type} (X Y Z : Fin 3 → O)
    {p : SewingParameters 2 0} (hp : SewingPositive p) :
    Disjoint (patchImage X Y Z 1 p) (patchImage X Y Z 2 p) := by
  rw [Set.disjoint_left]
  intro z hzL hzR
  have hL := ((leftPatchImage_iff X Y Z hp).mp hzL).2
  have hR := ((rightPatchImage_iff X Y Z hp).mp hzR).2
  linarith [separation_le_radius_sum z]

theorem patch_mapsTo {O : Type} (X Y Z : Fin 3 → O) (v : Fin 3)
    {p : SewingParameters 2 0} (hp : SewingPositive p) :
    MapsTo ((patch X Y Z v).embed p)
      {z | (p, z) ∈ (patch X Y Z v).region} (parentDomain p).surface := by
  intro z hz
  have h : (patch X Y Z v).embed p z ∈ patchImage X Y Z v p := ⟨z, hz, rfl⟩
  fin_cases v
  · exact ((rootPatchImage_iff X Y Z hp).mp h).1
  · exact ((leftPatchImage_iff X Y Z hp).mp h).1
  · exact ((rightPatchImage_iff X Y Z hp).mp h).1

theorem patch_injOn {O : Type} (X Y Z : Fin 3 → O) (v : Fin 3)
    {p : SewingParameters 2 0} (hp : SewingPositive p) :
    InjOn ((patch X Y Z v).embed p) {z | (p, z) ∈ (patch X Y Z v).region} := by
  intro z hz w hw heq
  rw [patch_eq_gauge X Y Z v hp hz, patch_eq_gauge X Y Z v hp hw] at heq
  exact (sewingGauge v p).inverse.1.injOn
    (patch_region_surface X Y Z v p hz).1 (patch_region_surface X Y Z v p hw).1 heq

theorem patch_isOpen_region {O : Type} (X Y Z : Fin 3 → O) (v : Fin 3) :
    IsOpen {w : {w : SewingParameters 2 0 × ℂ // w.2 ∈ normalizedTriangle.surface} |
      w.val ∈ (patch X Y Z v).region} := by
  let f (e : Fin 2) (w : {w : StarPoint // w.2 ∈ normalizedTriangle.surface}) : SurfacePoint :=
    ⟨edgePoint e w.val, w.property⟩
  have hc (e : Fin 2) : Continuous (f e) :=
    ((contDiff_edgePoint e).continuous.comp continuous_subtype_val).subtype_mk _
  fin_cases v
  · exact ((oneNodeSewingPatch_isOpen_region X Y 0).preimage (hc 0)).inter
      ((secondPatch_isOpen X Z 0).preimage (hc 1))
  · exact (oneNodeSewingPatch_isOpen_region X Y 1).preimage (hc 0)
  · exact (secondPatch_isOpen X Z 1).preimage (hc 1)

theorem patch_contDiffOn {O : Type} (X Y Z : Fin 3 → O) (v : Fin 3) :
    ContDiffOn ℝ ∞ (fun w : SewingParameters 2 0 × ℂ ↦ (patch X Y Z v).embed w.1 w.2) (patch X Y Z v).region := by
  fin_cases v
  · exact contDiff_snd.contDiffOn
  · let C := oneNodeSewingPatch X Y 1
    change ContDiffOn ℝ ∞ ((fun w : SewingParameters 1 0 × ℂ ↦ C.embed w.1 w.2) ∘ edgePoint 0)
      (edgePoint 0 ⁻¹' C.region)
    have hmap : MapsTo (edgePoint 0) (edgePoint 0 ⁻¹' C.region) C.region := fun _ hw ↦ hw
    exact (oneNodeSewingPatch_contDiffOn X Y 1).comp (contDiff_edgePoint 0).contDiffOn hmap
  · let C := oneNodeSecondSewingPatch X Z 1
    change ContDiffOn ℝ ∞ ((fun w : SewingParameters 1 0 × ℂ ↦ C.embed w.1 w.2) ∘ edgePoint 1)
      (edgePoint 1 ⁻¹' C.region)
    have hmap : MapsTo (edgePoint 1) (edgePoint 1 ⁻¹' C.region) C.region := fun _ hw ↦ hw
    exact (secondPatch_contDiffOn X Z 1).comp (contDiff_edgePoint 1).contDiffOn hmap

/-- The geometry clauses are verified with the actual common parent, including
the positive embeddings and the open total-space cut regions. -/
theorem patch_geometry {O : Type} (X Y Z : Fin 3 → O) (v : Fin 3) :
    let C := patch X Y Z v
    (∀ p, SewingPositive p →
      ContDiffOn ℝ ∞ (C.embed p) {z | (p, z) ∈ C.region} ∧
      InjOn (C.embed p) {z | (p, z) ∈ C.region} ∧
      {z | (p, z) ∈ C.region} ⊆ (C.componentDomain p).surface ∧
      MapsTo (C.embed p) {z | (p, z) ∈ C.region} (C.parentDomain p).surface) ∧
    C.thin ⊆ C.region ∧
    (∀ p, SewingNodal p → ∀ z ∈ (C.componentDomain p).surface, (p, z) ∈ C.region) ∧
    IsOpen {w : {w : SewingParameters 2 0 × ℂ // w.2 ∈ (C.componentDomain w.1).surface} | w.val ∈ C.region} ∧
    ContDiffOn ℝ ∞ (fun w : SewingParameters 2 0 × ℂ ↦ C.embed w.1 w.2) C.region ∧
    (∀ i, ContDiff ℝ ∞ (fun p ↦ (C.componentDomain p).angle i)) ∧
    ∀ p, SewingPositive p → ∃ φ : DiscAutomorphism, EqOn (C.embed p) φ.toFun {z | (p, z) ∈ C.region} := by
  dsimp only
  refine ⟨fun p hp ↦ ⟨?_, patch_injOn X Y Z v hp, patch_region_surface X Y Z v p,
    patch_mapsTo X Y Z v hp⟩, patch_thin_subset_region X Y Z v,
    fun _ hp ↦ patch_nodal_region X Y Z v hp, patch_isOpen_region X Y Z v,
    patch_contDiffOn X Y Z v, fun _ ↦ contDiff_const,
    fun p hp ↦ ⟨sewingGauge v p, patch_eq_gauge X Y Z v hp⟩⟩
  have h : ContDiff ℝ ∞ (fun z : ℂ ↦ (p, z)) := contDiff_const.prodMk contDiff_id
  exact (patch_contDiffOn X Y Z v).comp h.contDiffOn fun _ hz ↦ hz

/-- All three patches use the checked two-parameter chart and its entire
nonnegative corner. -/
theorem patch_coordinates {O : Type} (X Y Z : Fin 3 → O) (v : Fin 3) :
    (2 : ℕ) + 0 = 4 - 2 ∧
    ∃ f : OpenPartialHomeomorph (SewingParameters 2 0) (NormalizedDomain 4),
      f.source = {p | SewingPositive p} ∧
      (∀ p ∈ f.source, SewingPositive p ∧ (patch X Y Z v).parentDomain p = (f p).val) ∧
      ∀ p z, (p, z) ∈ (patch X Y Z v).region →
        (∀ i, 0 ≤ p.1 i) → p ∈ closure f.source := by
  refine ⟨rfl, sewingChart, sewingChart_source, ?_, fun p _ _ hp ↦ sewingChart_nonnegative_mem_closure p hp⟩
  intro p hp
  rw [sewingChart_source] at hp
  exact ⟨hp, (sewingChart_value p).symm⟩

private theorem leftGauge_radius {p : SewingParameters 2 0} (hp : SewingPositive p)
    {w : ℂ} (hw : w ∈ normalizedTriangle.surface) :
    leftRadius ((sewingGauge 1 p).toFun w) = scale p 0 * leftRadius w := by
  rw [sewingGauge, dite_eq_left hp]
  change ‖realOffset ((oneNodeChildGauge (scale p 0) (scale_pos hp 0)).toFun w)‖ = _
  rw [childGauge_realOffset _ _ hw.1 (contour_ne_one hw), norm_mul, norm_real,
    Real.norm_eq_abs, abs_of_pos (scale_pos hp 0)]
  rfl

private theorem rightGauge_radius {p : SewingParameters 2 0} (hp : SewingPositive p)
    {w : ℂ} (hw : w ∈ normalizedTriangle.surface) :
    rightRadius ((sewingGauge 2 p).toFun w) = scale p 1 * rightRadius w := by
  rw [sewingGauge, dite_eq_left hp]
  let f := oneNodeChildGauge (scale p 1) (scale_pos hp 1)
  change ‖realOffset (conj (conj (f.toFun (conj w))))‖ = _
  have hc := reflect_normalizedTriangle_surface hw
  rw [conj_conj, childGauge_realOffset _ _ hc.1 (contour_ne_one hc), norm_mul, norm_real,
    Real.norm_eq_abs, abs_of_pos (scale_pos hp 1)]
  rfl

private def neckRadius (e : Fin 2) (z : ℂ) : ℝ :=
  Fin.cases (leftRadius z) (fun _ ↦ rightRadius z) e

/-- In the positive parent the overlap at each edge is the same radial annulus
as in its one-edge cut chart. -/
def neckOverlap (p : SewingParameters 2 0) (e : Fin 2) : Set ℂ :=
  {z | z ∈ (parentDomain p).surface ∧
    2 * separation * scale p e < neckRadius e z ∧ neckRadius e z < separation / 2}

theorem patchImage_overlap_eq_neck {O : Type} (X Y Z : Fin 3 → O)
    {p : SewingParameters 2 0} (hp : SewingPositive p) (e : Fin 2) :
    patchImage X Y Z 0 p ∩ patchImage X Y Z e.succ p = neckOverlap p e := by
  ext z
  fin_cases e
  · change (z ∈ patchImage X Y Z 0 p ∧ z ∈ patchImage X Y Z 1 p) ↔
      z ∈ (parentDomain p).surface ∧ 2 * separation * scale p 0 < leftRadius z ∧
        leftRadius z < separation / 2
    rw [rootPatchImage_iff X Y Z hp, leftPatchImage_iff X Y Z hp]
    constructor
    · exact fun h ↦ ⟨h.1.1, h.1.2.1, h.2.2⟩
    · intro h
      have hr : 2 * separation * scale p 1 < rightRadius z := by
        linarith only [separation_le_radius_sum z, cut_lt_half p 1, h.2.2]
      exact ⟨⟨h.1, h.2.1, hr⟩, h.1, h.2.2⟩
  · change (z ∈ patchImage X Y Z 0 p ∧ z ∈ patchImage X Y Z 2 p) ↔
      z ∈ (parentDomain p).surface ∧ 2 * separation * scale p 1 < rightRadius z ∧
        rightRadius z < separation / 2
    rw [rootPatchImage_iff X Y Z hp, rightPatchImage_iff X Y Z hp]
    constructor
    · exact fun h ↦ ⟨h.1.1, h.1.2.2, h.2.2⟩
    · intro h
      have hl : 2 * separation * scale p 0 < leftRadius z := by
        linarith only [separation_le_radius_sum z, cut_lt_half p 0, h.2.2]
      exact ⟨⟨h.1, hl, h.2.1⟩, h.1, h.2.2⟩

/-- Every point of either common neck has thin coordinates in both of its
actual component patches. -/
theorem overlap_mem_thin {O : Type} (X Y Z : Fin 3 → O)
    {p : SewingParameters 2 0} (hp : SewingPositive p) (e : Fin 2)
    {z : ℂ} (hz : z ∈ neckOverlap p e) :
    (p, z) ∈ (patch X Y Z 0).thin ∧ ∃ w,
      (p, w) ∈ (patch X Y Z e.succ).thin ∧ (patch X Y Z e.succ).embed p w = z := by
  have hmem := hz
  rw [← patchImage_overlap_eq_neck X Y Z hp] at hmem
  rcases hmem with ⟨⟨x, hx, hxeq⟩, ⟨w, hw, hweq⟩⟩
  change x = z at hxeq
  subst x
  fin_cases e
  · change (patch X Y Z 1).embed p w = z at hweq
    have hlo : 2 * separation * scale p 0 < leftRadius z := hz.2.1
    have hhi : leftRadius z < separation / 2 := hz.2.2
    have hr := leftGauge_radius hp (patch_region_surface X Y Z 1 p hw)
    rw [← patch_eq_gauge X Y Z 1 hp hw, hweq] at hr
    have hwlo : 2 * separation ≤ leftRadius w := by
      by_contra! h
      have hlt := mul_lt_mul_of_pos_left h (scale_pos hp 0)
      linarith only [hlt, hr, hlo]
    exact ⟨⟨hx, Or.inl hhi.le⟩, w, ⟨hw, Or.inl hwlo⟩, hweq⟩
  · change (patch X Y Z 2).embed p w = z at hweq
    have hlo : 2 * separation * scale p 1 < rightRadius z := hz.2.1
    have hhi : rightRadius z < separation / 2 := hz.2.2
    have hr := rightGauge_radius hp (patch_region_surface X Y Z 2 p hw)
    rw [← patch_eq_gauge X Y Z 2 hp hw, hweq] at hr
    have hwlo : 2 * separation ≤ rightRadius w := by
      by_contra! h
      have hlt := mul_lt_mul_of_pos_left h (scale_pos hp 1)
      linarith only [hlt, hr, hlo]
    exact ⟨⟨hx, Or.inr (Or.inl hhi.le)⟩, w, ⟨hw, Or.inl hwlo⟩, hweq⟩

end JainFirst.NativeInterface.V2.TwoEdgeCorner
