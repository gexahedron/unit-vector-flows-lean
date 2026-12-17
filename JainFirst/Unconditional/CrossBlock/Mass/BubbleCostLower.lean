module

public import JainFirst.Unconditional.CrossBlock.Mass.BubbleCostUpper
public import JainFirst.Pairwise.MixedStageCobordismRelativeProductLagrangians
public import JainFirst.Pairwise.MixedStageCobordismDiscClassPlanarReduction
public import JainFirst.Pairwise.PlaneHandleAtlas
public import JainFirst.DiscAreaClass
public import JainFirst.Floer.MinimalDiscSimplicity
import all JainFirst.J0SplitDiscs
import all JainFirst.Pairwise.MixedStageCobordismDiscClassPlanarReduction
import all TauCeti.Topology.Category.TopPair
import all Mathlib.Topology.Category.TopPair

/-!
# The disc cost on the literal lower label

Action `cross-block-bubbles--profile-bubble-mass`, bubble cost, lower label. On the literal product the lower label is
`cobordismFixedBoundaryLower profile (range P)`: the planar test graph times the moved compact brane `range P`.

* The lower label is a closed proper Lagrangian submanifold: its smooth atlas comes from the actual Lagrangian lower
  embedding (`mixedStageCobordismRelativeLowerEmbedding_isLagrangian`) by `exists_lagrangianSubsetAtlas_of_openPieces`.
  Hence the area of every smooth disc on it is the relative area of its integral class
  (`area_eq_relativeArea_of_isLagrangianEmbedding`).
* The radial contraction of the plane that keeps the graph invariant
  (`mixedStageCobordismLowerProjectionPair_comp_inclusion_homology`) shows that the class of a disc equals the class
  of the disc whose planar coordinate is frozen at the graph point over `0`. That disc has the area of its compact
  factor, a smooth disc on `range P`.
* The compact factor has even area periods (`FactorEvenPeriods`), so every disc on the lower label has area in `2πℤ`, and a
  nonconstant tame-holomorphic disc on it costs at least `2π`.
-/

@[expose] public noncomputable section

open CategoryTheory Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CrossBlock

open Floer JainFirst.Pairwise JainFirst.Pairwise.GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false

variable (D : Type) [Fintype D]
local notation "Pair" => UnitSphere × UnitSphere
local notation "PModel" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hNative" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))
local notation "hPair" => (isSymplectic_sphereAreaForm.isNondegenerate.prod
  isSymplectic_sphereAreaForm.isNondegenerate)
local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- The literal lower label is closed. -/
theorem isClosed_cobordismFixedBoundaryLower {profile : ℝ → ℝ} (hprofile : Continuous profile)
    {P' : Set (Pair × (D → UnitSphere))} (hP' : IsClosed P') :
    IsClosed (cobordismFixedBoundaryLower profile P') := by
  have hΓ : range (cobordismFixedPlanarParam profile) = {w : ℂ | w.im = profile w.re} := by
    ext w
    constructor
    · rintro ⟨x, rfl⟩
      simp
    · intro hw
      exact ⟨w.re, Complex.ext (by simp) (by simpa using hw.symm)⟩
  change IsClosed {z : Xₘ D | z.1.1 ∈ range (cobordismFixedPlanarParam profile) ∧ (z.1.2, z.2) ∈ P'}
  rw [hΓ, ofPred_and]
  exact ((isClosed_eq Complex.continuous_im (hprofile.comp Complex.continuous_re)).preimage
    (continuous_fst.comp continuous_fst)).inter
      (hP'.preimage ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

variable {B H N : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace H] {I : ModelWithCorners ℝ B H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- **The literal lower label is a closed proper Lagrangian submanifold**: a smooth atlas on it for which the
inclusion is a Lagrangian embedding. -/
theorem exists_lowerLabel_atlas {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (P : SmoothEmbedding I ((PModel).prod (sphereProductModel D)) ∞ N (Pair × (D → UnitSphere)))
    (hClosed : IsClosed (range P))
    (hLag : ((hPair).prod (sphereProductForm_isSymplectic D).isNondegenerate).IsLagrangianMap I
      (P : N → Pair × (D → UnitSphere))) :
    ∃ c : ChartedSpace (ModelProd ℝ H) (cobordismFixedBoundaryLower profile (range P)),
      letI := c
      IsManifold (𝓘(ℝ).prod I) ∞ (cobordismFixedBoundaryLower profile (range P)) ∧
        (hNative D).isNondegenerate.IsLagrangianEmbedding (𝓘(ℝ).prod I)
          (Subtype.val : cobordismFixedBoundaryLower profile (range P) → Xₘ D) ∧
        IsProperMap (Subtype.val : cobordismFixedBoundaryLower profile (range P) → Xₘ D) := by
  classical
  set L := cobordismFixedBoundaryLower profile (range P) with hL_def
  let j₀ := cobordismFixedBoundaryLowerEmbedding hprofile P
  have hrange : range j₀ = L := cobordismFixedBoundaryLowerEmbedding_range hprofile P
  have hmem (p : ℝ × N) : j₀ p ∈ L := hrange ▸ mem_range_self p
  let φ : ℝ × N → L := codRestrict j₀ L hmem
  have hsurj : Surjective φ := by
    rintro ⟨z, hz⟩
    rw [← hrange] at hz
    obtain ⟨p, rfl⟩ := hz
    exact ⟨p, rfl⟩
  have hφ : IsOpenEmbedding φ := (j₀.isEmbedding.codRestrict L hmem).isOpenEmbedding_of_surjective hsurj
  have hLj := mixedStageCobordismRelativeLowerEmbedding_isLagrangian D hprofile P hLag
  have hS : IsClosed L := isClosed_cobordismFixedBoundaryLower D hprofile.continuous hClosed
  exact exists_lagrangianSubsetAtlas_of_openPieces (hNative D).isNondegenerate
    (U := fun _ : Unit ↦ ℝ × N) L hS (fun _ ↦ φ) (fun _ ↦ hφ)
    (fun s ↦ by obtain ⟨p, hp⟩ := hsurj s; exact ⟨(), p, hp⟩) (fun _ ↦ hLj)

section Discs

variable {profile : ℝ → ℝ} {P' : Set (Pair × (D → UnitSphere))}

/-- The compact factor of a disc on the lower label: a smooth disc on the moved compact brane. -/
def lowerLabelCompactDisc (d : Disc (Iₘ D) (cobordismFixedBoundaryLower profile P')) :
    Disc ((PModel).prod (sphereProductModel D)) P' where
  toFun z := ((d z).1.2, (d z).2)
  smooth := ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd).comp_contMDiffOn d.smooth
  boundary _ hz := (d.boundary hz).2

/-- The same disc with its planar coordinate frozen at the actual graph point over `0`. -/
def lowerLabelFrozenDisc (d : Disc (Iₘ D) (cobordismFixedBoundaryLower profile P')) :
    Disc (Iₘ D) (cobordismFixedBoundaryLower profile P') where
  toFun z := ((cobordismFixedPlanarParam profile 0, (d z).1.2), (d z).2)
  smooth := ((contMDiff_const.prodMk (contMDiff_snd.comp contMDiff_fst)).prodMk
    contMDiff_snd).comp_contMDiffOn d.smooth
  boundary _ hz := ⟨⟨0, rfl⟩, (d.boundary hz).2⟩

/-- Freezing the planar coordinate does not change the integral relative class: the contraction of the plane that
keeps the actual graph invariant gives the identity on relative homology. -/
theorem lowerLabelFrozenDisc_relClass (hprofile : Continuous profile)
    (d : Disc (Iₘ D) (cobordismFixedBoundaryLower profile P')) :
    (lowerLabelFrozenDisc D d).relClass = d.relClass := by
  have hpair : (lowerLabelFrozenDisc D d).pairMap = d.pairMap ≫
      (mixedStageCobordismLowerProjectionPair profile P' ≫ mixedStageCobordismLowerInclusionPair profile P') :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)
  rw [Disc.relClass, Disc.relClass, hpair, TopPair.singularHomologyMap_comp,
    TopPair.singularHomologyMap_comp,
    mixedStageCobordismLowerProjectionPair_comp_inclusion_homology profile P' hprofile 2, Category.comp_id]

/-- The frozen disc has the area of its compact factor: its planar factor is constant. -/
theorem lowerLabelFrozenDisc_area (d : Disc (Iₘ D) (cobordismFixedBoundaryLower profile P')) :
    (lowerLabelFrozenDisc D d).area (nativeForm D) =
      (lowerLabelCompactDisc D d).area ((sphereAreaForm.prod sphereAreaForm).prod (sphereProductForm D)) := by
  let c : Disc 𝓘(ℝ, ℂ) (univ : Set ℂ) :=
    ⟨fun _ ↦ cobordismFixedPlanarParam profile 0, contMDiffOn_const, mapsTo_univ _ _⟩
  let b₁ : Disc (PModel) (univ : Set Pair) :=
    ⟨fun z ↦ (d z).1.2, (contMDiff_snd.comp contMDiff_fst).comp_contMDiffOn d.smooth, mapsTo_univ _ _⟩
  let b₂ : Disc (sphereProductModel D) (univ : Set (D → UnitSphere)) :=
    ⟨fun z ↦ (d z).2, contMDiff_snd.comp_contMDiffOn d.smooth, mapsTo_univ _ _⟩
  have h₁ : (lowerLabelFrozenDisc D d).area (nativeForm D) = ((c.prod b₁).prod b₂).area (nativeForm D) := rfl
  have h₂ : (lowerLabelCompactDisc D d).area ((sphereAreaForm.prod sphereAreaForm).prod (sphereProductForm D)) =
      (b₁.prod b₂).area ((sphereAreaForm.prod sphereAreaForm).prod (sphereProductForm D)) := rfl
  have e₁ : ((c.prod b₁).prod b₂).area (nativeForm D) =
      (c.prod b₁).area nativeLiftedCollarForm + b₂.area (sphereProductForm D) :=
    Disc.area_prod _ _ _ _
  have e₂ : (c.prod b₁).area nativeLiftedCollarForm =
      c.area stdComplexSymplecticForm.constSmooth + b₁.area (sphereAreaForm.prod sphereAreaForm) :=
    Disc.area_prod _ _ _ _
  have e₃ : (b₁.prod b₂).area ((sphereAreaForm.prod sphereAreaForm).prod (sphereProductForm D)) =
      b₁.area (sphereAreaForm.prod sphereAreaForm) + b₂.area (sphereProductForm D) :=
    Disc.area_prod _ _ _ _
  have e₄ : c.area stdComplexSymplecticForm.constSmooth = 0 :=
    Disc.area_eq_zero_of_not_nonconstant c (by rintro ⟨z, w, hzw⟩; exact hzw rfl)
  rw [h₁, h₂]
  linarith

end Discs

/-- **Every smooth disc on the literal lower label has area in `2πℤ`.** -/
theorem lowerLabelDisc_exists_area_eq {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (P : SmoothEmbedding I ((PModel).prod (sphereProductModel D)) ∞ N (Pair × (D → UnitSphere)))
    (hClosed : IsClosed (range P))
    (hLag : ((hPair).prod (sphereProductForm_isSymplectic D).isNondegenerate).IsLagrangianMap I
      (P : N → Pair × (D → UnitSphere)))
    (hP : FactorEvenPeriods ((PModel).prod (sphereProductModel D))
      ((sphereAreaForm.prod sphereAreaForm).prod (sphereProductForm D)) (range P))
    (d : Disc (Iₘ D) (cobordismFixedBoundaryLower profile (range P))) :
    ∃ k : ℤ, d.area (nativeForm D) = 2 * Real.pi * (k : ℝ) := by
  obtain ⟨c, hc, hL, -⟩ := exists_lowerLabel_atlas D hprofile P hClosed hLag
  let := c
  let := hc
  let : SigmaCompactSpace (cobordismFixedBoundaryLower profile (range P)) :=
    (isClosed_cobordismFixedBoundaryLower D hprofile.continuous hClosed).sigmaCompactSpace
  have hd := DiscAreaComparison.area_eq_relativeArea_of_isLagrangianEmbedding (nativeForm D) (hNative D) hL d
  have he := DiscAreaComparison.area_eq_relativeArea_of_isLagrangianEmbedding (nativeForm D) (hNative D) hL
    (lowerLabelFrozenDisc D d)
  rw [lowerLabelFrozenDisc_relClass D hprofile.continuous d, ← hd, lowerLabelFrozenDisc_area] at he
  obtain ⟨k, hk⟩ := hP.exists_area_eq (lowerLabelCompactDisc D d)
  exact ⟨k, he.symm.trans hk⟩

/-- **The disc cost on the literal lower label.** For every structure tamed by the native product form, every
nonconstant holomorphic disc with boundary on the lower label has area at least `2π`. -/
theorem lowerLabel_two_pi_le_disc_area {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (P : SmoothEmbedding I ((PModel).prod (sphereProductModel D)) ∞ N (Pair × (D → UnitSphere)))
    (hClosed : IsClosed (range P))
    (hLag : ((hPair).prod (sphereProductForm_isSymplectic D).isNondegenerate).IsLagrangianMap I
      (P : N → Pair × (D → UnitSphere)))
    (hP : FactorEvenPeriods ((PModel).prod (sphereProductModel D))
      ((sphereAreaForm.prod sphereAreaForm).prod (sphereProductForm D)) (range P))
    {J : SmoothAlmostComplexStructure (Iₘ D) (Xₘ D)} (hJ : (nativeForm D).Tames J)
    (d : HolomorphicDisc (Iₘ D) (cobordismFixedBoundaryLower profile (range P)) J)
    (hnc : d.val.Nonconstant) : 2 * Real.pi ≤ d.val.area (nativeForm D) := by
  obtain ⟨k, hk⟩ := lowerLabelDisc_exists_area_eq D hprofile P hClosed hLag hP d.val
  exact two_pi_le_of_pos_of_eq_two_pi_mul (holomorphicDisc_area_pos d hJ hnc) k hk

end JainFirst.Unconditional.CrossBlock
