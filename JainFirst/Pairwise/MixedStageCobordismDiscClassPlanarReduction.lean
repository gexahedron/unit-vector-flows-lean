module

public import JainFirst.Pairwise.MixedStageCobordismDiscClassDifference
import all TauCeti.Topology.Category.TopPair
import all Mathlib.Topology.Category.TopPair

/-!
# The planar graph adds no lower relative classes

The lower planar graph is not replaced by a horizontal line. Its own
vertical offset conjugates the radial contraction, so every intermediate
map preserves the actual graph on the lower boundary. The resulting
relative class is read on the literal selected moved compact brane.
-/

@[expose] public noncomputable section

open CategoryTheory Set TauCeti
open scoped unitInterval

namespace JainFirst.Pairwise

open Floer GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {N : Type} [MetricSpace N] (profile : ℝ → ℝ)
  (P' : Set ((UnitSphere × UnitSphere) × N))

local notation "𝔐" => CobordismFixedBoundaryAmbient N
local notation "K" => ((UnitSphere × UnitSphere) × N)
local notation "BaseTop" => TopCat.of 𝔐
local notation "CompactTop" => TopCat.of K
local notation "L" => cobordismFixedBoundaryLower profile P'
local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- Drop the planar coordinate of the lower relative pair. -/
def mixedStageCobordismLowerProjection : BaseTop ⟶ CompactTop :=
  TopCat.ofHom ⟨fun z ↦ (z.1.2, z.2), by fun_prop⟩

/-- Put the moved brane at the actual point of the test graph over zero. -/
def mixedStageCobordismLowerInclusion : CompactTop ⟶ BaseTop :=
  TopCat.ofHom ⟨fun z ↦ ((cobordismFixedPlanarParam profile 0, z.1), z.2), by fun_prop⟩

theorem mixedStageCobordismLowerProjection_mapsTo :
    MapsTo (mixedStageCobordismLowerProjection (N := N)) L P' :=
  fun _ hz ↦ hz.2

theorem mixedStageCobordismLowerInclusion_mapsTo :
    MapsTo (mixedStageCobordismLowerInclusion (N := N) profile) P' L :=
  fun _ hz ↦ ⟨⟨0, rfl⟩, hz⟩

/-- Relative projection to the unaltered moved compact brane. -/
def mixedStageCobordismLowerProjectionPair :
    TopPair.ofSubset (X := BaseTop) L ⟶ TopPair.ofSubset (X := CompactTop) P' :=
  TopPair.ofSubsetMap _ (mixedStageCobordismLowerProjection_mapsTo profile P')

/-- Relative inclusion at the chosen point on the lower test graph. -/
def mixedStageCobordismLowerInclusionPair :
    TopPair.ofSubset (X := CompactTop) P' ⟶ TopPair.ofSubset (X := BaseTop) L :=
  TopPair.ofSubsetMap _ (mixedStageCobordismLowerInclusion_mapsTo profile P')

/-- Contract the ambient plane in the coordinates
`(x,y) ↦ (x,y-profile(x))`, keeping the actual graph invariant. -/
def mixedStageCobordismLowerContraction (hprofile : Continuous profile) :
    (ContinuousMap.id 𝔐).Homotopy
      ((mixedStageCobordismLowerProjection (N := N) ≫
        mixedStageCobordismLowerInclusion profile : BaseTop ⟶ BaseTop).hom) where
  toFun p :=
    ((⟨(1 - (p.1 : ℝ)) * p.2.1.1.re,
      profile ((1 - (p.1 : ℝ)) * p.2.1.1.re) +
        (1 - (p.1 : ℝ)) * (p.2.1.1.im - profile p.2.1.1.re)⟩, p.2.1.2), p.2.2)
  continuous_toFun := by
    let y (p : unitInterval × 𝔐) : ℝ × ℝ :=
      ((1 - (p.1 : ℝ)) * p.2.1.1.re, profile ((1 - (p.1 : ℝ)) * p.2.1.1.re) +
        (1 - (p.1 : ℝ)) * (p.2.1.1.im - profile p.2.1.1.re))
    have hy : Continuous y := by unfold y; fun_prop
    change Continuous (fun p : unitInterval × 𝔐 ↦
      ((Complex.equivRealProdCLM.symm (y p), p.2.1.2), p.2.2))
    exact ((Complex.equivRealProdCLM.symm.continuous.comp hy).prodMk
      continuous_snd.fst.snd).prodMk continuous_snd.snd
  map_zero_left z := by
    change ((⟨(1 - (0 : ℝ)) * z.1.1.re,
      profile ((1 - (0 : ℝ)) * z.1.1.re) + (1 - (0 : ℝ)) * (z.1.1.im - profile z.1.1.re)⟩,
      z.1.2), z.2) = z
    rcases z with ⟨⟨z,k⟩,w⟩
    refine Prod.ext (Prod.ext (Complex.ext ?_ ?_) rfl) rfl
    · simp
    · simp
  map_one_left z := by
    change ((⟨(1 - (1 : ℝ)) * z.1.1.re,
      profile ((1 - (1 : ℝ)) * z.1.1.re) + (1 - (1 : ℝ)) * (z.1.1.im - profile z.1.1.re)⟩,
      z.1.2), z.2) = ((cobordismFixedPlanarParam profile 0, z.1.2), z.2)
    simp only [sub_self, zero_mul, add_zero, cobordismFixedPlanarParam]

theorem mixedStageCobordismLowerContraction_preserves (hprofile : Continuous profile)
    (t : unitInterval) (z : 𝔐) (hz : z ∈ L) :
    mixedStageCobordismLowerContraction (N := N) profile hprofile (t,z) ∈ L := by
  rcases z with ⟨⟨z,k⟩,w⟩
  rcases hz with ⟨⟨x, rfl⟩, hw⟩
  refine ⟨⟨(1 - (t : ℝ)) * x, ?_⟩, hw⟩
  change cobordismFixedPlanarParam profile ((1 - (t : ℝ)) * x) =
    ⟨(1 - (t : ℝ)) * x, profile ((1 - (t : ℝ)) * x) + (1 - (t : ℝ)) * (profile x - profile x)⟩
  simp only [sub_self, mul_zero, add_zero, cobordismFixedPlanarParam]

/-- Every original lower class is exactly recovered by lifting its
projected class at a fixed point of the genuine planar graph. -/
theorem mixedStageCobordismLowerProjectionPair_comp_inclusion_homology
    (hprofile : Continuous profile) (n : ℕ) :
    TopPair.singularHomologyMap (mixedStageCobordismLowerProjectionPair profile P') Zₘ n ≫
      TopPair.singularHomologyMap (mixedStageCobordismLowerInclusionPair profile P') Zₘ n = 𝟙 _ := by
  let f := mixedStageCobordismLowerProjection (N := N)
  let g := mixedStageCobordismLowerInclusion (N := N) profile
  have hh := (TopPair.ofSubsetHomotopy (B := L) (B' := L) (g₀ := 𝟙 BaseTop) (g₁ := f ≫ g)
    (mixedStageCobordismLowerContraction (N := N) profile hprofile)
    (mixedStageCobordismLowerContraction_preserves profile P' hprofile)).congr_singularHomologyMap Zₘ n
  rw [TopPair.ofSubsetMap_id, TopPair.ofSubsetMap_comp f g
    (mixedStageCobordismLowerProjection_mapsTo profile P') (mixedStageCobordismLowerInclusion_mapsTo profile P'),
    TopPair.singularHomologyMap_id, TopPair.singularHomologyMap_comp] at hh
  exact hh.symm

/-- Conversely no relative class of the moved compact brane is lost. -/
theorem mixedStageCobordismLowerInclusionPair_comp_projection_homology (n : ℕ) :
    TopPair.singularHomologyMap (mixedStageCobordismLowerInclusionPair profile P') Zₘ n ≫
      TopPair.singularHomologyMap (mixedStageCobordismLowerProjectionPair profile P') Zₘ n = 𝟙 _ := by
  rw [← TopPair.singularHomologyMap_comp]
  have h : mixedStageCobordismLowerInclusionPair profile P' ≫
      mixedStageCobordismLowerProjectionPair profile P' = 𝟙 (TopPair.ofSubset (X := CompactTop) P') := by
    unfold mixedStageCobordismLowerInclusionPair mixedStageCobordismLowerProjectionPair
    rw [← TopPair.ofSubsetMap_comp _ _ _ _ (fun _ hz ↦ hz)]
    exact TopPair.ofSubsetMap_id _
  rw [h, TopPair.singularHomologyMap_id]

end JainFirst.Pairwise
