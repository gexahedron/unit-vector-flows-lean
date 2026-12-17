module

public import JainFirst.Pairwise.TrineNativeAreaRestrictions
public import JainFirst.Pairwise.TrineNativeAreaPeriods
public import JainFirst.Pairwise.TrineNativeSignedBlockClass
public import JainFirst.Pairwise.NativeCoefficientGauge
public import JainFirst.Native.BlockClosedDeterminantMaslov
public import JainFirst.Floer.StripQuotientClass
public import JainFirst.SquareThomWinding
import all JainFirst.Pairwise.TrineNativeAreaRestrictions
import all JainFirst.Pairwise.TrineNativeSignedBlockClass
import all JainFirst.Native.BlockDeterminantMaslov
import all JainFirst.Native.BlockF3Maslov
import all JainFirst.Native.BlockGDiscCoordinates
import all JainFirst.Native.BlockC2LowerArea
import all JainFirst.EquatorRelativeArea
import all JainFirst.Floer.StripClassCore
import all Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# The tangent determinant integer on the native trine pair

Regroup the three sphere coordinates and interchange only the labels: the
lower trine is the block's upper label, and the upper equator product is its
zero-slope lower label. This retains the oriented square and both actual
labelled side chains. Relative integration agrees with the existing tangent
determinant winding at monotonicity constant pi. No Fredholm comparison is
used here.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Set TauCeti
open scoped BigOperators Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer TrineReindex Native.Slice.Block TiltedTorus

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 1300000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "A" => TopCat.of TrineProduct
local notation "B₃" => TopCat.of (Fin 3 → UnitSphere)
local notation "L" => stripLabels globalTrine globalEquators
local notation "K" => stripLabels (vertexTorus 0) trine

private abbrev trinePiMap : A ⟶ B₃ := trineNativeBlockMap

private theorem trinePiMap_mapsTo (j : Bool) : MapsTo trinePiMap (L j) (K (!j)) :=
  by
    intro p hp
    cases j
    · change trineMomentCoordinates p = 0 at hp
      change toPi p ∈ trine
      exact (trineMomentCoordinates_eq_zero_iff_mem_trine p).mp hp
    · change p ∈ globalEquators at hp
      change toPi p ∈ vertexTorus 0
      simpa [globalEquators, vertexTorus, circle, toPi] using hp

private def trinePiPair (j : Bool) : TopPair.ofSubset (X := A) (L j) ⟶
    TopPair.ofSubset (X := B₃) (K (!j)) :=
  TopPair.ofSubsetMap trinePiMap (trinePiMap_mapsTo j)

/-- The native labelled pushforward interchanges only the two support names.
Its target labels are the actual block trine and zero-slope torus. -/
def trineNativeClassToBlock : PolygonClass A L ⟶ PolygonClass B₃ K :=
  PolygonClass.map (X := A) (Y := B₃) L K trinePiMap (fun j ↦ !j) trinePiMap_mapsTo

private theorem trineNativeClassToBlock_disc (j : Bool)
    (a : ↥((TopPair.ofSubset (X := A) (L j)).singularHomology Zₘ 2)) :
    trineNativeClassToBlock (PolygonClass.disc (X := A) L j a) =
      PolygonClass.disc (X := B₃) K (!j) (TopPair.singularHomologyMap (trinePiPair j) Zₘ 2 a) :=
  polygonClass_map_disc (X := A) (Y := B₃)
    L K trinePiMap (fun j ↦ !j) trinePiMap_mapsTo j a

private theorem triangleClassEquiv_trinePi
    (a : DiscClass (M := TrineProduct) globalTrine) :
    Native.BlockG.triangleClassEquiv (TopPair.singularHomologyMap (trinePiPair false) Zₘ 2 a) = a := by
  have hp : trinePiPair false ≫ Native.BlockG.trianglePairMap = 𝟙 _ := by
    apply TopPair.hom_ext_of_fst
    exact TopCat.ext fun _ ↦ rfl
  change (TopPair.singularHomologyMap (trinePiPair false) Zₘ 2 ≫
    TopPair.singularHomologyMap Native.BlockG.trianglePairMap Zₘ 2) a = a
  rw [← TopPair.singularHomologyMap_comp, hp, TopPair.singularHomologyMap_id]; rfl

private theorem zero_slope_rotation : slopeRotation 0 = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slopeRotation, cosine]

private theorem zero_vertex_rotations : Torus.vertexRotations 0 = fun _ ↦ 1 := by
  funext i
  fin_cases i <;> simp [Torus.vertexRotations, zero_slope_rotation]

private theorem zero_lower_inverse (p : Fin 3 → UnitSphere) : lowerInverse 0 p = p := by
  unfold lowerInverse
  rw [zero_vertex_rotations]
  exact (congrArg (productRotation (fun _ : Fin 3 ↦ 1)).symm
    (productRotation_one p)).symm.trans (Diffeomorph.symm_apply_apply _ _)

private theorem trinePiPair_factor (i : Fin 3) :
    trinePiPair true ≫ lowerFactorPair 0 i = equatorFactorPair i := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro p
  change lowerInverse 0 (toPi p) i = equatorFactor i p
  rw [zero_lower_inverse]
  fin_cases i <;> rfl

private theorem equatorArea_eq_zeroBlockArea
    (a : DiscClass (M := TrineProduct) globalEquators) :
    nativeEquatorRelativeArea a =
      blockLowerRelativeArea 0 (TopPair.singularHomologyMap (trinePiPair true) Zₘ 2 a) := by
  rw [nativeEquatorRelativeArea_sum, block_lower_relativeArea_eq_equator]
  change _ = (∑ i : Fin 3, equatorRelativeArea.hom.comp
    (TopPair.singularHomologyMap (equatorTorusProjection i) Zₘ 2).hom)
    (TopPair.singularHomologyMap (blockLowerComplexPair 0) Zₘ 2
      (TopPair.singularHomologyMap (trinePiPair true) Zₘ 2 a))
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have h := congrArg (fun f ↦ TopPair.singularHomologyMap f Zₘ 2)
    (show trinePiPair true ≫ blockLowerComplexPair 0 ≫ equatorTorusProjection i ≫
        roundCirclePairIso.hom = equatorFactorPair i by
      rw [lower_pair_factor, trinePiPair_factor])
  simp only [TopPair.singularHomologyMap_comp] at h
  change roundArea (TopPair.singularHomologyMap (equatorFactorPair i) Zₘ 2 a) =
    equatorRelativeArea (TopPair.singularHomologyMap (equatorTorusProjection i) Zₘ 2
      (TopPair.singularHomologyMap (blockLowerComplexPair 0) Zₘ 2
        (TopPair.singularHomologyMap (trinePiPair true) Zₘ 2 a)))
  rw [equatorRelativeArea, ConcreteCategory.comp_apply]
  have he := ConcreteCategory.congr_hom (congrArg (fun f ↦ f ≫ roundArea) h) a
  simp only [ConcreteCategory.comp_apply] at he
  convert! he.symm using 1

private theorem trineNativeArea_disc_eq_pi_mul_determinant (j : Bool)
    (a : ↥((TopPair.ofSubset (X := A) (L j)).singularHomology Zₘ 2)) :
    trineNativeClassArea (PolygonClass.disc (X := A) L j a) =
      Real.pi * (blockDeterminantMaslov 0
        (trineNativeClassToBlock (PolygonClass.disc (X := A) L j a)) : ℝ) := by
  rw [trineNativeClassToBlock_disc]
  cases j
  · let a' := TopPair.singularHomologyMap (trinePiPair false) Zₘ 2 a
    change trineNativeClassArea (PolygonClass.disc (X := A) L false a) =
      Real.pi * (blockDeterminantMaslov 0 (PolygonClass.disc (X := B₃) K true a') : ℝ)
    have h := blockClosedDeterminantMaslov_upper 0 a'
    change blockDeterminantMaslov 0 (PolygonClass.disc (X := B₃) K true a') =
      Native.BlockG.upperMaslov a' at h
    rw [h, trineNativeClassArea_disc_trine, Native.BlockG.upperMaslov,
      triangleClassEquiv_trinePi, trineRelativeArea_eq_pi_mul_maslov]
  · let a' := TopPair.singularHomologyMap (trinePiPair true) Zₘ 2 a
    change trineNativeClassArea (PolygonClass.disc (X := A) L true a) =
      Real.pi * (blockDeterminantMaslov 0 (PolygonClass.disc (X := B₃) K false a') : ℝ)
    have h := blockClosedDeterminantMaslov_lower 0 a'
    change blockDeterminantMaslov 0 (PolygonClass.disc (X := B₃) K false a') =
      Native.BlockG.lowerMaslov 0 a' at h
    rw [h, trineNativeClassArea_disc_equator, equatorArea_eq_zeroBlockArea,
      block_lower_relativeArea_eq_pi_mul_maslov]

/-- The determinant evaluation restricted to closed native classes. -/
def trineNativeClosedDeterminantMaslov : (PolygonClass.boundary (X := A) L).ker →+ ℤ :=
  (blockDeterminantMaslov 0).comp
    (trineNativeClassToBlock.hom.toAddMonoidHom.comp
      (PolygonClass.boundary (X := A) L).ker.subtype.toAddMonoidHom)

/-- Native area has monotonicity constant pi for the actual determinant
integer on all closed labelled classes, not just for individual discs. -/
theorem trineNativeClassArea_eq_pi_mul_closedDeterminantMaslov
    (c : (PolygonClass.boundary (X := A) L).ker) :
    trineNativeClassArea c.val = Real.pi * (trineNativeClosedDeterminantMaslov c : ℝ) := by
  obtain ⟨a, ha⟩ := StripCompactness.exists_disc_sum_of_boundary_eq_zero
    (X := A) L false NativeTorusWeights.nativeAmbient_chains_exact_one c.val c.property
  change trineNativeClassArea c.val =
    Real.pi * (blockDeterminantMaslov 0 (trineNativeClassToBlock c.val) : ℝ)
  rw [ha, map_sum, map_sum, map_sum, Int.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ trineNativeArea_disc_eq_pi_mul_determinant j (a j)

/-- The geometric determinant integer of every actual closed native labelled
class is even. This is a statement about the winding pairing, not an assumed
parity of an analytic Fredholm index. -/
theorem trineNativeClosedDeterminantMaslov_even
    (c : (PolygonClass.boundary (X := A) L).ker) :
    (2 : ℤ) ∣ trineNativeClosedDeterminantMaslov c := by
  obtain ⟨k, hk⟩ := trineNativeClassArea_period_of_boundary_zero c.val c.property
  rw [trineNativeClassArea_eq_pi_mul_closedDeterminantMaslov] at hk
  have hreal : (trineNativeClosedDeterminantMaslov c : ℝ) = 2 * (k : ℝ) := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    calc
      Real.pi * (trineNativeClosedDeterminantMaslov c : ℝ) =
          (2 * Real.pi) * (k : ℝ) := hk
      _ = Real.pi * (2 * (k : ℝ)) := by ring
  refine ⟨k, ?_⟩
  exact_mod_cast hreal

variable {D : StripData trineProductForm} {a b : HamiltonianChord D globalTrine globalEquators}

/-- The actual closed signed class of two native strips with matching ordered ends. -/
def trineNativeClosedStripDifference (u v : Strip D a b) :
    (PolygonClass.boundary (X := A) L).ker :=
  ⟨u.polygonClass - v.polygonClass, by
    change PolygonClass.boundary (X := A) L (u.polygonClass - v.polygonClass) = 0
    rw [map_sub, u.boundary_polygonClass_eq v, sub_self]⟩

/-- The actual signed pair of reindexed squares, retaining the orientation of
both domains and changing only the support names. -/
def trineBlockClosedStripDifference (u v : Strip D a b) :
    (PolygonClass.boundary (X := B₃) K).ker :=
  closedSignedSquareDifference (X := B₃) K true false (trinePiMap.hom.comp u.map)
    (trinePiMap.hom.comp v.map) (fun s ↦ trinePiMap_mapsTo false (u.atLower s))
    (fun s ↦ trinePiMap_mapsTo true (u.atUpper s))
    (fun s ↦ trinePiMap_mapsTo false (v.atLower s))
    (fun s ↦ trinePiMap_mapsTo true (v.atUpper s))
    (fun t ↦ congrArg trinePiMap ((u.atOutput t).trans (v.atOutput t).symm))
    (fun t ↦ congrArg trinePiMap ((u.atInput t).trans (v.atInput t).symm))

/-- The determinant reads the same literal signed square after reindexing. -/
theorem trineNativeClosedDeterminantMaslov_eq_blockSquare (u v : Strip D a b) :
    trineNativeClosedDeterminantMaslov (trineNativeClosedStripDifference u v) =
      blockClosedThomMaslov 0 (trineBlockClosedStripDifference u v) := by
  rw [blockClosedThomMaslov_eq_blockClosedDeterminantMaslov]
  change blockDeterminantMaslov 0 (trineNativeClassToBlock (u.polygonClass - v.polygonClass)) =
    blockDeterminantMaslov 0 (trineBlockClosedStripDifference u v).val
  apply congrArg (blockDeterminantMaslov 0)
  rw [map_sub, u.polygonClass_eq_signedSquareClass, v.polygonClass_eq_signedSquareClass]
  unfold trineNativeClassToBlock
  rw [signedSquareClass_map, signedSquareClass_map]
  rfl

/-- The exact energy difference of the actual native strips is pi times the
geometric determinant integer, with the common Hamiltonian end terms cancelled. -/
theorem trineStrip_energy_sub_eq_pi_mul_closedDeterminantMaslov (u v : Strip D a b)
    {xMinus xPlus : TrineProduct} (hMinus : ∀ t, b.val t = xMinus)
    (hPlus : ∀ t, a.val t = xPlus) :
    u.energy - v.energy = Real.pi *
      (trineNativeClosedDeterminantMaslov (trineNativeClosedStripDifference u v) : ℝ) := by
  have h := trineNativeClassArea_eq_pi_mul_closedDeterminantMaslov
    (trineNativeClosedStripDifference u v)
  change trineNativeClassArea (u.polygonClass - v.polygonClass) = _ at h
  rw [map_sub, trineNativeClassArea_eq_energy_sub_hamiltonian u hMinus hPlus,
    trineNativeClassArea_eq_energy_sub_hamiltonian v hMinus hPlus, sub_sub_sub_cancel_right] at h
  exact h

/-- The same actual geometric determinant winding appears after the literal
signed-square reindexing into the native block. -/
theorem trineStrip_energy_sub_eq_pi_mul_blockSquareMaslov (u v : Strip D a b)
    {xMinus xPlus : TrineProduct} (hMinus : ∀ t, b.val t = xMinus)
    (hPlus : ∀ t, a.val t = xPlus) :
    u.energy - v.energy = Real.pi *
      (blockClosedThomMaslov 0 (trineBlockClosedStripDifference u v) : ℝ) := by
  rw [← trineNativeClosedDeterminantMaslov_eq_blockSquare]
  exact trineStrip_energy_sub_eq_pi_mul_closedDeterminantMaslov u v hMinus hPlus

end JainFirst.Pairwise.TrineAmbient
