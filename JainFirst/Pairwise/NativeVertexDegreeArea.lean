module

public import JainFirst.Pairwise.NativeTorusDegreeArea
public import JainFirst.Pairwise.NativeTrinePeriods
public import JainFirst.Pairwise.NativeVertexSwapIntegerDegrees
public import JainFirst.Pairwise.NativeLabelEquiv
import all JainFirst.Pairwise.NativeVertexSwapIntegerDegrees
import all JainFirst.Pairwise.NativeLabelEquiv
import all JainFirst.Floer.StripClassCore
import all JainFirst.Floer.StripCore
import all JainFirst.StripCompactnessMonotonePeriods
import all TauCeti.Topology.Category.TopPair

/-!
# Actual area of the native integer character

The two native relative degree vectors have area period twice pi.
Consequently their one common labelled integer evaluation computes area
on every closed native class. The same identity applies to differences
of actual same-ended strips, without an index comparison.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators Manifold

namespace JainFirst.Pairwise.NativeTorusWeights

open Floer TrineAmbient NativeTrineWeights Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "𝔛" => TopCat.of TrineProduct
local notation "L" => stripLabels globalTrine globalEquators
local notation "P" => PolygonClass 𝔛 nativeLabels

theorem nativeLabelToGlobal_mapsTo (b : Bool) :
    MapsTo (𝟙 𝔛) (nativeLabels b) (L b) := by
  cases b
  · exact fun _ hp ↦ hp
  · intro p hp
    change p ∈ globalEquators
    rw [globalEquators_eq_nativeLabels]
    exact hp

/-- Only the descriptions of the two boundary subsets change. The ambient
map and both physical boundary names are retained. -/
def nativeLabelToGlobalPair (b : Bool) :
    nativeLabelPair b ⟶ TopPair.ofSubset (X := 𝔛) (L b) :=
  TopPair.ofSubsetMap (𝟙 𝔛) (nativeLabelToGlobal_mapsTo b)

/-- Identity on the ambient labelled square, retaining its orientation. -/
def nativeLabelledClassToGlobal : P ⟶ PolygonClass 𝔛 L :=
  PolygonClass.map (X := 𝔛) (Y := 𝔛) nativeLabels L (𝟙 𝔛) id
    nativeLabelToGlobal_mapsTo

theorem nativeLabelledClassToGlobal_disc (b : Bool)
    (B : ↥((nativeLabelPair b).singularHomology Zₘ 2)) :
    nativeLabelledClassToGlobal (PolygonClass.disc (X := 𝔛) nativeLabels b B) =
      PolygonClass.disc (X := 𝔛) L b
        (TopPair.singularHomologyMap (nativeLabelToGlobalPair b) Zₘ 2 B) :=
  polygonClass_map_disc (X := 𝔛) (Y := 𝔛) nativeLabels L (𝟙 𝔛) id
    nativeLabelToGlobal_mapsTo b B

/-- The existing physical relative integration evaluation on the actual
native labelled carrier. -/
def nativePolygonArea : P →ₗ[ℤ] ℝ :=
  trineNativeClassArea.comp nativeLabelledClassToGlobal.hom

theorem nativePolygonArea_disc (b : Bool)
    (B : ↥((nativeLabelPair b).singularHomology Zₘ 2)) :
    nativePolygonArea (PolygonClass.disc (X := 𝔛) nativeLabels b B) =
      trineNativeClassArea (PolygonClass.disc (X := 𝔛) L b
        (TopPair.singularHomologyMap (nativeLabelToGlobalPair b) Zₘ 2 B)) := by
  rw [nativePolygonArea, LinearMap.comp_apply, nativeLabelledClassToGlobal_disc]

/-- Both actual label restrictions have the precise period of the
canonical native degree vector. -/
theorem nativePolygonArea_disc_eq_degree (b : Bool)
    (B : ↥((nativeLabelPair b).singularHomology Zₘ 2)) :
    nativePolygonArea (PolygonClass.disc (X := 𝔛) nativeLabels b B) =
      (2 * Real.pi) * ((∑ i : Fin 3, nativeLabelIntegerDegrees b B i : ℤ) : ℝ) := by
  rw [nativePolygonArea_disc]
  cases b
  · have hp : nativeLabelToGlobalPair false = 𝟙 trinePair := by
      apply TopPair.hom_ext_of_fst
      rfl
    have hmap := (congrArg
      (fun f : trinePair ⟶ trinePair ↦ TopPair.singularHomologyMap f Zₘ 2) hp).trans
      (TopPair.singularHomologyMap_id trinePair Zₘ 2)
    have hB : TopPair.singularHomologyMap (nativeLabelToGlobalPair false) Zₘ 2 B = B :=
      ConcreteCategory.congr_hom hmap B
    rw [hB, trineNativeClassArea_disc_trine]
    exact area_eq_doubleDegree_sum B
  · have hp : nativeLabelToGlobalPair true = nativeTorusToGlobalPair := by
      apply TopPair.hom_ext_of_fst
      rfl
    rw [hp, trineNativeClassArea_disc_equator]
    exact nativeEquatorRelativeArea_eq_nativeTorusDegrees B

/-- Area of every closed labelled native class is exactly twice pi times
its already chosen total degree; no new integer evaluation is selected. -/
theorem nativePolygonArea_eq_degree_of_boundary_zero (a : P)
    (ha : PolygonClass.boundary (X := 𝔛) nativeLabels a = 0) :
    nativePolygonArea a = (2 * Real.pi) * (nativePolygonTotalDegree a : ℝ) := by
  obtain ⟨z, hz⟩ := StripCompactness.exists_disc_sum_of_boundary_eq_zero
    (X := 𝔛) nativeLabels false nativeAmbient_chains_exact_one a ha
  rw [hz, map_sum, map_sum, Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [nativePolygonTotalDegree_apply, nativePolygonDegrees_disc]
  exact nativePolygonArea_disc_eq_degree b (z b)

/-- Equal complete end chains give the actual area difference in the
same canonical integer degree used by the completed count. -/
theorem nativePolygonArea_sub_eq_degree_sub (a b : P)
    (hab : PolygonClass.boundary (X := 𝔛) nativeLabels a =
      PolygonClass.boundary (X := 𝔛) nativeLabels b) :
    nativePolygonArea a - nativePolygonArea b =
      (2 * Real.pi) * ((nativePolygonTotalDegree a - nativePolygonTotalDegree b : ℤ) : ℝ) := by
  have hz : PolygonClass.boundary (X := 𝔛) nativeLabels (a - b) = 0 := by
    rw [map_sub, hab, sub_self]
  simpa only [map_sub] using nativePolygonArea_eq_degree_of_boundary_zero (a - b) hz

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D (nativeLabels false) (nativeLabels true)}

private def areaGlobalStrip (u : Strip D input output) :
    Strip D (nativeLabelChordEquiv.symm input) (nativeLabelChordEquiv.symm output) :=
  nativeLabelStripHomeomorph.symm u

private theorem nativeLabelledClassToGlobal_strip (u : Strip D input output) :
    nativeLabelledClassToGlobal u.polygonClass = (areaGlobalStrip u).polygonClass := by
  rw [u.polygonClass_eq_signedSquareClass,
    (areaGlobalStrip u).polygonClass_eq_signedSquareClass]
  change PolygonClass.map nativeLabels L (𝟙 𝔛) id nativeLabelToGlobal_mapsTo
    (signedSquareClass nativeLabels false true u.map u.atLower u.atUpper) = _
  rw [signedSquareClass_map]
  rfl

/-- At constant full chord ends, the native labelled area is the physical
energy with its actual Hamiltonian endpoint correction. -/
theorem nativePolygonArea_strip_eq_energy_sub_hamiltonian
    (u : Strip D input output) {xMinus xPlus : TrineProduct}
    (hendMinus : ∀ t, output.val t = xMinus) (hendPlus : ∀ t, input.val t = xPlus) :
    nativePolygonArea u.polygonClass =
      u.energy - (input.hamiltonianIntegral - output.hamiltonianIntegral) := by
  rw [nativePolygonArea, LinearMap.comp_apply, nativeLabelledClassToGlobal_strip]
  have henergy : (areaGlobalStrip u).energy = u.energy := rfl
  have hin : (nativeLabelChordEquiv.symm input).hamiltonianIntegral =
      input.hamiltonianIntegral := rfl
  have hout : (nativeLabelChordEquiv.symm output).hamiltonianIntegral =
      output.hamiltonianIntegral := rfl
  simpa only [henergy, hin, hout] using
    trineNativeClassArea_eq_energy_sub_hamiltonian (areaGlobalStrip u) hendMinus hendPlus

/-- Actual equal-ended energies differ by precisely the difference of
the retained native integer degrees, independently of regularity or index. -/
theorem nativeStrip_energy_sub_eq_degree_sub
    (u v : Strip D input output) {xMinus xPlus : TrineProduct}
    (hendMinus : ∀ t, output.val t = xMinus) (hendPlus : ∀ t, input.val t = xPlus) :
    u.energy - v.energy =
      (2 * Real.pi) *
        ((nativePolygonTotalDegree u.polygonClass - nativePolygonTotalDegree v.polygonClass : ℤ) : ℝ) := by
  have h := nativePolygonArea_sub_eq_degree_sub u.polygonClass v.polygonClass
    (u.boundary_polygonClass_eq v)
  rw [nativePolygonArea_strip_eq_energy_sub_hamiltonian u hendMinus hendPlus,
    nativePolygonArea_strip_eq_energy_sub_hamiltonian v hendMinus hendPlus] at h
  exact (sub_sub_sub_cancel_right _ _ _).symm.trans h

end JainFirst.Pairwise.NativeTorusWeights
