/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Topology.OpenPartialHomeomorph.Basic
import all TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear
import all TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Chart
import all TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
import all TauCeti.Topology.Homotopy.PuncturedStarConvex

/-!
# Oriented chart maps for the tangent Euler-number backport

Focused newer Tau Ceti helpers, adapted to the pinned local-homology API.
They compare a chart's selected local orientation with its image under a linear
coordinate change. Original file receipts are retained in EulerBackports.json.
No pinned source is replaced and no strip regularity theorem is assumed.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Module Set TauCeti
open scoped Topology

universe w

namespace OpenPartialHomeomorph

/-- Every point belongs to the source of the identity partial homeomorphism. -/
theorem mem_refl_source {X : Type*} [TopologicalSpace X] (x : X) :
    x ∈ (OpenPartialHomeomorph.refl X).source := Set.mem_univ x

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (e : OpenPartialHomeomorph X Y)

/-- The restriction of an open partial homeomorphism to its source, as a continuous map. -/
def sourceRestrict : C(e.source, Y) :=
  ⟨e.source.domRestrict e, e.continuousOn.domRestrict⟩

/-- Restricting to the source agrees pointwise with the partial homeomorphism. -/
@[simp]
theorem sourceRestrict_apply (x : e.source) : e.sourceRestrict x = e x :=
  (rfl)

/-- The restriction to the source is an open embedding. -/
theorem isOpenEmbedding_sourceRestrict : Topology.IsOpenEmbedding e.sourceRestrict :=
  e.isOpenEmbedding_restrict

/-- A point of the source is the only point of the source that `e` sends to its image. -/
theorem sourceRestrict_preimage {a : X} (ha : a ∈ e.source) :
    e.sourceRestrict ⁻¹' {e a} ⊆ ContinuousMap.subtypeVal e.source ⁻¹' {a} :=
  fun x hx ↦ e.injOn x.property ha hx


end OpenPartialHomeomorph

namespace TauCeti

section Restriction

variable {M X : Type w} [TopologicalSpace M] [T1Space M] [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] {n : ℕ}

/-- **A chart carries the local orientation it selects to the one selected by the identity chart.**
Let `φ` be a chart of `M` with values in a real inner product space `X` and `ν` an orientation of
`X`. The restriction of `φ` to its source carries the local orientation of `M` at `z` selected by
`ν` in `φ`, read in the source through excision, to the local orientation of `X` at `φ z` selected
by `ν` in the identity chart. -/
theorem _root_.OpenPartialHomeomorph.localHomologyMap_sourceRestrict_localOrientationOfOrientedChart
    (φ : OpenPartialHomeomorph M X) {z : M} (hz : z ∈ φ.source)
    (ν : Orientation ℝ X (Fin (n + 1))) (hX : finrank ℝ X = n + 1)
    (h : φ.sourceRestrict ⁻¹' {φ z} ⊆ {⟨z, hz⟩}) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) φ.sourceRestrict (S := {⟨z, hz⟩})
        (T := {φ z}) h (n + 1)
          ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hz⟩ (n + 1)).symm
            (φ.localOrientationOfOrientedChart hz ν hX)).val =
      ((OpenPartialHomeomorph.refl X).localOrientationOfOrientedChart
        (OpenPartialHomeomorph.mem_refl_source (φ z)) ν hX).val := by
  set Z := ModuleCat.of ℤ (ULift.{w} ℤ)
  set c := ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hz⟩ (n + 1)).symm
    (φ.localOrientationOfOrientedChart hz ν hX)).val
  set sR := φ.sourceRestrict
  have hsR' : sR ⁻¹' {φ z} ⊆ ContinuousMap.subtypeVal φ.source ⁻¹' {z} :=
    φ.sourceRestrict_preimage hz
  -- Read through the excision of the source, `c` is the oriented-chart local orientation, which
  -- is defined by the chart isomorphism.
  have hid : ContinuousMap.id φ.source ⁻¹' (ContinuousMap.subtypeVal φ.source ⁻¹' {z}) ⊆
      {⟨z, hz⟩} := fun x (hx : x.val = z) ↦ Subtype.ext hx
  have hc : localHomologyMap Z (ContinuousMap.subtypeVal φ.source) (S := {⟨z, hz⟩}) (T := {z})
      (fun x (hx : x.val = z) ↦ Subtype.ext hx) (n + 1) c =
        (φ.localOrientationOfOrientedChart hz ν hX).val :=
    φ.open_source.isOpenEmbedding_subtypeVal.localHomologyMap_localOrientationEquiv_symm ⟨z, hz⟩
      (φ.localOrientationOfOrientedChart hz ν hX) (fun x (hx : x.val = z) ↦ Subtype.ext hx)
  have h₁ : localHomologyMap Z sR h (n + 1) c =
      (localHomologyMap Z (ContinuousMap.id φ.source) hid (n + 1) ≫
        localHomologyMap Z sR hsR' (n + 1)) c := by
    rw [localHomologyMap_comp, localHomologyMap_congr Z (ContinuousMap.comp_id sR)]
  have h₂ : (localHomologyMap Z (ContinuousMap.id φ.source) hid (n + 1) ≫
      localHomologyMap Z sR hsR' (n + 1)) c =
      (singularHomologyComplSingletonIsoOfChart Z φ hz (n + 1)).hom
        (localHomologyMap Z (ContinuousMap.subtypeVal φ.source) (S := {⟨z, hz⟩}) (T := {z})
          (fun x (hx : x.val = z) ↦ Subtype.ext hx) (n + 1) c) := by
    erw [← localHomologyMap_subtypeVal_comp_singularHomologyComplSingletonIsoOfChart_hom Z φ hz
      (n + 1)]
    rw [← Category.assoc, localHomologyMap_comp,
      localHomologyMap_congr Z (ContinuousMap.comp_id _), ConcreteCategory.comp_apply]
  rw [h₁, h₂, hc, OpenPartialHomeomorph.coe_localOrientationOfOrientedChart,
    OpenPartialHomeomorph.coe_localOrientationOfOrientedChart]
  let e₀ := singularHomologyComplSingletonIsoOfOrientation Z (OpenPartialHomeomorph.refl X)
    (OpenPartialHomeomorph.mem_refl_source (φ z)) ν hX
  apply (ConcreteCategory.bijective_of_isIso e₀.hom).1
  rw [← ConcreteCategory.comp_apply, ← singularHomologyComplSingletonIsoOfOrientation_hom_eq,
    Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]

end Restriction

section InnerProduct

variable {X Y : Type w} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {n : ℕ}

/-- A linear isometry carries the local orientation at the origin selected by `ν` in the identity
chart to the one selected by the transported orientation in the identity chart: both are read
through the connecting morphism, radial projection, and the sphere generators, which the isometry
preserves. -/
theorem _root_.LinearIsometryEquiv.localHomologyMap_localOrientationOfOrientedChart_refl
    (f : X ≃ₗᵢ[ℝ] Y) (ν : Orientation ℝ X (Fin (n + 1))) (hX : finrank ℝ X = n + 1)
    (hY : finrank ℝ Y = n + 1)
    (h : (⟨f, f.continuous⟩ : C(X, Y)) ⁻¹' {0} ⊆ {0}) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) (⟨f, f.continuous⟩ : C(X, Y)) h (n + 1)
        ((OpenPartialHomeomorph.refl X).localOrientationOfOrientedChart
          (OpenPartialHomeomorph.mem_refl_source _) ν hX).val =
      ((OpenPartialHomeomorph.refl Y).localOrientationOfOrientedChart
        (OpenPartialHomeomorph.mem_refl_source _)
        (ν.map _ f.toLinearEquiv) hY).val := by
  set R := ModuleCat.of ℤ (ULift.{w} ℤ)
  let eX := singularHomologyComplSingletonIsoOfOrientation R (OpenPartialHomeomorph.refl X)
    (OpenPartialHomeomorph.mem_refl_source 0) ν hX
  let eY := singularHomologyComplSingletonIsoOfOrientation R (OpenPartialHomeomorph.refl Y)
    (OpenPartialHomeomorph.mem_refl_source 0) (ν.map _ f.toLinearEquiv) hY
  -- Radial projection onto the unit spheres commutes with the isometry.
  have hsq : TopPair.Hom.snd (TopPair.ofSubsetMap (X := TopCat.of X) (Y := TopCat.of Y)
        (TopCat.ofHom (⟨f, f.continuous⟩ : C(X, Y))) (B := {0}ᶜ) (B' := {0}ᶜ)
        ((Set.mapsTo_preimage _ _).mono_left (Set.compl_subset_compl.2 h))) ≫
      TopCat.ofHom (complSingletonHomotopyEquivSphere (0 : Y)).toFun =
      TopCat.ofHom (complSingletonHomotopyEquivSphere (0 : X)).toFun ≫
        TopCat.ofHom ⟨f.toLinearIsometry.unitSphereMap,
          f.toLinearIsometry.continuous_unitSphereMap⟩ := by
    ext z
    erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    refine (coe_complSingletonHomotopyEquivSphere_apply (0 : Y) _).trans ?_
    erw [TopPair.ofSubsetMap_snd_apply]
    simp only [TopCat.hom_ofHom, ContinuousMap.coe_mk, sub_zero,
      LinearIsometry.coe_unitSphereMap_apply, LinearIsometryEquiv.coe_toLinearIsometry,
      f.norm_map, ← map_smul]
    convert (congrArg f (coe_complSingletonHomotopyEquivSphere_apply (0 : X) z)).symm
      using 1; simp only [sub_zero]
  have key : localHomologyMap R (⟨f, f.continuous⟩ : C(X, Y)) h (n + 1) ≫ eY.hom = eX.hom := by
    simp only [eX, eY, singularHomologyComplSingletonIsoOfOrientation_refl_hom]
    rw [localHomologyMap_def, ← TopPair.reducedSingularHomologyδ_naturality_assoc]
    congr 1
    -- The composite is only type-correct after unfolding the subspace of the pair.
    erw [← Functor.map_comp_assoc, hsq, Functor.map_comp_assoc]
    exact congrArg _ (reducedSingularHomologySphereIsoOfOrientation_hom_naturality R ν
      (ν.map _ f.toLinearEquiv) f rfl hX)
  rw [OpenPartialHomeomorph.coe_localOrientationOfOrientedChart,
    OpenPartialHomeomorph.coe_localOrientationOfOrientedChart]
  apply (ConcreteCategory.bijective_of_isIso eY.hom).1
  rw [← ConcreteCategory.comp_apply, key]
  exact (eX.inv_hom_id_apply 1).trans (eY.inv_hom_id_apply 1).symm

end InnerProduct

end TauCeti

namespace Orientation

variable {X : Type w} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {n : ℕ}

/-- **The local orientation of an orientation in the identity chart.** In a real inner product
space `X` of dimension `n + 1`, the local orientation at the origin selected by an orientation `ν`
(`Orientation.localOrientation`) is the one selected by `ν` in the identity chart of `X`. -/
theorem localOrientation_eq_localOrientationOfOrientedChart_refl
    (ν : Orientation ℝ X (Fin (n + 1))) (hX : finrank ℝ X = n + 1) :
    ν.localOrientation hX = (OpenPartialHomeomorph.refl X).localOrientationOfOrientedChart
      (OpenPartialHomeomorph.mem_refl_source _) ν hX := by
  have := FiniteDimensional.of_finrank_eq_succ hX
  -- Compare both with the Euclidean model through a linear isometry.
  let f : X ≃ₗᵢ[ℝ] Model.{w} n :=
    ((stdOrthonormalBasis ℝ X).reindex ((finCongr hX).trans Equiv.ulift.symm)).repr
  have hM : finrank ℝ (Model.{w} n) = n + 1 := finrank_euclideanSpace_ulift_fin (n + 1)
  have hmap := localOrientation_map f.toContinuousLinearEquiv ν hX hM
  rw [localOrientation_euclideanSpace] at hmap
  apply Subtype.ext
  apply (ConcreteCategory.bijective_of_isIso (TopPair.singularHomologyMap
    f.toContinuousLinearEquiv.complZeroPairIso.hom (ModuleCat.of ℤ (ULift.{w} ℤ)) (n + 1))).1
  rw [← LocalOrientation.coe_map, ← hmap, ContinuousLinearEquiv.complZeroPairIso_hom]
  have h := f.localHomologyMap_localOrientationOfOrientedChart_refl ν hX hM
    (fun x hx ↦ by simpa using hx)
  rw [← localHomologyMap_def]
  exact h.symm

end Orientation

namespace TauCeti

section Chart

variable {M X F : Type w} [TopologicalSpace M] [T1Space M] [NormedAddCommGroup X]
  [InnerProductSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- **An oriented chart, followed by a linear equivalence, reads the local orientation it selects
as the local orientation of the transported orientation.** Let `φ` be a chart of `M` with values in
a real inner product space `X`, `ν` an orientation of `X`, and `L : X ≃L[ℝ] F` a linear
equivalence. The map `x ↦ L (φ x - φ z)` on the source of `φ` carries the local orientation of `M`
at `z` selected by `ν` in `φ`, read in the source through excision, to the local orientation of `F`
at the origin selected by the transported orientation `ν.map L`. -/
theorem _root_.OpenPartialHomeomorph.localHomologyMap_chart_localOrientationOfOrientedChart
    (φ : OpenPartialHomeomorph M X) {z : M} (hz : z ∈ φ.source) (L : X ≃L[ℝ] F)
    (ν : Orientation ℝ X (Fin (n + 1))) (hX : finrank ℝ X = n + 1) (hF : finrank ℝ F = n + 1)
    (h : (((L : X →L[ℝ] F) : C(X, F)).comp
      ((⟨fun y ↦ y - φ z, by fun_prop⟩ : C(X, X)).comp φ.sourceRestrict)) ⁻¹' {0} ⊆ {⟨z, hz⟩}) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ))
        (((L : X →L[ℝ] F) : C(X, F)).comp
          ((⟨fun y ↦ y - φ z, by fun_prop⟩ : C(X, X)).comp φ.sourceRestrict))
        (S := {⟨z, hz⟩}) (T := {0}) h (n + 1)
        ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hz⟩ (n + 1)).symm
          (φ.localOrientationOfOrientedChart hz ν hX)).val =
      ((ν.map _ L.toLinearEquiv).localOrientation hF).val := by
  set Z := ModuleCat.of ℤ (ULift.{w} ℤ)
  set c := ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hz⟩ (n + 1)).symm
    (φ.localOrientationOfOrientedChart hz ν hX)).val
  -- Factor the canonical map into the restricted chart, the centering translation, and `L`.
  set sR := φ.sourceRestrict
  let T : C(X, X) := ⟨fun y ↦ y - φ z, by fun_prop⟩
  let Lc : C(X, F) := ((L : X →L[ℝ] F) : C(X, F))
  have hsR : sR ⁻¹' {φ z} ⊆ {⟨z, hz⟩} := fun x hx ↦ Subtype.ext (φ.sourceRestrict_preimage hz hx)
  have hT : T ⁻¹' {0} ⊆ {φ z} := fun y hy ↦ sub_eq_zero.1 hy
  have hL : Lc ⁻¹' {0} ⊆ {0} := fun y hy ↦ by simpa [Lc] using hy
  have hcomp : localHomologyMap Z (Lc.comp (T.comp sR)) h (n + 1) =
      localHomologyMap Z sR hsR (n + 1) ≫
      localHomologyMap Z T hT (n + 1) ≫ localHomologyMap Z Lc hL (n + 1) := by
    rw [localHomologyMap_comp, localHomologyMap_comp,
      localHomologyMap_congr Z (ContinuousMap.comp_assoc Lc T sR).symm]
  -- The restricted chart carries `c` to the local orientation of `X` at `φ z` selected by `ν` in
  -- the identity chart.
  have hA := φ.localHomologyMap_sourceRestrict_localOrientationOfOrientedChart hz ν hX hsR
  -- The translation carries it to the local orientation at the origin, which `L` carries to the
  -- local orientation selected by `ν.map L`.
  have hB := localHomologyMap_translate_localOrientationOfOrientedChart_refl
    (OpenPartialHomeomorph.mem_refl_source (φ z)) (OpenPartialHomeomorph.mem_refl_source 0)
    (by simpa only [zero_add] using hT) ν hX
  simp only [zero_add] at hB
  have hC : localHomologyMap Z Lc hL (n + 1)
      ((OpenPartialHomeomorph.refl X).localOrientationOfOrientedChart
        (OpenPartialHomeomorph.mem_refl_source 0) ν hX).val =
      ((ν.map _ L.toLinearEquiv).localOrientation hF).val := by
    rw [Orientation.localOrientation_map L ν hX hF, LocalOrientation.coe_map,
      ← Orientation.localOrientation_eq_localOrientationOfOrientedChart_refl,
      ContinuousLinearEquiv.complZeroPairIso_hom, ← localHomologyMap_def]
  rw [hcomp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hA, hB, hC]

end Chart

end TauCeti
