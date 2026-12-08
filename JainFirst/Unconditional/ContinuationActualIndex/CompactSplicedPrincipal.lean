module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactSplice
public import JainFirst.Unconditional.ContinuationActualIndex.SplicedShearArea
public import JainFirst.Unconditional.ContinuationActualIndex.CompactifiedFredholm
public import TauCeti.Geometry.Symplectic.AlmostComplex.Topology

/-! Read the exact compatible principal on the compactified square after
the same symplectic spliced shear. Both end paths are the truly transformed
original transverse ACS fields, not new terminal structures. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 GraphTrace Native.StripAnalysis
open JainFirst.Unconditional.ContinuationActualIndex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1600000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

local notation "Square" => (ChordInterval × ChordInterval)
local notation "R²" => EuclideanSpace ℝ (Fin 2)

variable {D : Type} [Fintype D]

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Endo" => (Fibre →L[ℝ] Fibre)
local notation "ωE" => (nativeLiftedCollarForm.prod (sphereProductForm D))

/-- The principal pullback uses the literal original bounded shear and
its exact inverse, including the full left and right width coordinates. -/
theorem exists_continuationIndex_compactSplicedCompatiblePrincipal
    (hω : (ωE).IsNondegenerate) (p : Target)
    (J : C(Square,AlmostComplexStructure Fibre))
    (hJ : ∀ q, (hω.symplecticFormAt p).Compatible (J q))
    (hJs : ContDiffOn ℝ ∞ (stripAlmostComplexPrincipal (J ∘ continuationIndexCompactifiedPoint)) closedStrip)
    (am ap : ℝ) :
    ∃ K : C(Square,AlmostComplexStructure Fibre),
      (∀ q, (hω.symplecticFormAt p).Compatible (K q)) ∧
      ContDiffOn ℝ ∞ (stripAlmostComplexPrincipal (K ∘ continuationIndexCompactifiedPoint)) closedStrip ∧
      (∀ s (t : ChordInterval) (x : Fibre),
        J (stripParameter s,t) (continuationIndexSplicedShear am ap (s,t) x) =
        continuationIndexSplicedShear am ap (s,t) (K (stripParameter s,t) x)) ∧
      (∀ t, K (chordStart,t) = (J (chordStart,t)).transport
        (continuationIndexFibreShearEquiv ((t : ℝ)*am)).symm.toLinearEquiv) ∧
      (∀ t, K (chordFinish,t) = (J (chordFinish,t)).transport
        (continuationIndexFibreShearEquiv ((t : ℝ)*ap)).symm.toLinearEquiv) := by
  obtain ⟨k,hk,hki,hL,hR⟩ := exists_continuationIndex_compactSpliceFibre (D := D) am ap
  let σ := hω.symplecticFormAt p
  let A (q : Square) := continuationIndexFibreShearEquiv (D := D) (k q)
  let K (q : Square) := (J q).transport (A q).symm.toLinearEquiv
  let a : Square → Endo := fun q ↦ continuationIndexFibreShear (k q)
  let b : Square → Endo := fun q ↦ continuationIndexFibreShear (-k q)
  let j : Square → Endo := fun q ↦ (J q).toLinearMap.toContinuousLinearMap
  have hKq (q : Square) : (K q).toLinearMap.toContinuousLinearMap = (b q).comp ((j q).comp (a q)) := by
    apply ContinuousLinearMap.ext
    intro x
    change ((J q).transport (A q).symm.toLinearEquiv) x = b q (j q (a q x))
    exact AlmostComplexStructure.transport_apply (J q) (A q).symm.toLinearEquiv x
  have hAc : Continuous a := (contDiff_continuationIndexFibreShear (D := D)).continuous.comp k.continuous
  have hBc : Continuous b := (contDiff_continuationIndexFibreShear (D := D)).continuous.comp k.continuous.neg
  have hJc : Continuous j := AlmostComplexStructure.continuous_iff.mp J.continuous
  have hKc : Continuous K := AlmostComplexStructure.continuous_iff.mpr
    ((hBc.clm_comp (hJc.clm_comp hAc)).congr fun q ↦ (hKq q).symm)
  have hArea (q : Square) : σ.Compatible (K q) := by
    have h := continuationIndexSplicedShear_normalized_compatible hω p (k q) (k q)
      (0,1) (J q) (hJ q)
    simpa only [Real.smoothTransition.zero_of_nonpos (le_rfl : (0 : ℝ) ≤ 0),
      sub_zero,one_mul,zero_mul,add_zero,K,A,σ] using h
  let a' := continuationIndexSplicedShear (D := D) am ap
  let b' := continuationIndexSplicedShear (D := D) (-am) (-ap)
  have hKclosed : ContDiffOn ℝ ∞ (stripAlmostComplexPrincipal (K ∘ continuationIndexCompactifiedPoint)) closedStrip := by
    have hA := (contDiff_continuationIndexSplicedShear (D := D) am ap).contDiffOn (s := closedStrip)
    have hB := (contDiff_continuationIndexSplicedShear (D := D) (-am) (-ap)).contDiffOn (s := closedStrip)
    refine (hB.clm_comp (hJs.clm_comp hA)).congr fun z hz ↦ ?_
    let q := (stripParameter z.1,chordParameter z.2)
    change (K q).toLinearMap.toContinuousLinearMap = (b' z).comp ((j q).comp (a' z))
    rw [hKq]
    change (continuationIndexFibreShear (-k q)).comp ((j q).comp (continuationIndexFibreShear (k q))) = _
    have ht : (chordParameter z.2 : ℝ) = z.2 :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
    have hh := hk z.1 (chordParameter z.2)
    have hh' := hki z.1 (chordParameter z.2)
    rw [ht] at hh hh'
    rw [hh,hh']
  refine ⟨⟨K,hKc⟩,hArea,hKclosed,?_,?_,?_⟩
  · intro s t x
    let q : Square := (stripParameter s,t)
    have hs (y : Fibre) : continuationIndexSplicedShear am ap (s,t) y = A q y := by
      exact (DFunLike.congr_fun (hk s t) y).symm
    change J q (continuationIndexSplicedShear am ap (s,t) x) =
      continuationIndexSplicedShear am ap (s,t) (K q x)
    rw [hs x,hs (K q x)]
    change J q (A q x) = A q (((J q).transport (A q).symm.toLinearEquiv) x)
    rw [AlmostComplexStructure.transport_apply]
    exact ((A q).apply_symm_apply (J q (A q x))).symm
  · intro t
    change (J (chordStart,t)).transport
      (continuationIndexFibreShearEquiv (k (chordStart,t))).symm.toLinearEquiv = _
    rw [hL]
  · intro t
    change (J (chordFinish,t)).transport
      (continuationIndexFibreShearEquiv (k (chordFinish,t))).symm.toLinearEquiv = _
    rw [hR]

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_continuationIndex_compactSplicedCompatiblePrincipal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_continuationIndex_compactSplicedCompatiblePrincipal
