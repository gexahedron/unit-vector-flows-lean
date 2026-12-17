module

public import JainFirst.Native.NativeRelativeHilbertFamily
public import JainFirst.Floer.V4.PairExistence.ChordFlowPhysicalFreeRegion
public import JainFirst.Floer.V4.PairExistence.RoundGraphFreeRegularRegions
import all JainFirst.Floer.V4.PairExistence.ChordFlowPhysicalFreeRegion
import all JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
import all JainFirst.Native.SliceBlockGeometry

/-! The compatible Hilbert family with the graph's actual moving chord collars. -/

public noncomputable section

open Filter Function Manifold Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer JainFirst.Analysis JainFirst.Native.Slice.Block.F3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 150000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Mₛ" => (D → UnitSphere)
local notation "Ambient" => (D → Vec3)
local notation "Iₛ" => sphereProductModel D
local notation "F" => sphereProductForm D
local notation "hσ" => (SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D))
local notation "J₀" => potentialProductStructure D
local notation "i" => sphereProductInclusion D
local notation "ν" => sphereProductNormalize D
local notation "Λ" => HilbertParameters
local notation "Pair" => StripData (I := Iₛ) F
local notation "Ref" => roundGraphHeightPairData G φ
local notation "Brace" => (Option V2.Label)
local notation "L" X => V2.decoratedLabels G X

/-- Exact data of one relative family, including the coefficients used for its
Banach parameter derivative and the original time-dependent chord collar. -/
structure RoundGraphRelativeHilbertPair (X Y : Option V2.Label) (U : Set Mₛ) where
  support : Compacts (ℝ × Ambient)
  cutoff : ℝ × Ambient → ℝ
  radius : ℝ
  data : Λ → Pair
  coverage : Icc (0 : ℝ) 1 ×ˢ range i ⊆ interior (support : Set (ℝ × Ambient))
  smoothCutoff : ContDiff ℝ ∞ cutoff
  radius_pos : 0 < radius
  cutoff_support : ∀ q : ℝ × Mₛ, cutoff (q.1, i q.2) ≠ 0 ↔ q ∈ chordFlowFreeTarget (Ref X Y) U
  sameHamiltonian : ∀ param, (data param).hamiltonian = (Ref X Y).hamiltonian
  jointSmooth : JointStripComplexSmooth (fun param ↦ (data param).complexStructure)
  coefficient : ∀ q : Λ × (ℝ × Mₛ),
    (fun C : TangentSpace Iₛ q.2.2 →L[ℝ] TangentSpace Iₛ q.2.2 ↦
      C.toLinearMap ∈ ((hσ).symplecticFormAt q.2.2).compatibleCayleyBall
        ((J₀).almostComplexStructureAt q.2.2) ∧
      (data q.1).complexStructure.tangentEndomorphism q.2 =
        (J₀).toEndomorphism q.2.2 * (1 + C) * Ring.inverse (1 - C))
      (nativeRelativeHilbertCoefficient F J₀ i ν support cutoff
        ((OpenPartialHomeomorph.univBall (0 : Λ) radius) q.1) q.2)
  frozen : ∀ param (q : ℝ × Mₛ), q ∉ chordFlowFreeTarget (Ref X Y) U →
    (data param).complexStructure.tangentEndomorphism q = (J₀).toEndomorphism q.2

/-- All ordered graph pairs admit one relative Hilbert family with the exact
height Hamiltonians. Every family member keeps the round structure on the
same moving collars and therefore has true free regular regions. -/
theorem exists_roundGraphRelativeHilbertPairs :
    ∃ U : Brace → Brace → Set Mₛ, (∀ X Y, IsClosed (U X Y)) ∧
      (∀ X Y (g : HamiltonianChord (I := Iₛ) (Ref X Y) (L X) (L Y)),
        g.val chordStart ∈ interior (U X Y)) ∧
      ∃ family : ∀ X Y, RoundGraphRelativeHilbertPair G φ X Y (U X Y),
        ∀ param : Λ, let pairs := fun X Y ↦ (family X Y).data param
          RoundGraphChordGraphNeighborhoods G pairs ∧
          ∀ (X Y : Brace) (input output : HamiltonianChord (I := Iₛ) (pairs X Y) (L X) (L Y))
            (u : Strip (pairs X Y) input output), u.Nonstationary →
            ∃ W : Set (ℝ × ℝ), IsOpen W ∧ W.Nonempty ∧
              ∀ z ∈ W, z ∈ openStrip ∧
                (z.2, stripMap u.map z) ∈ chordFlowFreeTarget (Ref X Y) (U X Y) ∧
                stripTimeDerivative (pairs X Y) u.map z ≠ 0 ∧
                (𝓝 (z.2, stripMap u.map z)).comap (fun w ↦ (w.2, stripMap u.map w)) ≤ 𝓝 z := by
  classical
  obtain ⟨U, hClosed, hInterior, hRegions⟩ := exists_roundGraphFreeRegularRegions G φ
  have hComp (x : Mₛ) : ((hσ).symplecticFormAt x).Compatible ((J₀).almostComplexStructureAt x) :=
    (Native.Slice.Block.productStructure_compatible D).compatibleAt x
  have hAll (X Y : Brace) : Nonempty (RoundGraphRelativeHilbertPair G φ X Y (U X Y)) := by
    let O := chordFlowFreeTarget (Ref X Y) (U X Y)
    have hO : IsOpen O := isOpen_chordFlowFreeTarget (Ref X Y) hσ (hClosed X Y)
    obtain ⟨K, χ, r, pair, hK, hχ, hr, hSupp, hH, hJs, hCoeff, _, hFrozen⟩ :=
      exists_nativeRelativeHilbertFamily F hσ J₀ i ν
        (sphereProductAmbientOpen D).isOpen (sphereProductInclusion_contMDiff D)
        (contMDiffOn_sphereProductNormalize D)
        (fun x _ ↦ sphereProductInclusion_mem_ambientOpen D x) (sphereProductNormalize_inclusion D)
        hComp (Ref X Y) hO (show O ⊆ Ioo (0 : ℝ) 1 ×ˢ univ from inter_subset_left)
    exact ⟨⟨K, χ, r, pair, hK, hχ, hr, hSupp, hH, hJs, hCoeff, hFrozen⟩⟩
  let family (X Y : Brace) := (hAll X Y).some
  refine ⟨U, hClosed, hInterior, family, fun param ↦ ?_⟩
  let pairs (X Y : Brace) := (family X Y).data param
  have hH (X Y : Brace) : (pairs X Y).hamiltonian = (Ref X Y).hamiltonian :=
    (family X Y).sameHamiltonian param
  have hFlow (X Y : Brace) : chordFlow (pairs X Y) = chordFlow (Ref X Y) := by
    unfold chordFlow chordVectorField
    rw [hH X Y]
  have hFr (X Y : Brace) (q : ℝ × Mₛ) (hq : chordFlow (pairs X Y) q.1 0 q.2 ∈ U X Y) :
      (pairs X Y).complexStructure.tangentEndomorphism q = (J₀).toEndomorphism q.2 := by
    apply (family X Y).frozen param q
    intro hh
    exact hh.2 (by rw [← hFlow X Y]; exact hq)
  obtain ⟨hOpen, hFree⟩ := hRegions pairs hH hFr
  refine ⟨hOpen, fun X Y input output u hu ↦ ?_⟩
  obtain ⟨W, hW, hWne, hPoints⟩ := hFree X Y input output u hu
  refine ⟨W, hW, hWne, ?_⟩
  have hh := chordFlow_physical_freeRegion (pairs X Y) hσ u hPoints
  simpa only [chordFlowFreeTarget, hFlow X Y] using hh

end JainFirst.Floer.V4
