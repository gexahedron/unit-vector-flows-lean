module

public import JainFirst.Pairwise.NativeCylindricalAdmissibleRegion
public import JainFirst.Pairwise.CobordismFixedBoundaryHilbertFamilyOnFreeRegion
public import JainFirst.Pairwise.NativeCylindricalActualEndGeometry
public import JainFirst.Pairwise.NativeCylindricalTraceArea
import all TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# An admissible Hilbert family on the original cylindrical target

This constructs supported compatible perturbations of the exact native
datum used by the paper.  The family retains a cutoff active at every point
of the permitted central region, the native Cayley coefficient of the
separable Hilbert parameters, and the original full Hamiltonian.  It is
not a selection of regular parameters: that subsequent analytic action
must use this same family.
-/

@[expose] public noncomputable section

open Bundle Function Set TauCeti TopologicalSpace
open scoped Topology ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalAdmissible

open Analysis Floer Floer.V4 GraphTrace Native.Slice.Block.F3

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

variable (D : Type) [Fintype D]

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance : IsManifold (sphereProductModel D) ∞ (D → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

abbrev form : SmoothTwoForm (Model D) (Target D) := NativeCylindricalEdgeFirst.edgeForm D

theorem form_isSymplectic : (form D).IsSymplectic :=
  SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
    (sphereProductForm_isSymplectic D)

abbrev nondegenerate := (form_isSymplectic D).isNondegenerate

local notation "ι" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "Λ" => HilbertParameters
local notation "Time" => ℝ × Target D
local notation "EndAt" x:max => TangentSpace (Model D) x →L[ℝ] TangentSpace (Model D) x
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "End" => Fibre →L[ℝ] Fibre

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  (base : StripData (form D))

/-- A constructed family retaining its complete native Hilbert/Cayley
representation.  The active cutoff covers the full free region, not a
finite collection of previously chosen strips. -/
structure Family where
  ambientOpen : Set (Ambient D)
  ambientOpen_isOpen : IsOpen ambientOpen
  normalize : Ambient D → Target D
  normalize_smooth : ContMDiffOn 𝓘(ℝ, Ambient D) (Model D) ∞ normalize ambientOpen
  inclusion_mem : MapsTo ι univ ambientOpen
  normalize_inclusion : LeftInverse normalize ι
  baseCoefficient : ∀ q : Time, EndAt q.2
  support : Compacts (ℝ × Ambient D)
  cutoff : ℝ × Ambient D → ℝ
  radius : ℝ
  data : Λ → StripData (form D)
  base_valid : ∀ q : Time, (baseCoefficient q).toLinearMap ∈
    ((nondegenerate D).symplecticFormAt q.2).compatibleCayleyBall
      ((base.complexStructure.freezeSmooth 0).almostComplexStructureAt q.2)
  base_eq : ∀ q : Time, base.complexStructure.tangentEndomorphism q =
    compatibleCayleyFormula
      (show End from (base.complexStructure.freezeSmooth 0).toEndomorphism q.2)
      (baseCoefficient q)
  cutoff_smooth : ContDiff ℝ ∞ cutoff
  cutoff_range : range cutoff ⊆ Icc (0 : ℝ) 1
  cutoff_active : ∀ q : Time, cutoff (q.1, ι q.2) ≠ 0 ↔ q ∈ freeRegion D W
  cutoff_support : tsupport cutoff ⊆ interior (support : Set (ℝ × Ambient D))
  radius_pos : 0 < radius
  sameHamiltonian : ∀ b : Λ, (data b).hamiltonian = base.hamiltonian
  jointSmooth : JointStripComplexSmooth (fun b ↦ (data b).complexStructure)
  coefficient : ∀ b (q : Time),
    (fun C : EndAt q.2 ↦
      C.toLinearMap ∈ ((nondegenerate D).symplecticFormAt q.2).compatibleCayleyBall
        ((base.complexStructure.freezeSmooth 0).almostComplexStructureAt q.2) ∧
      (data b).complexStructure.tangentEndomorphism q =
        compatibleCayleyFormula
          (show End from (base.complexStructure.freezeSmooth 0).toEndomorphism q.2) C)
      (baseCoefficient q +
        nativeRelativeHilbertCoefficient (form D) (base.complexStructure.freezeSmooth 0)
          ι normalize support cutoff
          ((OpenPartialHomeomorph.univBall (0 : Λ) radius) b) q)
  frozen : ∀ b q, b = 0 ∨ q ∉ freeRegion D W →
    (data b).complexStructure.tangentEndomorphism q =
      base.complexStructure.tangentEndomorphism q

/-- Every actual native baseline admits a rich supported compatible
Hilbert family on this precise full target and free region. -/
theorem exists_family : Nonempty (Family D W base) := by
  let _ : Nonempty (Target D) := inferInstance
  obtain ⟨U, hU, hImage, _, normalize, hNormalize, hLeft⟩ :=
    (cobordismFixedBoundary_fullAmbientInclusion D).exists_contMDiffOn_retraction
      isOpen_univ (subset_univ _)
  obtain ⟨C₀, K, χ, S, r, family, hC₀, hBase, hχ, hχRange, hActive,
      hSupport, _, hr, hH, hSmooth, hCoeff, hFrozen⟩ :=
    exists_nativeRelativeHilbertFamily_of_relativelyCompactFreeRegion
      (form D) (nondegenerate D) ι normalize hU
      (cobordismFixedBoundary_fullAmbientInclusion D).contMDiff
      (fullAmbientInclusion_isClosedEmbedding D) hNormalize
      (fun x _ ↦ hImage (mem_range_self x)) hLeft base
      (freeRegion_isOpen D W) (freeRegion_closure_isCompact D W)
  exact ⟨⟨U, hU, normalize, hNormalize, (fun x _ ↦ hImage (mem_range_self x)), hLeft,
    C₀, K, χ, r, family, hC₀, hBase, hχ, hχRange, hActive, hSupport, hr,
    hH, hSmooth, hCoeff, hFrozen⟩⟩

namespace Family

variable {D W base} (F : Family D W base)

/-- The constructed ambient cutoff has an actual active point on the
native target, even before a strip or regular parameter is selected. -/
theorem active_point : ∃ q : ℝ × Target D, F.cutoff (q.1, ι q.2) ≠ 0 := by
  obtain ⟨q, hq⟩ := freeRegion_nonempty D W
  exact ⟨q, (F.cutoff_active q).2 hq⟩

private theorem stripData_eq_of {A B : StripData (form D)}
    (hH : A.hamiltonian = B.hamiltonian) (hJ : A.complexStructure = B.complexStructure) :
    A = B := by
  rcases A with ⟨HA, JA, tA, iA⟩
  rcases B with ⟨HB, JB, tB, iB⟩
  dsimp only at hH hJ
  subst hH hJ
  rfl

/-- Parameter zero is the entire original strip datum, including its
Hamiltonian and all real transverse times. -/
theorem data_zero : F.data 0 = base := by
  apply stripData_eq_of (F.sameHamiltonian 0)
  apply ContMDiffAlmostComplexStructureFamily.ext
  intro q v
  exact DFunLike.congr_fun (F.frozen 0 q (Or.inl rfl)) v

theorem boundary_readback (b : Λ) (t : ℝ) (x : Target D)
    (ht : t = 0 ∨ t = 1) :
    (F.data b).complexStructure.tangentEndomorphism (t, x) =
      base.complexStructure.tangentEndomorphism (t, x) :=
  F.frozen b (t, x) (Or.inr (not_mem_freeRegion_of_boundary_time D W t x ht))

theorem exterior_readback (b : Λ) (t : ℝ) (x : Target D)
    (hx : x.1.1 ∈ NativeCylindricalDiagonal.exteriorRegion W) :
    (F.data b).complexStructure.tangentEndomorphism (t, x) =
      base.complexStructure.tangentEndomorphism (t, x) :=
  F.frozen b (t, x) (Or.inr (not_mem_freeRegion_of_exterior D W t x hx))

theorem incoming_graph_readback (b : Λ) (t : ℝ) (x : Target D)
    (hx : x.1.1.im = W.incomingProfile x.1.1.re) :
    (F.data b).complexStructure.tangentEndomorphism (t, x) =
      base.complexStructure.tangentEndomorphism (t, x) :=
  F.frozen b (t, x) (Or.inr (incoming_graph_not_mem_freeRegion D W t x hx))

theorem outgoing_graph_readback (b : Λ) (t : ℝ) (x : Target D)
    (hx : x.1.1.im = W.outgoingProfile x.1.1.re) :
    (F.data b).complexStructure.tangentEndomorphism (t, x) =
      base.complexStructure.tangentEndomorphism (t, x) :=
  F.frozen b (t, x) (Or.inr (outgoing_graph_not_mem_freeRegion D W t x hx))

end Family

section Actual

variable {E : Type} [Fintype E] [DecidableEq E] (edge : E)
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))

/-- The family for the original full-dart references, retained height,
stage, edge and original planar trace window. -/
abbrev ActualFamily (s : Finset E) (a : Dart E → Vec3) :=
  Family (NativeCylindricalReindex.RemainingDart edge) W
    (NativeCylindricalOriginalEnds.actualSharedData edge hRef upper hUpper s a
      (R * horizontalTraceRotation.im))

theorem exists_actualFamily (s : Finset E) (a : Dart E → Vec3) :
    Nonempty (ActualFamily W edge hRef upper hUpper s a) :=
  exists_family _ W _

end Actual

end JainFirst.Pairwise.NativeCylindricalAdmissible
