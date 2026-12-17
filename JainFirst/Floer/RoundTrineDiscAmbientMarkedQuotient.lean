module

public import JainFirst.Floer.RoundTrineDiscAmbientSlice
public import JainFirst.Floer.RoundTrineDiscNativeMarkedCoverage
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import all JainFirst.Floer.RoundTrineDiscAmbientCoordinates
import all JainFirst.DiscSobolevBoundaryChart
import all JainFirst.Floer.Disc

/-!
# Transport of the exact marked quotient to the original real jet carrier

Restrict the actual source linear equivalence to its exact marked
kernel and to the genuine nonlinear residual zeros. Its quotient
chart has an actual open jet neighbourhood as source and reads
the normalized representative on the entire closed disc.
-/

public noncomputable section

open Complex Function Manifold Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev JainFirst.PaperFaithful.Pearl2
open scoped ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 115000
set_option maxHeartbeats 4700000

local notation "V" => TrineComplexCoordinates
local notation "K" => closedBall (0 : ℂ) 1

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- The native normalized derivative slice is carried onto the exact
weak centre slice, with no change of its underlying raw state. -/
@[expose]
def roundTrineDiscAmbientWeakSliceEquiv (hq : 2 < q) (i : Fin 3) :
    (roundTrineDiscAmbientSlice hq i).ker ≃L[ℝ] RoundTrineDiscCentreSlice hq i := by
  let G := roundTrineDiscAmbientWeakEquiv hq i
  let C := (roundTrineDiscAmbientSlice hq i).ker
  let D := RoundTrineDiscCentreSlice hq i
  have he : C.map G.toLinearMap = D := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (roundTrineDiscAmbientSlice_ker_iff hq i y).1 hy
    · intro hx
      have hh : G (G.symm x) ∈ D := (G.apply_symm_apply x).symm ▸ hx
      exact ⟨G.symm x, (roundTrineDiscAmbientSlice_ker_iff hq i _).2 hh, G.apply_symm_apply x⟩
  exact ContinuousLinearEquiv.ofSubmodules G C D he

@[simp] theorem roundTrineDiscAmbientWeakSliceEquiv_apply (hq : 2 < q) (i : Fin 3)
    (x : (roundTrineDiscAmbientSlice hq i).ker) :
    (roundTrineDiscAmbientWeakSliceEquiv hq i x).val =
      roundTrineDiscAmbientWeakEquiv hq i x.val := by
  simp [roundTrineDiscAmbientWeakSliceEquiv]

/-- An actual weak marked quotient chart transports to the original
real native zero carrier, with an ambient open chart-source equality
and exact whole-disc representative readback. -/
theorem exists_roundTrineDiscAmbientMarkedQuotient_of_weakChart (hq : 2 < q) (i : Fin 3)
    (g : TriangleRotationGroup) (e : RoundTrineDiscBoundaryChart hq i)
    {Y : Type} [Zero Y] (f : RoundTrineDiscAmbientGraph (q := q) i → Y) (hf₀ : f 0 = 0)
    (hzero : triangleDiscNonlinearDbar hq i e 0 = 0)
    (U : Set (RoundTrineDiscAmbientGraph (q := q) i)) (hU : IsOpen U) (hU₀ : 0 ∈ U)
    (map : RoundTrineDiscAmbientGraph (q := q) i → ℂ → TrineProduct)
    (hF : ∀ x ∈ U, f x = 0 ↔
      triangleDiscNonlinearDbar hq i e (roundTrineDiscAmbientWeakEquiv hq i x) = 0)
    (hread : ∀ x ∈ U, ∀ z : K, map x z ∈ (trineRotatedAffineChart i g).source ∧
      trineRotatedAffineChart i g (map x z) =
        representativeL hq (e (roundTrineDiscAmbientWeakEquiv hq i x)).val z)
    (Q : OpenPartialHomeomorph (RoundTrineDiscMarkedWeakZero hq i e)
      (DiscModuli (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i)))
    (hQ₀ : (⟨0, hzero⟩ : RoundTrineDiscMarkedWeakZero hq i e) ∈ Q.source)
    (hQref : Q ⟨0, hzero⟩ = Quotient.mk _ (triangleRotatedReference i g))
    (hQ : ∀ ξ ∈ Q.source,
      ∃ u : MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i),
        (u.mark 0 : ℂ) = 1 ∧ Q ξ = Quotient.mk _ u ∧
        MapsTo u.map.val closedDisc (trineRotatedAffineChart i g).source ∧
        ∀ z : K, representativeL hq (e ξ.val.val).val z =
          trineRotatedAffineChart i g (u.map.val z)) :
    ∃ (W : Set (RoundTrineDiscAmbientGraph (q := q) i))
      (C : OpenPartialHomeomorph {x : (roundTrineDiscAmbientSlice hq i).ker // f x.val = 0}
        (DiscModuli (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i))),
      IsOpen W ∧ 0 ∈ W ∧ W ⊆ U ∧ C.source = {x | x.val.val ∈ W} ∧
      C ⟨0, hf₀⟩ = Quotient.mk _ (triangleRotatedReference i g) ∧
      ∀ x ∈ C.source,
        ∃ u : MarkedDisc (L := triangle) triangleProductStructure 1 (trineDiagonalBasis i),
          (u.mark 0 : ℂ) = 1 ∧ EqOn u.map.val.toFun (map x.val.val) closedDisc ∧
          C x = Quotient.mk _ u := by
  let G := roundTrineDiscAmbientWeakSliceEquiv hq i
  let X := (roundTrineDiscAmbientSlice hq i).ker
  let Z := RoundTrineDiscCentreSlice hq i
  let X₀ : Set X := {x | f x.val = 0}
  let Z₀ : Set Z := {x | triangleDiscNonlinearDbar hq i e x.val = 0}
  let x₀ : X₀ := ⟨0, hf₀⟩
  let z₀ : Z₀ := ⟨0, hzero⟩
  let V₀ : Set X := Subtype.val ⁻¹' U
  have hV : IsOpen V₀ := hU.preimage continuous_subtype_val
  let J := G.toHomeomorph.toOpenPartialHomeomorph.restrOpen V₀ hV
  have hJ (x : X) (hx : x ∈ J.source) : x ∈ X₀ ↔ J x ∈ Z₀ := by
    have hu : x.val ∈ U := hx.2
    change f x.val = 0 ↔ triangleDiscNonlinearDbar hq i e (G x).val = 0
    rw [roundTrineDiscAmbientWeakSliceEquiv_apply]
    exact hF x.val hu
  let o := DiscSobolev.restrictBoundary J X₀ Z₀ x₀ z₀ hJ
  let C := o.trans Q
  have ho₀ : x₀ ∈ o.source := ⟨trivial, hU₀⟩
  have ho (x : X₀) (hx : x ∈ o.source) : (o x).val = G x.val :=
    DiscSobolev.restrictBoundary_apply J X₀ Z₀ x₀ z₀ hJ x hx
  have hox : o x₀ = z₀ := by
    apply Subtype.ext
    rw [ho x₀ ho₀]
    exact G.map_zero
  have hC₀ : x₀ ∈ C.source := by
    refine ⟨ho₀, ?_⟩
    change o x₀ ∈ Q.source
    rw [hox]
    exact hQ₀
  obtain ⟨O, hO, hOX⟩ := isOpen_induced_iff.mp C.open_source
  obtain ⟨O', hO', hO'X⟩ := isOpen_induced_iff.mp hO
  let W := U ∩ O'
  have hS : C.source = {x | x.val.val ∈ W} := by
    ext x
    constructor
    · intro hx
      have hu : x.val.val ∈ U := hx.1.2
      have hxO : x ∈ Subtype.val ⁻¹' O := by rw [hOX]; exact hx
      have hxO' : x.val ∈ Subtype.val ⁻¹' O' := by rw [hO'X]; exact hxO
      exact ⟨hu, hxO'⟩
    · intro hx
      rw [← hOX]
      change x.val ∈ O
      rw [← hO'X]
      exact hx.2
  have hW₀ : 0 ∈ W := by
    rw [hS] at hC₀
    exact hC₀
  refine ⟨W, C, hU.inter hO', hW₀, inter_subset_left, hS, ?_, ?_⟩
  · change Q (o x₀) = _
    rwa [hox]
  · intro x hx
    have hxU : x.val.val ∈ U := hx.1.2
    obtain ⟨u, hmark, hquo, hu, huz⟩ := hQ (o x) hx.2
    refine ⟨u, hmark, ?_, hquo⟩
    intro z hz
    let w : K := ⟨z, hz⟩
    let ψ := trineRotatedAffineChart i g
    apply ψ.injOn (hu hz) (hread x.val.val hxU w).1
    have hr : (o x).val.val = roundTrineDiscAmbientWeakEquiv hq i x.val.val := by
      rw [ho x hx.1, roundTrineDiscAmbientWeakSliceEquiv_apply]
    have h := huz w
    rw [hr] at h
    exact h.symm.trans (hread x.val.val hxU w).2.symm

end JainFirst.NativeInterface.V2
