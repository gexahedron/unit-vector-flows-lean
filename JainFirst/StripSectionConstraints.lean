module

public import JainFirst.StripSectionCayley
public import JainFirst.StripCompatibleCharts
import all TauCeti.Geometry.Symplectic.Cayley.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Closed boundary constraints and open compatible section coordinates

The compatible Cayley linear equations and arbitrary prescribed boundary values
define a closed Banach subspace of supported `Cᵏ` fields. The strict positivity
condition is open in its actual norm. Compactness is used only for the support and
the unit sphere, so this does not replace a boundary condition by collar support.
-/

public noncomputable section

open Function Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions Topology

namespace JainFirst.UREG

set_option backward.isDefEq.respectTransparency false

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {K : Compacts X}

/-- The supported `Cᵏ` fields vanishing on exactly the prescribed set. -/
def boundarySectionDirections (S : Set X) :
    Submodule ℝ (NormedContDiffMapSupportedIn X F k K) :=
  ⨅ x ∈ S, (supportedEval x).ker

/-- Boundary-subspace membership is the ordinary pointwise boundary condition. -/
@[simp]
theorem mem_boundarySectionDirections (S : Set X)
    (f : NormedContDiffMapSupportedIn X F k K) :
    f ∈ boundarySectionDirections S ↔ EqOn (f : X → F) 0 S := by
  simp [boundarySectionDirections, EqOn]

/-- The boundary-value subspace is closed, for any prescribed set. -/
theorem isClosed_boundarySectionDirections (S : Set X) :
    IsClosed (boundarySectionDirections (F := F) (k := k) (K := K) S :
      Set (NormedContDiffMapSupportedIn X F k K)) := by
  simp only [boundarySectionDirections, Submodule.coe_iInf]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ (supportedEval x).isClosed_ker

/-- The actual boundary-value subspace is complete. -/
instance instCompleteSpaceBoundarySectionDirections [CompleteSpace F] (S : Set X) :
    CompleteSpace (boundarySectionDirections (F := F) (k := k) (K := K) S) :=
  (isClosed_boundarySectionDirections S).completeSpace_coe

section Compatible

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (σ : X → SymplecticForm V) (J : X → AlmostComplexStructure V)

private def forgetEnd : (V →L[ℝ] V) →ₗ[ℝ] Module.End ℝ V where
  toFun C := C.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def cayleyLinearFiber (x : X) : Submodule ℝ (V →L[ℝ] V) :=
  ((J x).tangentSpace ⊓ ((σ x).associatedBilinForm (J x)).selfAdjointSubmodule).comap forgetEnd

/-- Compatible Cayley linear equations, with prescribed boundary vanishing. Both the
symplectic form and the base almost complex structure may vary with the base point. -/
def cayleySectionDirections (S : Set X) :
    Submodule ℝ (NormedContDiffMapSupportedIn X (V →L[ℝ] V) k K) :=
  (⨅ x, (cayleyLinearFiber σ J x).comap (supportedEval x).toLinearMap) ⊓
    boundarySectionDirections S

omit [FiniteDimensional ℝ V] in
/-- The defining equations of the compatible section coordinate space. -/
@[simp]
theorem mem_cayleySectionDirections (S : Set X)
    (C : NormedContDiffMapSupportedIn X (V →L[ℝ] V) k K) :
    C ∈ cayleySectionDirections σ J S ↔
      (∀ x, (C x).toLinearMap ∈ (J x).tangentSpace ∧
        (C x).toLinearMap ∈ ((σ x).associatedBilinForm (J x)).selfAdjointSubmodule) ∧
      EqOn (C : X → V →L[ℝ] V) 0 S := by
  simp only [cayleySectionDirections, Submodule.mem_inf, Submodule.mem_iInf,
    Submodule.mem_comap, mem_boundarySectionDirections, cayleyLinearFiber]
  rfl

/-- The compatible boundary-value Cayley equations cut out a closed subspace. -/
theorem isClosed_cayleySectionDirections (S : Set X) :
    IsClosed (cayleySectionDirections (k := k) (K := K) σ J S :
      Set (NormedContDiffMapSupportedIn X (V →L[ℝ] V) k K)) := by
  have heq : (cayleySectionDirections (k := k) (K := K) σ J S :
      Set (NormedContDiffMapSupportedIn X (V →L[ℝ] V) k K)) =
      (⋂ x, (supportedEval x) ⁻¹' (cayleyLinearFiber σ J x : Set (V →L[ℝ] V))) ∩
        (↑(boundarySectionDirections (F := V →L[ℝ] V) (k := k) (K := K) S) :
          Set (NormedContDiffMapSupportedIn X (V →L[ℝ] V) k K)) := by
    simp only [cayleySectionDirections, Submodule.coe_inf, Submodule.coe_iInf]
    rfl
  rw [heq]
  exact (isClosed_iInter fun x ↦
    (cayleyLinearFiber σ J x).isClosed_of_finiteDimensional.preimage
      (supportedEval x).continuous).inter (isClosed_boundarySectionDirections S)

/-- The compatible Cayley coordinate space with the actual boundary constraint is Banach. -/
instance instCompleteSpaceCayleySectionDirections (S : Set X) :
    CompleteSpace (cayleySectionDirections (k := k) (K := K) σ J S) :=
  (isClosed_cayleySectionDirections σ J S).completeSpace_coe

/-- The compatible boundary-value section coordinates are second countable. -/
theorem secondCountable_cayleySectionDirections (S : Set X) :
    SecondCountableTopology (cayleySectionDirections (k := k) (K := K) σ J S) :=
  inferInstance

private theorem isOpen_forall_compact {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [CompactSpace B] {O : Set (A × B)} (hO : IsOpen O) :
    IsOpen {a | ∀ b, (a, b) ∈ O} := by
  have h := (isClosedMap_fst_of_compactSpace Oᶜ hO.isClosed_compl).isOpen_compl
  convert h using 1
  ext a
  simp

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ V] in
private theorem quadratic_smul (x : X) (r : ℝ) (v : V) :
    σ x (r • v) (J x (r • v)) = r ^ 2 * σ x v (J x v) := by
  change (σ x).toBilinForm (r • v) (J x (r • v)) =
    r ^ 2 * (σ x).toBilinForm v (J x v)
  simp [map_smul, LinearMap.smul_apply, sq, mul_assoc]

/-- Strict contraction for the compatible quadratic form is open in the full
supported `Cᵏ` norm. Joint continuity of the actual base quadratic form is sufficient. -/
theorem isOpen_sectionCayleyPositivity
    (hJ : ∀ x, (σ x).Compatible (J x))
    (hq : Continuous (fun p : X × V ↦ σ p.1 p.2 (J p.1 p.2))) :
    IsOpen {C : NormedContDiffMapSupportedIn X (V →L[ℝ] V) k K |
      ∀ x v, v ≠ 0 → σ x (C x v) (J x (C x v)) < σ x v (J x v)} := by
  let U := {v : V | v ∈ sphere 0 1}
  let T := K × U
  let Q := NormedContDiffMapSupportedIn X (V →L[ℝ] V) k K
  have hU : IsCompact U := isCompact_sphere 0 1
  let : CompactSpace U := isCompact_iff_compactSpace.1 hU
  have heval : Continuous (fun p : Q × T ↦ p.1 p.2.1.val p.2.2.val) :=
    ((contDiff_supportedEval (X := X) (F := V →L[ℝ] V) (k := k) (K := K)).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp
        (continuous_fst.comp continuous_snd)))).clm_apply
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  have hO : IsOpen {p : Q × T |
      σ p.2.1.val (p.1 p.2.1.val p.2.2.val) (J p.2.1.val (p.1 p.2.1.val p.2.2.val)) <
        σ p.2.1.val p.2.2.val (J p.2.1.val p.2.2.val)} :=
    isOpen_lt (hq.comp ((continuous_subtype_val.comp
      (continuous_fst.comp continuous_snd)).prodMk heval))
      (hq.comp ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))
  have hopen := isOpen_forall_compact hO
  convert hopen using 1
  ext C
  constructor
  · intro h ⟨x, v⟩
    have hv : v.val ≠ 0 := by
      intro hz
      have hv := v.property
      simp [U, hz] at hv
    exact h x.val v.val hv
  · intro h x v hv
    by_cases hx : x ∈ K
    · have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
      have hnorm : ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := by
        simp [norm_smul, hvn]
      have hs := h (⟨x, hx⟩, ⟨‖v‖⁻¹ • v, by
        simpa only [U, mem_ofPred_eq, mem_sphere_zero_iff_norm] using hnorm⟩)
      change σ x (C x (‖v‖⁻¹ • v)) (J x (C x (‖v‖⁻¹ • v))) <
        σ x (‖v‖⁻¹ • v) (J x (‖v‖⁻¹ • v)) at hs
      rw [map_smul, quadratic_smul, quadratic_smul] at hs
      exact (mul_lt_mul_iff_right₀ (sq_pos_of_ne_zero (inv_ne_zero hvn))).1 hs
    · have hzero := C.zero_on_compl hx
      have hqzero : σ x (C x v) (J x (C x v)) = 0 := by
        rw [hzero]
        exact LinearMap.map_zero₂ (σ x).toBilinForm _
      simpa only [hqzero] using (hJ x).tames v hv

/-- The actual pointwise compatible Cayley ball is an open subset of the closed
boundary-value coordinate space. -/
theorem isOpen_compatibleSectionCoordinates (S : Set X)
    (hJ : ∀ x, (σ x).Compatible (J x))
    (hq : Continuous (fun p : X × V ↦ σ p.1 p.2 (J p.1 p.2))) :
    IsOpen {C : cayleySectionDirections (k := k) (K := K) σ J S |
      ∀ x, (C.val x).toLinearMap ∈ (σ x).compatibleCayleyBall (J x)} := by
  have heq : {C : cayleySectionDirections (k := k) (K := K) σ J S |
      ∀ x, (C.val x).toLinearMap ∈ (σ x).compatibleCayleyBall (J x)} =
      Subtype.val ⁻¹' {C : NormedContDiffMapSupportedIn X (V →L[ℝ] V) k K |
        ∀ x v, v ≠ 0 → σ x (C x v) (J x (C x v)) < σ x v (J x v)} := by
    ext C
    have hC := (mem_cayleySectionDirections σ J S C.val).1 C.property
    simp only [mem_ofPred_eq, mem_preimage, SymplecticForm.compatibleCayleyBall,
      mem_inter_iff, SymplecticForm.mem_cayleyBall]
    exact ⟨fun h x ↦ (h x).1.2, fun h x ↦
      ⟨⟨eq_neg_of_add_eq_zero_left
        (AlmostComplexStructure.mem_tangentSpace.1 (hC.1 x).1), h x⟩, (hC.1 x).2⟩⟩
  rw [heq]
  exact (isOpen_sectionCayleyPositivity σ J hJ hq).preimage continuous_subtype_val

end Compatible

end JainFirst.UREG
