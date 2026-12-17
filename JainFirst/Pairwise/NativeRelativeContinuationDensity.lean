module

public import JainFirst.Pairwise.NativeRelativeContinuationPerturbation
import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Topology.VectorBundle.Hom
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all JainFirst.Pairwise.HamiltonianImageContinuationVariation

/-!
# Original permitted directions for the actual homotopy structure

The original Hilbert family supplies scalar Hamiltonians.  Its density theorem
is expressed using its own complex structure.  The actual relative homotopy
can have a different compatible structure, so its native residual directions
are transported by the explicit fibre equivalence J_actual composed with the
inverse of J_original.  This changes only the test frame in the density proof.

At every positive finite neck, relative rescaling retains the whole original
Hamiltonian range.  The resulting density and frame bounds therefore concern
the actual datum, without selecting another family or changing either face.
No free-region visit or regular-parameter selection is asserted here.
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold Set TauCeti TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuation

open JainFirst.Analysis JainFirst.Floer
  JainFirst.Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "R2" => ℝ × ℝ
local notation "Λ" => HilbertParameters
local notation "ρ" => Complex.equivRealProdCLM

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- The actual target structure is a fibre equivalence, with inverse minus
itself. This uses its original square identity, not a chosen trivialization. -/
def structureEquiv (D : ContinuationData form) (z : R2) (x : M) :
    TangentSpace I x ≃L[ℝ] TangentSpace I x :=
  ContinuousLinearEquiv.equivOfInverse
    (D.complexStructure.tangentEndomorphism (z, x))
    (-D.complexStructure.tangentEndomorphism (z, x))
    (by
      intro v
      change -(D.complexStructure.tangentEndomorphism (z, x)
        (D.complexStructure.tangentEndomorphism (z, x) v)) = v
      rw [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply, neg_neg])
    (by
      intro v
      change D.complexStructure.tangentEndomorphism (z, x)
        (-D.complexStructure.tangentEndomorphism (z, x) v) = v
      rw [map_neg, ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply,
        neg_neg])

@[simp] theorem structureEquiv_apply (D : ContinuationData form) (z : R2)
    (x : M) (v : TangentSpace I x) :
    structureEquiv D z x v = D.complexStructure.tangentEndomorphism (z, x) v := rfl

@[simp] theorem structureEquiv_symm_apply (D : ContinuationData form) (z : R2)
    (x : M) (v : TangentSpace I x) :
    (structureEquiv D z x).symm v =
      -D.complexStructure.tangentEndomorphism (z, x) v := rfl

/-- The literal change from the original residual direction to the actual
one, in the same tangent fibre of the same physical map. -/
def directionTransfer (D₀ D : ContinuationData form)
    (u : C(ChordInterval × ChordInterval, M)) (z : ℂ) :
    TangentSpace I (stripMap u (ρ z)) ≃L[ℝ] TangentSpace I (stripMap u (ρ z)) :=
  (structureEquiv D₀ (ρ z) (stripMap u (ρ z))).symm.trans
    (structureEquiv D (ρ z) (stripMap u (ρ z)))

theorem directionTransfer_apply (D₀ D : ContinuationData form)
    (u : C(ChordInterval × ChordInterval, M)) (z : ℂ)
    (v : TangentSpace I (stripMap u (ρ z))) :
    directionTransfer D₀ D u z v =
      D.complexStructure.tangentEndomorphism (ρ z, stripMap u (ρ z))
        (-D₀.complexStructure.tangentEndomorphism (ρ z, stripMap u (ρ z)) v) := rfl

theorem directionTransfer_direction (D₀ D : ContinuationData form)
    (u : C(ChordInterval × ChordInterval, M))
    (K : ContinuationHamiltonian I M) (z : ℂ) :
    directionTransfer D₀ D u z (continuationHamiltonianDirection D₀ u K (ρ z)) =
      continuationHamiltonianDirection D u K (ρ z) := by
  rw [directionTransfer_apply]
  unfold continuationHamiltonianDirection
  rw [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply, neg_neg]

/-- Pull the supplied actual frame back through the exact structure change. -/
def transferFrame {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D₀ D : ContinuationData form) (u : C(ChordInterval × ChordInterval, M))
    (frame : ∀ z : ℂ, TangentSpace I (stripMap u (ρ z)) ≃L[ℝ] V) (z : ℂ) :
    TangentSpace I (stripMap u (ρ z)) ≃L[ℝ] V :=
  (directionTransfer D₀ D u z).trans (frame z)

theorem transferFrame_direction {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D₀ D : ContinuationData form) (u : C(ChordInterval × ChordInterval, M))
    (frame : ∀ z : ℂ, TangentSpace I (stripMap u (ρ z)) ≃L[ℝ] V)
    (K : ContinuationHamiltonian I M) (z : ℂ) :
    transferFrame D₀ D u frame z (continuationHamiltonianDirection D₀ u K (ρ z)) =
      frame z (continuationHamiltonianDirection D u K (ρ z)) := by
  change frame z (directionTransfer D₀ D u z
    (continuationHamiltonianDirection D₀ u K (ρ z))) = _
  rw [directionTransfer_direction]

/-- The changed frame satisfies exactly the original continuity premise. -/
theorem transferFrame_continuousOn
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (D₀ D : ContinuationData form) {Ω : Opens ℂ}
    (u : C(ChordInterval × ChordInterval, M))
    (frame : ∀ z : ℂ, TangentSpace I (stripMap u (ρ z)) ≃L[ℝ] V)
    (hframe : ∀ v : (z : ℂ) → TangentSpace I (stripMap u (ρ z)),
      ContinuousOn (fun z ↦ (⟨stripMap u (ρ z), v z⟩ : TangentBundle I M)) Ω →
      ContinuousOn (fun z ↦ frame z (v z)) Ω)
    (v : (z : ℂ) → TangentSpace I (stripMap u (ρ z)))
    (hv : ContinuousOn (fun z ↦ (⟨stripMap u (ρ z), v z⟩ : TangentBundle I M)) Ω) :
    ContinuousOn (fun z ↦ transferFrame D₀ D u frame z (v z)) Ω := by
  have hu : Continuous (stripMap u) :=
    u.continuous.comp ((continuous_stripParameter.comp continuous_fst).prodMk
      ((continuous_projIcc (a := 0) (b := 1) (h := zero_le_one)).comp continuous_snd))
  have hInv := (-D₀.complexStructure).contMDiff_tangentEndomorphism.continuous.comp
    ((ρ).continuous.prodMk (hu.comp (ρ).continuous))
  have hD := D.complexStructure.contMDiff_tangentEndomorphism.continuous.comp
    ((ρ).continuous.prodMk (hu.comp (ρ).continuous))
  change ContinuousOn (fun z ↦ frame z
    (D.complexStructure.tangentEndomorphism (ρ z, stripMap u (ρ z))
      (-D₀.complexStructure.tangentEndomorphism (ρ z, stripMap u (ρ z)) (v z)))) Ω
  exact hframe _ (hD.continuousOn.clm_bundle_apply
    (hInv.continuousOn.clm_bundle_apply hv))

variable {D₀ : ContinuationData form} {P_minus P_plus : StripData form}
  {O_target K_target : Set M}
  (Q : AdmissibleContinuationFamily D₀ P_minus P_plus O_target K_target)

/-- The SAME scalar directions are dense for any actual continuation
structure. The continuous test frame is changed, not the family or datum. -/
theorem dense_directions_at_data (D : ContinuationData form)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Opens ℂ} (hΩ : closure sourceCore ⊆ (Ω : Set ℂ))
    {W_u : Set ℂ} (hW : IsOpen W_u) (hWcore : W_u ⊆ sourceCore)
    (u : C(ChordInterval × ChordInterval, M))
    (hU : ∀ z ∈ W_u, stripMap u (ρ z) ∈ O_target)
    (frame : ∀ z : ℂ, TangentSpace I (stripMap u (ρ z)) ≃L[ℝ] V)
    (hframe : ∀ v : (z : ℂ) → TangentSpace I (stripMap u (ρ z)),
      ContinuousOn (fun z ↦ (⟨stripMap u (ρ z), v z⟩ : TangentBundle I M)) Ω →
      ContinuousOn (fun z ↦ frame z (v z)) Ω)
    (K : ContinuationHamiltonian I M)
    (hK : HasCompactSupport (K : R2 × M → ℝ))
    (hKW : tsupport (K : R2 × M → ℝ) ⊆ (ρ '' W_u) ×ˢ univ) :
    ∃ b : ℕ → Λ, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ z ∈ (Ω : Set ℂ),
      ‖frame z (continuationHamiltonianDirection D u (Q.perturbation (b n)) (ρ z)) -
        frame z (continuationHamiltonianDirection D u K (ρ z))‖ < ε := by
  obtain ⟨b, hb⟩ := Q.dense_directions hΩ hW hWcore u hU
    (transferFrame D₀ D u frame)
    (transferFrame_continuousOn D₀ D u frame hframe) K hK hKW
  refine ⟨b, fun ε hε ↦ ?_⟩
  filter_upwards [hb ε hε] with n hn
  intro z hz
  simpa only [transferFrame_direction] using hn z hz

/-- The original linear frame estimate transfers to the actual structure,
including exact vanishing outside the original source support. -/
theorem frame_direction_bound_at_data (D : ContinuationData form)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Opens ℂ} (hΩ : closure sourceCore ⊆ (Ω : Set ℂ))
    (u : C(ChordInterval × ChordInterval, M))
    (frame : ∀ z : ℂ, TangentSpace I (stripMap u (ρ z)) ≃L[ℝ] V)
    (hframe : ∀ v : (z : ℂ) → TangentSpace I (stripMap u (ρ z)),
      ContinuousOn (fun z ↦ (⟨stripMap u (ρ z), v z⟩ : TangentBundle I M)) Ω →
      ContinuousOn (fun z ↦ frame z (v z)) Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Λ) (z : ℂ),
      (z ∉ closure sourceCore → continuationHamiltonianDirection D u
        (Q.perturbation b) (ρ z) = 0) ∧
      (z ∈ Ω → ‖frame z (continuationHamiltonianDirection D u
        (Q.perturbation b) (ρ z))‖ ≤ C * ‖b‖) := by
  obtain ⟨C, hC, hb⟩ := Q.frame_direction_bound hΩ u
    (transferFrame D₀ D u frame) (transferFrame_continuousOn D₀ D u frame hframe)
  refine ⟨C, hC, fun b z ↦ ⟨?_, ?_⟩⟩
  · intro hz
    rw [← directionTransfer_direction D₀ D u (Q.perturbation b) z,
      (hb b z).1 hz, map_zero]
  · intro hz
    simpa only [transferFrame_direction] using (hb b z).2 hz

/-- Positive finite necks retain density in the ACTUAL residual, after both
the structure transfer and the original relative parameter rescaling. -/
theorem relativePerturbation_dense_directions (D : ContinuationData form)
    {T : ℝ} (hT : 0 < T)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Opens ℂ} (hΩ : closure sourceCore ⊆ (Ω : Set ℂ))
    {W_u : Set ℂ} (hW : IsOpen W_u) (hWcore : W_u ⊆ sourceCore)
    (u : C(ChordInterval × ChordInterval, M))
    (hU : ∀ z ∈ W_u, stripMap u (ρ z) ∈ O_target)
    (frame : ∀ z : ℂ, TangentSpace I (stripMap u (ρ z)) ≃L[ℝ] V)
    (hframe : ∀ v : (z : ℂ) → TangentSpace I (stripMap u (ρ z)),
      ContinuousOn (fun z ↦ (⟨stripMap u (ρ z), v z⟩ : TangentBundle I M)) Ω →
      ContinuousOn (fun z ↦ frame z (v z)) Ω)
    (K : ContinuationHamiltonian I M)
    (hK : HasCompactSupport (K : R2 × M → ℝ))
    (hKW : tsupport (K : R2 × M → ℝ) ⊆ (ρ '' W_u) ×ˢ univ) :
    ∃ c : ℕ → Λ, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ z ∈ (Ω : Set ℂ),
      ‖frame z (continuationHamiltonianDirection D u
          (relativePerturbation Q T (c n)) (ρ z)) -
        frame z (continuationHamiltonianDirection D u K (ρ z))‖ < ε := by
  obtain ⟨b, hb⟩ := dense_directions_at_data Q D hΩ hW hWcore u hU frame hframe K hK hKW
  choose c hc using fun n ↦ relativePerturbation_range Q T hT (b n)
  refine ⟨c, fun ε hε ↦ ?_⟩
  filter_upwards [hb ε hε] with n hn
  intro z hz
  rw [hc n]
  exact hn z hz

/-- At each fixed neck the actual relative directions have a linear
frame bound. This asserts no uniform bound over all neck-dependent frames. -/
theorem relativePerturbation_frame_direction_bound (D : ContinuationData form) (T : ℝ)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : Opens ℂ} (hΩ : closure sourceCore ⊆ (Ω : Set ℂ))
    (u : C(ChordInterval × ChordInterval, M))
    (frame : ∀ z : ℂ, TangentSpace I (stripMap u (ρ z)) ≃L[ℝ] V)
    (hframe : ∀ v : (z : ℂ) → TangentSpace I (stripMap u (ρ z)),
      ContinuousOn (fun z ↦ (⟨stripMap u (ρ z), v z⟩ : TangentBundle I M)) Ω →
      ContinuousOn (fun z ↦ frame z (v z)) Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Λ) (z : ℂ),
      (z ∉ closure sourceCore → continuationHamiltonianDirection D u
        (relativePerturbation Q T c) (ρ z) = 0) ∧
      (z ∈ Ω → ‖frame z (continuationHamiltonianDirection D u
        (relativePerturbation Q T c) (ρ z))‖ ≤ C * ‖c‖) := by
  obtain ⟨C, hC, hb⟩ := frame_direction_bound_at_data Q D hΩ u frame hframe
  refine ⟨C * |relativeScale T|, mul_nonneg hC (abs_nonneg _), fun c z ↦ ⟨?_, ?_⟩⟩
  · exact (hb (relativeScale T • c) z).1
  · intro hz
    calc
      ‖frame z (continuationHamiltonianDirection D u
          (relativePerturbation Q T c) (ρ z))‖ ≤ C * ‖relativeScale T • c‖ :=
        (hb (relativeScale T • c) z).2 hz
      _ = (C * |relativeScale T|) * ‖c‖ := by
        rw [norm_smul, Real.norm_eq_abs, mul_assoc]

end JainFirst.Pairwise.NativeRelativeContinuation
