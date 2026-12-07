module

public import JainFirst.Pairwise.NativeSelectedContinuationUniversal
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonInterfaces
public import JainFirst.Pairwise.CobordismFixedBoundaryActualChart

/-!
# Universal surjectivity on the actual continuation targets

These are consumers of the literal physical readouts exported by the native
section constructors.  The compact case uses the genuine finite product of
round spheres.  The moving case uses the entire planar-and-round ambient,
the supplied selected datum, and the same comparison family in either
direction.  Its free perturbation region is supplied by that family's own
geometric theorem.  No replacement tube, operator, parameter family or
target-surjectivity assumption is introduced.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationUniversal

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

section Compact

variable {D : Type} [Fintype D]

variable {D₀ : ContinuationData (sphereProductForm D)}
  {Pminus Pplus : StripData (sphereProductForm D)} {Ktarget : Set (D → UnitSphere)}
  (F : AdmissibleContinuationFamily D₀ Pminus Pplus univ Ktarget) (a₀ : Λ)
  {lower upper : ChordInterval → Set (D → UnitSphere)}
  {input output : C(ChordInterval, D → UnitSphere)}
  (u : ContinuationStrip (F.data a₀) lower upper input output)
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ (D → EuclideanSpace ℝ (Fin 2))}
  (S : SpatialStripTube (sphereProductModel D) (M := D → UnitSphere) δ planes)
  (hMap : S.map 0 = u.map)
  (L : StripW1p δ planes 4 →L[ℝ] StripLp (E := D → EuclideanSpace ℝ (Fin 2)) 4)
  (B : Λ →L[ℝ] StripLp (E := D → EuclideanSpace ℝ (Fin 2)) 4)
  (hState : ∀ b : StripW1p δ planes 4, L b =ᵐ[μ] fun z ↦
    (b.val z).2.1 + S.continuationPrincipalInFrame (F.data a₀) z 0 (b.val z).2.2 +
      fderiv ℝ (S.continuationZerothResidualInFrame (F.data a₀) z) 0 (b.val z).1)
  (hParam : ∀ a : Λ, B a =ᵐ[μ] fun z ↦ Real.exp (δ * |z.1|) •
    fderiv ℝ (fun a' ↦ S.frame 0 z
      (continuationNativeResidual (F.data a') (S.map 0) z)) a₀ a)
  (hFred : L.IsFredholm)

include F a₀ u S hMap hState hParam hFred in
/-- Every retained native derivative on the actual compact sphere product
is onto once its own state block is Fredholm.  Interior Hamiltonian
directions are already admissible everywhere in this compact target. -/
theorem surjective_fixedSphereProduct_nativeContinuation_derivative :
    Surjective (L.coprod B) := by
  exact surjective_nativeContinuation_derivative
    (cobordismFixedBoundary_sphereProductInclusion D)
    (sphereProductForm_isSymplectic D).isNondegenerate F a₀ u S hMap L B hState hParam hFred
    isOpen_sourceCore sourceCore_nonempty subset_rfl (fun _ _ ↦ mem_univ _)

include F a₀ u S hMap hState hParam hFred in
/-- Surjectivity of the literal derivative of the same compact native
section, at its original parameter and weight. -/
theorem surjective_fixedSphereProduct_nativeContinuation_fderiv
    (Ψ : StripW1p δ planes 4 × Λ → StripLp (E := D → EuclideanSpace ℝ (Fin 2)) 4)
    (hDeriv : HasFDerivAt Ψ (L.coprod B) (0, a₀)) :
    Surjective (fderiv ℝ Ψ (0, a₀)) := by
  rw [hDeriv.fderiv]
  exact surjective_fixedSphereProduct_nativeContinuation_derivative
    F a₀ u S hMap L B hState hParam hFred

end Compact

end JainFirst.Pairwise.NativeSelectedContinuationUniversal

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  GraphTrace CylindricalGraphBraneAttachment NativeCylindricalOriginalEnds
  NativeCylindricalReindex NativeCylindricalGraph NativeSelectedContinuationUniversal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 160000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}

variable {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)] {W : NativeCylindricalTestWindow hR}
  {s : Finset E} {axes : Dart E → Vec3}
  {A : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))} {forward : Bool}
  (K : Family G φ edge hRef upper hUpper hR W s axes A forward) (a₀ : Λ)

variable {input : HamiltonianChord A
    (movingLowerTrack G edge hRef upper hUpper W axes forward chordFinish)
    (upperBrane edge hR s).support}
  {output : HamiltonianChord A
    (movingLowerTrack G edge hRef upper hUpper W axes forward chordStart)
    (upperBrane edge hR s).support}
  (u : ContinuationStrip (K.family.data a₀)
    (movingLowerTrack G edge hRef upper hUpper W axes forward)
    (fun _ ↦ (upperBrane edge hR s).support) input.val output.val)
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ ((ℂ × (R² × R²)) × (RemainingDart edge → R²))}
  (S : SpatialStripTube
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel (RemainingDart edge)))
    (M := CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)) δ planes)
  (hMap : S.map 0 = u.map)
  (L : StripW1p δ planes 4 →L[ℝ] StripLp (E := (ℂ × (R² × R²)) × (RemainingDart edge → R²)) 4)
  (B : Λ →L[ℝ] StripLp (E := (ℂ × (R² × R²)) × (RemainingDart edge → R²)) 4)
  (hState : ∀ b : StripW1p δ planes 4, L b =ᵐ[μ] fun z ↦
    (b.val z).2.1 + S.continuationPrincipalInFrame (K.family.data a₀) z 0 (b.val z).2.2 +
      fderiv ℝ (S.continuationZerothResidualInFrame (K.family.data a₀) z) 0 (b.val z).1)
  (hParam : ∀ a : Λ, B a =ᵐ[μ] fun z ↦ Real.exp (δ * |z.1|) •
    fderiv ℝ (fun a' ↦ S.frame 0 z
      (continuationNativeResidual (K.family.data a') (S.map 0) z)) a₀ a)
  (hFred : L.IsFredholm)

include K a₀ u S hMap hState hParam hFred in
/-- Universal surjectivity for the original selected moving-boundary
comparison, including its whole planar and round target and full end
paths.  The required free region is the one proved by this same family. -/
theorem surjective_selected_nativeContinuation_derivative :
    Surjective (L.coprod B) := by
  obtain ⟨W_u, hW, hWne, hWcore, hVisit⟩ := K.free_region_visit a₀ u
  have hω : (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)).IsNondegenerate :=
    (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic (RemainingDart edge))).isNondegenerate
  exact surjective_nativeContinuation_derivative
    (cobordismFixedBoundary_fullAmbientInclusion (RemainingDart edge)) hω K.family a₀ u S hMap L B
    hState hParam hFred hW hWne hWcore hVisit

include K a₀ u S hMap hState hParam hFred in
/-- The literal full derivative of the unchanged selected native section
is onto, in either comparison direction, conditional only on the same
state block's separate Fredholm predecessor and its exported readouts. -/
theorem surjective_selected_nativeContinuation_fderiv
    (Ψ : StripW1p δ planes 4 × Λ →
      StripLp (E := (ℂ × (R² × R²)) × (RemainingDart edge → R²)) 4)
    (hDeriv : HasFDerivAt Ψ (L.coprod B) (0, a₀)) :
    Surjective (fderiv ℝ Ψ (0, a₀)) := by
  rw [hDeriv.fderiv]
  exact surjective_selected_nativeContinuation_derivative
    K a₀ u S hMap L B hState hParam hFred

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
