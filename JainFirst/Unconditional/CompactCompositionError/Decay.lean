module

public import JainFirst.Unconditional.CompactCompositionError.Tails
public import JainFirst.Unconditional.CompactCompositionError.Selected
public import JainFirst.Unconditional.CompactCompositionError.Direction
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.Pairwise.NativeRelativeContinuationCompactRelative

/-! The compact composition residual has two contributions. The translated ends decay at their common rate and the retained central Hamiltonian direction is multiplied by the relative scale. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactCompositionError

open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width


open JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuation
local notation "Λ" => HilbertParameters
variable {E V : Type} [Fintype E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A B : StripData (sphereProductForm (Dart E))}
  (Qf : CompactContinuationFamily (E := E) A B) (Qr : CompactContinuationFamily (E := E) B A)
  (bf br c : HilbertParameters)
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {i o : C(ChordInterval, Dart E → UnitSphere)}
  {x : HamiltonianChord B L₀ L₁}
  (C : ChordFlowCoordinates B L₀ L₁ x.val V)
  (u : ContinuationStrip (Qf.family.data bf) (fun _ ↦ L₀) (fun _ ↦ L₁) x.val o)
  (v : ContinuationStrip (Qr.family.data br) (fun _ ↦ L₀) (fun _ ↦ L₁) i x.val)
local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Xₛ" => (Dart E → EuclideanSpace ℝ (Fin 2))

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D] [FiniteDimensional ℝ V]
  (incl : SmoothEmbedding (sphereProductModel (Dart E)) 𝓘(ℝ, D) ∞ (Dart E → UnitSphere) D)

local notation "U" => splice C u.map v.map
local notation "H" => (fun T ↦ selectedCompactRelativeData Qf Qr bf br T c)
set_option synthInstance.maxHeartbeats 240000

theorem selected_ambient_decay {δ : ℝ} (hRate : EndpointRateSupplier B L₀ L₁ δ) :
    ∃ r > (0 : ℝ), δ < r ∧ ∃ M > (0 : ℝ), ∃ N > (0 : ℝ),
      ∀ᶠ T : ℝ in atTop, ∀ z ∈ openStrip, |z.1| ≤ 1 →
      ‖(show D from mfderiv Iₛ 𝓘(ℝ, D) incl (stripMap (U T) z)
        (continuationNativeResidual (H T) (U T) z))‖ ≤
          M * Real.exp (-(r * T)) + relativeScale T * N := by
  obtain ⟨r, hr, hδr, M, hM, hbody⟩ :=
    unperturbed_decay incl hRate (Qf.family.exact_positive bf)
      (Qr.family.exact_negative br) C u v
  have hω : (sphereProductForm (Dart E)).IsNondegenerate :=
    SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))
  obtain ⟨N, hN, hdir⟩ := direction_bound incl hω B (Qf.family.perturbation c)
  refine ⟨r, hr, hδr, M, hM, N, hN, ?_⟩
  filter_upwards [hbody, eventually_ge_atTop (2 : ℝ)] with T hb ht z hz hw
  let K := (selectedCompactRoundTrip Qf Qr bf br).data T
  have hmid := selected_middle Qf Qr bf br ht (z := z) hw
  have hpert := hdir z hz hw K hmid (U T)
  have heq : continuationNativeResidual (H T) (U T) z =
      continuationNativeResidual K (U T) z +
        relativeScale T • continuationHamiltonianDirection K (U T) (Qf.family.perturbation c) z :=
    relativeData_residual Qf.family (selectedCompactRoundTrip Qf Qr bf br).data T c _ z
  rw [heq, map_add, map_smul]
  refine (norm_add_le _ _).trans (add_le_add (hb z hz hw K hmid) ?_)
  rw [norm_smul,Real.norm_of_nonneg (relativeScale_nonneg T)]
  exact mul_le_mul_of_nonneg_left hpert (relativeScale_nonneg T)

theorem composition_bound_tendsto_zero {r : ℝ} (hr : 0 < r) (M N : ℝ) :
    Tendsto (fun T : ℝ ↦ M * Real.exp (-(r * T)) + relativeScale T * N)
      atTop (𝓝 0) := by
  have h : Tendsto (fun T : ℝ ↦ M * Real.exp (-(r * T))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, id_eq, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hr)).const_mul M
  simpa only [zero_mul,add_zero] using h.add (tendsto_relativeScale_zero.mul_const N)

end JainFirst.Unconditional.CompactCompositionError
