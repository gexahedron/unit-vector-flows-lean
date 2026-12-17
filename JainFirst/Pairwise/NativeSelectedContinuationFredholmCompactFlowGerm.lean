module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmFrozenVariational
public import JainFirst.Pairwise.HamiltonianImageContinuationAmbientCoefficients
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.Separation

/-! Produce smooth ambient trajectories through the physical end chord
by the actual retained Hamiltonian flow, with no freestanding surrogate
vector field or changed endpoints. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {E H M V A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}

local notation "Source" => 𝓘(ℝ, ℝ × V)

def compactHamiltonianChordDisplacement (P : StripData form) (i : M → A) (ψ : V → M)
    (q : ℝ × V) : A := i (chordFlow P 0 q.1 (ψ q.2))

theorem compactHamiltonianChordDisplacement_contDiffAt
    (P : StripData form) (hω : form.IsNondegenerate)
    (i : M → A) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i) (ψ : V → M)
    (t : ℝ) (x : V) (hψ : ContMDiffAt 𝓘(ℝ, V) I ∞ ψ x) :
    ContDiffAt ℝ ∞ (compactHamiltonianChordDisplacement P i ψ) (t,x) := by
  let f (z : ℝ × V) := (((0 : ℝ), z.1), ψ z.2)
  have hψ' : ContMDiffAt Source I ∞ (fun z : ℝ × V ↦ ψ z.2) (t,x) :=
    hψ.comp (t,x) contDiffAt_snd.contMDiffAt
  have hfst : ContMDiffAt Source 𝓘(ℝ) ∞ (Prod.fst : ℝ × V → ℝ) (t,x) :=
    contDiffAt_fst.contMDiffAt
  have hc : ContMDiffAt Source 𝓘(ℝ) ∞ (fun _ : ℝ × V ↦ (0 : ℝ)) (t,x) :=
    contMDiffAt_const
  have hf : ContMDiffAt Source ((𝓘(ℝ).prod 𝓘(ℝ)).prod I) ∞ f (t,x) :=
    (hc.prodMk hfst).prodMk hψ'
  exact ((hi.contMDiffAt.comp (t,x) ((chordFlow_contMDiff P hω).contMDiffAt.comp (t,x) hf))).contDiffAt

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- An entire small family of these displaced trajectories satisfies the
exact original Hamiltonian ODE in ambient coordinates, at every time. -/
theorem compactHamiltonianChordDisplacement_timeDerivative
    (P : StripData form) (hω : form.IsNondegenerate)
    (i : M → A) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i)
    (normalize : A → M) (hleft : LeftInverse normalize i)
    (ψ : V → M) (t : ℝ) (x : V) :
    let Y := compactHamiltonianChordDisplacement P i ψ
    let X (v : A) := continuationSpatialAmbientHamiltonian (form := form) i normalize
      (ContinuationData.ofStripData P).hamiltonian ((0,t), v)
    chartBaseFDeriv Y t x 1 = X (Y (t,x)) := by
  let _ : RegularSpace A := UniformSpace.to_regularSpace
  let _ : T0Space A := MetricSpace.instT0Space
  let _ : T2Space A := inferInstance
  let y := chordFlow P 0 t (ψ x)
  let F := mfderiv I 𝓘(ℝ, A) i y
  let Xp := chordVectorField P t y
  have hi' : HasMFDerivAt I 𝓘(ℝ, A) i y F :=
    (hi.mdifferentiableAt (by simp)).hasMFDerivAt
  have hD : HasFDerivAt (fun τ : ℝ ↦ i (chordFlow P 0 τ (ψ x)))
      ((F : E →L[ℝ] A).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (Xp : E))) t :=
    (hi'.comp t (chordFlow_hasMFDerivAt P hω 0 t (ψ x))).hasFDerivAt
  unfold chartBaseFDeriv
  change fderiv ℝ (fun τ : ℝ ↦ i (chordFlow P 0 τ (ψ x))) t 1 =
    continuationSpatialAmbientHamiltonian (form := form) i normalize
      (ContinuationData.ofStripData P).hamiltonian ((0,t), i y)
  rw [hD.fderiv, continuationSpatialAmbientHamiltonian_apply_inclusion _ _ _ hleft]
  change (F : E →L[ℝ] A) ((1 : ℝ) • (Xp : E)) = F Xp
  rw [one_smul]

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
