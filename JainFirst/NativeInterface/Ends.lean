module

public import JainFirst.NativeInterface.Data
public import JainFirst.Floer.UnperturbedChords
import all JainFirst.Floer.Strip

/-!
# Nondegenerate pair data and exponential chord ends

The flow and the boundary tangent subspaces are explicit geometric inputs. They are not
replaced by a finiteness assumption on the chord set. In a geometric application these
subspaces must be the actual tangent spaces to the smooth Lagrangian embeddings.
Zero Hamiltonian is permitted for a transverse pair, with the identity flow.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (D : PairData (form := form)) {L₀ L₁ : Set M}

/-- The actual time-dependent Hamiltonian flow on the chord interval. -/
def HamiltonianFlow (φ : ℝ → M → M) : Prop :=
  (∀ x, φ 0 x = x) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      mfderiv 𝓘(ℝ) I (fun r ↦ φ r x) t (1 : ℝ) =
        form.hamiltonianVectorField (fun y ↦ D.hamiltonian (t, y)) (φ t x)

/-- Transversality of the transported lower tangent plane and the upper tangent plane. -/
def NondegeneratePair (T₀ T₁ : ∀ x : M, Submodule ℝ (TangentSpace I x))
    (φ : ℝ → M → M) : Prop :=
  HamiltonianFlow D φ ∧ ContMDiff I I ∞ (φ 1) ∧
    ∀ x, x ∈ L₀ → φ 1 x ∈ L₁ →
      IsCompl ((T₀ x).map (mfderiv I I (φ 1) x).toLinearMap) (T₁ (φ 1 x))

/-- Zero Hamiltonian and transverse actual tangent planes satisfy the pair condition. -/
theorem nondegeneratePair_zero
    (hD : ∀ t x, D.hamiltonian (t, x) = 0)
    (T₀ T₁ : ∀ x : M, Submodule ℝ (TangentSpace I x))
    (hT : ∀ x ∈ L₀, x ∈ L₁ → IsCompl (T₀ x) (T₁ x)) :
    NondegeneratePair D (L₀ := L₀) (L₁ := L₁) T₀ T₁ (fun _ x ↦ x) := by
  refine ⟨⟨fun _ ↦ rfl, ?_⟩, contMDiff_id, ?_⟩
  · intro t _ x
    rw [mfderiv_const]
    rw [show (fun y ↦ D.hamiltonian (t, y)) = fun _ ↦ 0 from funext (hD t),
      SmoothTwoForm.hamiltonianVectorField_const]
    rfl
  · intro x hx hy
    change IsCompl ((T₀ x).map (mfderiv I I id x).toLinearMap) (T₁ x)
    rw [mfderiv_id]
    change IsCompl ((T₀ x).map (LinearMap.id : TangentSpace I x →ₗ[ℝ] _)) (T₁ x)
    simpa only [Submodule.map_id] using hT x hx hy

/-- Uniform exponential decay of every derivative on compact chord-chart segments,
including the Lagrangian sides. The chart expression subtracts the asymptotic chord. -/
def ExponentialChordAsymptotics {input output : Chord D L₀ L₁}
    (u : Strip input output) (rate : ℝ) : Prop :=
  ∀ out : Bool, ∀ x₀ : M, ∀ K : Set ℝ, IsCompact K → K ⊆ Icc 0 1 →
    (∀ t ∈ K, (if out then output else input).val (Floer.chordParameter t) ∈
      (extChartAt I x₀).source) → ∀ k : ℕ, ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧
      ∀ s t, t ∈ K → (if out then s ≤ -R else R ≤ s) →
        Floer.stripMap u.map (s, t) ∈ (extChartAt I x₀).source ∧
        ‖iteratedFDerivWithin ℝ k
          (fun z : ℝ × ℝ ↦ extChartAt I x₀ (Floer.stripMap u.map z) -
            extChartAt I x₀ ((if out then output else input).val
              (Floer.chordParameter z.2))) Floer.closedStrip (s, t)‖ ≤
          C * Real.exp (-rate * |s|)

/-- Acceptance target for asymptotic decay of every native finite-energy chord strip. -/
def ChordDecayAcceptance (input output : Chord D L₀ L₁) : Prop :=
  ∀ u : Strip input output, ∃ rate : ℝ, 0 < rate ∧ ExponentialChordAsymptotics D u rate

end JainFirst.NativeInterface
