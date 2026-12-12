module

public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Canonical
public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Passage

/-!
# Local convergence for an ordered compact pair of comparisons

All the inputs, including the boundary labels and the full endpoint
paths, enter the statement before any subsequence is taken.
-/

@[expose] public noncomputable section

open Bundle Filter Function TopologicalSpace Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactHomotopyEquationPassage

open JainFirst.Analysis JainFirst.Floer
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuation
  ContinuationHomotopySmallEnergy CompactHomotopySmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 240000

open Floer.V4 StripCompactness NativeInterface.V2

local notation "R2" => ℝ × ℝ
local notation "S" => 𝓘(ℝ, R2)
local notation "Λ" => HilbertParameters

variable {E : Type} [Fintype E]
local notation "M" => (Dart E → UnitSphere)
local notation "I" => sphereProductModel (Dart E)
local notation "form" => (sphereProductForm (Dart E))

variable {A B : StripData (sphereProductForm (Dart E))}
variable (Qf : CompactContinuationFamily (E := E) A B)
  (Qr : CompactContinuationFamily (E := E) B A) (bf br c : Λ)

/-- For each actual coefficient limit, use a single subsequence and a
single finite set for all orders of differentiation. -/
def AllPassages (L U : Set M) (d : ℝ) : Prop :=
  ∀ (T : ℕ → ℝ), (∀ n, 0 ≤ T n) →
    ∀ {x y : ℕ → C(ChordInterval,M)}
      (u : ∀ n, ContinuationStrip (selectedCompactRelativeData Qf Qr bf br (T n) c)
        (fun _ ↦ L) (fun _ ↦ U) (x n) (y n)) (s : ℕ → ℝ) {D' : ContinuationData form}
      {K : ℝ}, Canonical Qf Qr bf br c T s D' → (∀ n, (u n).energy ≤ K) →
        NativeLimit u s D' d K

variable (low high : BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  [low.model.Boundaryless] [high.model.Boundaryless]

theorem of_small_energy
    (hl : low.Valid (sphereProductForm_isSymplectic (Dart E)).isNondegenerate)
    (hu : high.Valid (sphereProductForm_isSymplectic (Dart E)).isNondegenerate)
    {d C : ℝ} (hd : 0 < d) (hC : 0 ≤ C)
    (hEstimate : AllNecks Qf Qr bf br c low.support high.support d C) :
    AllPassages Qf Qr bf br c low.support high.support (d/2) := by
  let _ : IsManifold low.model ∞ low.carrier := hl.1
  let _ : IsManifold high.model ∞ high.carrier := hu.1
  intro T hT x y u s D' K hc hK
  obtain ⟨σ,hσ,hlim⟩ := canonical_reading Qf Qr bf br c hT hc
  obtain ⟨τ,Z,v,hτ,hZ,hv,hjets,hEq,h₀,h₁⟩ := native_passage
    (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
    hl.2.1 hu.2.1 hl.2.2.isClosed hu.2.2.isClosed
    (sphereProductInclusion_isometry (Dart E)) (sphereProductInclusion_isImmersion (Dart E))
    (D := fun n ↦ selectedCompactRelativeData Qf Qr bf br (T (σ n)) c)
    (x := x ∘ σ) (y := y ∘ σ) (fun n ↦ u (σ n)) (s ∘ σ) hlim hd hC (fun n ↦ hK (σ n))
    (fun n {z r} hz hr hr4 hm ↦
      hEstimate (T (σ n)) (hT (σ n)) z r hr hr4 (u (σ n)) hz hm)
  exact ⟨σ ∘ τ,Z,v,hσ.comp hτ,hZ,hv,hjets,hEq,h₀,h₁⟩

end JainFirst.Unconditional.CompactHomotopyEquationPassage
