module

public import JainFirst.Unconditional.Polygon.Caps.SelectedCapFredholm
public import JainFirst.Unconditional.Polygon.Caps.CapOrientation
public import JainFirst.Unconditional.Polygon.Caps.Degree.Interface

/-!
# Brane-compatible cap paths and the literal caps as interface operators (node `cap-degree`)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11g, (11.39): the orientation operators are taken with
brane-compatible boundary paths. At an end of the selected centre the brane orientations are the positive orientations
of the lower brane and of the moved upper brane at the chosen chord, transported by the chart differential
(`braneLowerBasis`, `braneUpperBasis`, `Caps/CapOrientation.lean`).

* `InputBraneCompatible M i γ`: the end map of the input cap path `γ` carries the transported lower orientation to the
  transported upper orientation (vacuous for `Dart Eg` empty) — verbatim the clause of `selectedInputCap_braneOrientation`;
* `OutputBraneCompatible M γ`: the end map of the output cap path carries the upper orientation to the lower one;
* `exists_inputBraneCompatible`, `exists_outputBraneCompatible`: such paths exist;
* `selectedInputCapOperator_eq_inCap`, `selectedOutputCapOperator_eq_outCap`: the literal cap operators are the interface
  operators `inCap Rh γ i L δ⋆` / `outCap Rh γ L δ⋆` (`rfl`).
-/

public noncomputable section

open Filter Function Manifold Module Set TauCeti
open scoped ContDiff ENNReal Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps
open AffineEndRadiiCaps

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "ι" => Fin (Fintype.card Dt)
local notation "J₀" => potentialProductStructure Dt
local notation "P⋆" => selectedPair G φ
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)

/-- **The brane clause of an input cap path** at end `i`: its end map carries the transported positive orientation of
the lower brane to that of the moved upper brane (vacuous when `Dart Eg` is empty). -/
def InputBraneCompatible (M : SelectedLocalModel G φ a hn X d₀ x z u) (i : Fin (n + 1))
    (γ : CapPath (selectedEndModel M i).c.form (selectedEndModel M i).c.complexStructure
      (selectedEndModel M i).c.lowerPlane (selectedEndModel M i).c.upperPlane) : Prop :=
  ∀ [Nonempty Dt], Orientation.map ι γ.endMap
      (braneLowerBasis G φ (FloerGeometry.stripDataAtEnd (Base) X i)
        (selectedStripDataAtEnd_hamiltonian X i) (selectedEndChord M i) (selectedEndChart M i)
        (selectedEndChord_spec M i).1 (selectedEndChord_spec M i).2.2.1).orientation =
    (braneUpperBasis G φ (FloerGeometry.stripDataAtEnd (Base) X i)
        (selectedStripDataAtEnd_hamiltonian X i) (selectedEndChord M i) (selectedEndChart M i)
        (selectedEndChord_spec M i).1 (selectedEndChord_spec M i).2.2.2.1).orientation

/-- **The brane clause of the output cap path**: its end map carries the transported positive orientation of the moved
upper brane to that of the lower brane at end `0`. -/
def OutputBraneCompatible (M : SelectedLocalModel G φ a hn X d₀ x z u)
    (γ : CapPath (selectedEndModel M 0).c.form (selectedEndModel M 0).c.complexStructure
      (selectedEndModel M 0).c.upperPlane (selectedEndModel M 0).c.lowerPlane) : Prop :=
  ∀ [Nonempty Dt], Orientation.map ι γ.endMap
      (braneUpperBasis G φ (FloerGeometry.stripDataAtEnd (Base) X 0)
        (selectedStripDataAtEnd_hamiltonian X 0) (selectedEndChord M 0) (selectedEndChart M 0)
        (selectedEndChord_spec M 0).1 (selectedEndChord_spec M 0).2.2.2.1).orientation =
    (braneLowerBasis G φ (FloerGeometry.stripDataAtEnd (Base) X 0)
        (selectedStripDataAtEnd_hamiltonian X 0) (selectedEndChord M 0) (selectedEndChart M 0)
        (selectedEndChord_spec M 0).1 (selectedEndChord_spec M 0).2.2.1).orientation

/-- Brane-compatible input cap paths exist at every end. -/
theorem exists_inputBraneCompatible (M : SelectedLocalModel G φ a hn X d₀ x z u) (i : Fin (n + 1)) :
    ∃ γ, InputBraneCompatible M i γ :=
  selectedInputCap_braneOrientation M i

/-- Brane-compatible output cap paths exist. -/
theorem exists_outputBraneCompatible (M : SelectedLocalModel G φ a hn X d₀ x z u) :
    ∃ γ, OutputBraneCompatible M γ :=
  selectedOutputCap_braneOrientation M

/-- **The literal input cap operator is the interface operator** `inCap Rh γ i L δ⋆`. -/
theorem selectedInputCapOperator_eq_inCap (M : SelectedLocalModel G φ a hn X d₀ x z u)
    (i : Fin (n + 1)) (L : ℝ)
    (γ : CapPath (selectedEndModel M i).c.form (selectedEndModel M i).c.complexStructure
      (selectedEndModel M i).c.lowerPlane (selectedEndModel M i).c.upperPlane) :
    selectedInputCapOperator M i L γ =
      inCap (harmonicAffineEndRadii d₀.val hn) γ i L (selectedWeight G φ) :=
  rfl

/-- **The literal output cap operator is the interface operator** `outCap Rh γ L δ⋆`. -/
theorem selectedOutputCapOperator_eq_outCap (M : SelectedLocalModel G φ a hn X d₀ x z u) (L : ℝ)
    (γ : CapPath (selectedEndModel M 0).c.form (selectedEndModel M 0).c.complexStructure
      (selectedEndModel M 0).c.upperPlane (selectedEndModel M 0).c.lowerPlane) :
    selectedOutputCapOperator M L γ =
      outCap (harmonicAffineEndRadii d₀.val hn) γ L (selectedWeight G φ) :=
  rfl

end JainFirst.Unconditional.Polygon.Caps.Degree
