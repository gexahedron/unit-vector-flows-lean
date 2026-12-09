module

public import JainFirst.Unconditional.Polygon.Caps.CapReflection
public import JainFirst.Unconditional.Polygon.Caps.SelectedCaps

/-!
# The literal cap operators of the selected centre are Fredholm (node `cap-fredholm`)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11g: the half-plane operators `D_{H,λ}`
(one strip-like end, a Lagrangian boundary path, transverse end planes) are Fredholm in the weighted
spaces of (8.15)–(8.18) when the weight lies below the spectral gap of the end. For the selected centre
`M` (radii `Rh`, weight `δ⋆`, exponent 4):

* `selectedInputCapOperator M i L γ : selectedInputCapW M i L γ →L[ℝ] selectedInputCapY M i L`, the
  constant symbol `(a, b, c) ↦ b + J_i c` (`J_i = (selectedEndModel M i).c.principal 0`, the constant
  tail symbol of the polygon end in its model frames) on the actual input cap completion, with its
  formulas `selectedInputCapOperator_ae` and `selectedInputCapOperator_weightedJet`;
* `selectedOutputCapOperator M L γ` likewise for the output cap;
* **`selectedInputCapOperator_isFredholm`** (every input end `i`, depth `L ≥ 0`, cap path `γ`) and
  **`selectedOutputCapOperator_isFredholm`** (every depth `L ≥ 0`, reversed cap path `γ`).

The end weight is the polygon's own end weight: invertibility of the constant end model at `δ⋆` is
`(selectedEndModel M i).const_invertible`; for the output cap the end is read in reflected
coordinates and the swapped model is invertible by `isInvertible_swapModel`.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.Polygon.Capping AffineEndRadiiCaps

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "J₀" => potentialProductStructure Dt
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "δ⋆" => selectedWeight G φ
local notation "P⋆" => selectedPair G φ
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt

variable {a : Λ} {m : ℕ} {hm : 2 ≤ m} {X : Fin (m + 1) → Label} {d₀ : NormalizedDomain m}
  {x : ∀ i : Fin m, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last m))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData m X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)
local notation "Rh" => harmonicAffineEndRadii d₀.val hm

/-- **The literal input cap operator** of end `i` at depth `L` with cap path `γ`. -/
@[expose] def selectedInputCapOperator (M : SelectedLocalModel G φ a hm X d₀ x z u)
    (i : Fin (m + 1)) (L : ℝ)
    (γ : CapPath (selectedEndModel M i).c.form (selectedEndModel M i).c.complexStructure
      (selectedEndModel M i).c.lowerPlane (selectedEndModel M i).c.upperPlane) :
    selectedInputCapW M i L γ →L[ℝ] selectedInputCapY M i L :=
  capOperator (inputCapSobolevData (Rh) i L (δ⋆)) (inputCapDomain d₀.val) (inputCapPlanes (Rh) γ i L)
    ((selectedEndModel M i).c.principal 0)

/-- **The literal output cap operator** at depth `L` with reversed cap path `γ`. -/
@[expose] def selectedOutputCapOperator (M : SelectedLocalModel G φ a hm X d₀ x z u) (L : ℝ)
    (γ : CapPath (selectedEndModel M 0).c.form (selectedEndModel M 0).c.complexStructure
      (selectedEndModel M 0).c.upperPlane (selectedEndModel M 0).c.lowerPlane) :
    selectedOutputCapW M L γ →L[ℝ] selectedOutputCapY M L :=
  capOperator (outputCapSobolevData (Rh) L (δ⋆)) (outputCapDomain d₀.val _) (outputCapPlanes (Rh) γ L)
    ((selectedEndModel M 0).c.principal 0)

/-- The literal input cap operator on every completed field: `(a, b, c) ↦ b + J_i c`. -/
theorem selectedInputCapOperator_ae (M : SelectedLocalModel G φ a hm X d₀ x z u)
    (i : Fin (m + 1)) (L : ℝ)
    (γ : CapPath (selectedEndModel M i).c.form (selectedEndModel M i).c.complexStructure
      (selectedEndModel M i).c.lowerPlane (selectedEndModel M i).c.upperPlane)
    (v : selectedInputCapW M i L γ) :
    (selectedInputCapOperator M i L γ v : ℂ → Fibre) =ᵐ[(inputCapSobolevData (Rh) i L (δ⋆)).measure]
      fun w ↦ (v.val w).2.1 + (selectedEndModel M i).c.principal 0 (v.val w).2.2 :=
  capOperator_ae _ v

/-- The literal input cap operator on a smooth field: `w · (∂_f ξ + J_i ∂_{if} ξ)`. -/
theorem selectedInputCapOperator_weightedJet (M : SelectedLocalModel G φ a hm X d₀ x z u)
    (i : Fin (m + 1)) (L : ℝ)
    (γ : CapPath (selectedEndModel M i).c.form (selectedEndModel M i).c.complexStructure
      (selectedEndModel M i).c.lowerPlane (selectedEndModel M i).c.upperPlane)
    {ξ : ℂ → Fibre} (v : selectedInputCapW M i L γ)
    (hv : (v.val : ℂ → Fibre × Fibre × Fibre) =ᵐ[(inputCapSobolevData (Rh) i L (δ⋆)).measure]
      weightedJet (inputCapSobolevData (Rh) i L (δ⋆)) (inputCapDomain d₀.val) ξ) :
    (selectedInputCapOperator M i L γ v : ℂ → Fibre) =ᵐ[(inputCapSobolevData (Rh) i L (δ⋆)).measure]
      fun w ↦ (inputCapSobolevData (Rh) i L (δ⋆)).weight w •
        (fderivWithin ℝ ξ (inputCapDomain d₀.val).surface w
            ((inputCapSobolevData (Rh) i L (δ⋆)).first w) +
          (selectedEndModel M i).c.principal 0 (fderivWithin ℝ ξ (inputCapDomain d₀.val).surface w
            ((inputCapSobolevData (Rh) i L (δ⋆)).second w))) :=
  capOperator_weightedJet _ v hv

/-- The literal output cap operator on every completed field: `(a, b, c) ↦ b + J_0 c`. -/
theorem selectedOutputCapOperator_ae (M : SelectedLocalModel G φ a hm X d₀ x z u) (L : ℝ)
    (γ : CapPath (selectedEndModel M 0).c.form (selectedEndModel M 0).c.complexStructure
      (selectedEndModel M 0).c.upperPlane (selectedEndModel M 0).c.lowerPlane)
    (v : selectedOutputCapW M L γ) :
    (selectedOutputCapOperator M L γ v : ℂ → Fibre) =ᵐ[(outputCapSobolevData (Rh) L (δ⋆)).measure]
      fun w ↦ (v.val w).2.1 + (selectedEndModel M 0).c.principal 0 (v.val w).2.2 :=
  capOperator_ae _ v

/-- The literal output cap operator on a smooth field: `w · (∂_f ξ + J_0 ∂_{if} ξ)`. -/
theorem selectedOutputCapOperator_weightedJet (M : SelectedLocalModel G φ a hm X d₀ x z u) (L : ℝ)
    (γ : CapPath (selectedEndModel M 0).c.form (selectedEndModel M 0).c.complexStructure
      (selectedEndModel M 0).c.upperPlane (selectedEndModel M 0).c.lowerPlane)
    {ξ : ℂ → Fibre} (v : selectedOutputCapW M L γ)
    (hv : (v.val : ℂ → Fibre × Fibre × Fibre) =ᵐ[(outputCapSobolevData (Rh) L (δ⋆)).measure]
      weightedJet (outputCapSobolevData (Rh) L (δ⋆)) (outputCapDomain d₀.val
        ((by decide : (1 : ℕ) ≤ 2).trans hm)) ξ) :
    (selectedOutputCapOperator M L γ v : ℂ → Fibre) =ᵐ[(outputCapSobolevData (Rh) L (δ⋆)).measure]
      fun w ↦ (outputCapSobolevData (Rh) L (δ⋆)).weight w •
        (fderivWithin ℝ ξ (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hm)).surface w
            ((outputCapSobolevData (Rh) L (δ⋆)).first w) +
          (selectedEndModel M 0).c.principal 0 (fderivWithin ℝ ξ
            (outputCapDomain d₀.val ((by decide : (1 : ℕ) ≤ 2).trans hm)).surface w
            ((outputCapSobolevData (Rh) L (δ⋆)).second w))) :=
  capOperator_weightedJet _ v hv

/-- **Node `cap-fredholm`, input caps**: the literal input cap operator of every end `i`, at every
depth `L ≥ 0` and for every cap path, is Fredholm. -/
theorem selectedInputCapOperator_isFredholm (M : SelectedLocalModel G φ a hm X d₀ x z u)
    (i : Fin (m + 1)) {L : ℝ} (hL : 0 ≤ L)
    (γ : CapPath (selectedEndModel M i).c.form (selectedEndModel M i).c.complexStructure
      (selectedEndModel M i).c.lowerPlane (selectedEndModel M i).c.upperPlane) :
    (selectedInputCapOperator M i L γ).IsFredholm :=
  inputCapOperator_isFredholm (Rh)
    (FloerGeometry.polygonData (Base) 0 (fun _ ↦ X 0) (inputCapDomain d₀.val))
    (selectedEndModel M i).c γ i hL (selectedWeight_pos G φ).le
    (selectedEndModel M i).const_invertible

/-- **Node `cap-fredholm`, output cap**: the literal output cap operator, at every depth `L ≥ 0`
and for every reversed cap path, is Fredholm. -/
theorem selectedOutputCapOperator_isFredholm (M : SelectedLocalModel G φ a hm X d₀ x z u)
    {L : ℝ} (hL : 0 ≤ L)
    (γ : CapPath (selectedEndModel M 0).c.form (selectedEndModel M 0).c.complexStructure
      (selectedEndModel M 0).c.upperPlane (selectedEndModel M 0).c.lowerPlane) :
    (selectedOutputCapOperator M L γ).IsFredholm :=
  outputCapOperator_isFredholm (Rh)
    (FloerGeometry.polygonData (Base) 0 (fun _ ↦ X 0) _)
    (selectedEndModel M 0).c γ hL (selectedWeight_pos G φ).le
    (isInvertible_swapModel _ (selectedEndModel M 0).const_invertible)

end JainFirst.Unconditional.Polygon.Caps
