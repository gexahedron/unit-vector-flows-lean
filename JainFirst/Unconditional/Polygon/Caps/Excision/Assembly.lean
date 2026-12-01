module

public import JainFirst.Unconditional.Polygon.Caps.Excision.AssemblyOne
public import JainFirst.Unconditional.Polygon.Caps.ExcisionAlgebra

/-!
# The two excision structures of the linear gluing formula (node `linear-excision`, assembly)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, linear gluing (11.9) (printed
pp. 154–156), applied to all ends at once as in (12.3), proved by excision: the rotation
`e(x₁, x₂) = (a₁₃x₁ + a₂₃x₂, a₂₄x₂ − a₁₄x₁)` of `Caps/ExcisionAlgebra.lean` on the sources
`X₁ = M.W`, `X₂ = capSourceSpace M L γ`, `X₃ = discSourceSpace M γ c`, `X₄ = stripSourceSpace M` and on the
targets `Y₁ = PolygonLp Sₕ 4`, `Y₂ = capTargetSpace M L`, `Y₃ = discTargetSpace M`, `Y₄ = stripTargetSpace M`.

* `excisionSourceMaps M γ c : ExcisionMaps X₁ X₂ X₃ X₄`, `excisionTargetMaps M γ c : ExcisionMaps Y₁ Y₂ Y₃ Y₄`:
  every field is the already named transplant map (`rfl` lemmas `excisionSourceMaps_a₁₃`, …); the identities are
  `one₁ = excisionOne₁`, `one₂ = excisionOne₂`, `cross₁ = discCross₁ ∘ stripB₄₁_stripA₂₄⁻¹`,
  `cross₂ = discCross₂ ∘ stripB₄₂_stripA₁₄⁻¹` (both routes are the neck maps of `cap-end-identification`),
  `one₃ = discOne₃`, `one₄ = stripOne₄`, `cross₃ = mixedCross₃`, `cross₄ = mixedCross₄`, and the target versions;
* the strip commutator hypotheses of `index_add_of_excision`, stated with the structure fields:
  `excisionCommutator₁₄`, `excisionCommutator₂₄`.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512

namespace JainFirst.Unconditional.Polygon.Caps.Excision

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Chart
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Centre JainFirst.DiscSobolev

local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Sₕ" => harmonicPolygonSobolevData d₀.val hn (selectedWeight G φ)

variable (M : SelectedLocalModel G φ a hn X d₀ x z u) {L : ℝ} (γ : SelectedCapPaths M)
  (c : ExcisionCut M L)

/-! ### The two structures -/

set_option synthInstance.maxHeartbeats 400000 in
/-- **The excision maps on the sources** `X₁ = M.W`, `X₂ = capSourceSpace M L γ`, `X₃ = discSourceSpace M γ c`,
`X₄ = stripSourceSpace M` (Seidel (11.9), excision proof, all ends at once as in (12.3)). -/
@[expose] def excisionSourceMaps :
    ExcisionMaps M.W (capSourceSpace M L γ) (discSourceSpace M γ c) (stripSourceSpace M) where
  a₁₃ := discA₁₃ M γ c
  a₁₄ := stripA₁₄ M c
  a₂₃ := discA₂₃ M γ c
  a₂₄ := stripA₂₄ M γ c
  b₃₁ := discB₃₁ M γ c
  b₄₁ := stripB₄₁ M c
  b₃₂ := discB₃₂ M γ c
  b₄₂ := stripB₄₂ M γ c
  one₁ := excisionOne₁ M γ c
  one₂ := excisionOne₂ M γ c
  cross₁ := (discCross₁ M γ c).trans (stripB₄₁_stripA₂₄ M γ c).symm
  cross₂ := (discCross₂ M γ c).trans (stripB₄₂_stripA₁₄ M γ c).symm
  one₃ := discOne₃ M γ c
  one₄ := stripOne₄ M γ c
  cross₃ := mixedCross₃ M γ c
  cross₄ := mixedCross₄ M γ c

set_option synthInstance.maxHeartbeats 400000 in
/-- **The excision maps on the targets** `Y₁ = PolygonLp Sₕ 4`, `Y₂ = capTargetSpace M L`,
`Y₃ = discTargetSpace M`, `Y₄ = stripTargetSpace M`. -/
@[expose] def excisionTargetMaps :
    ExcisionMaps (PolygonLp (V := Fibre) (Sₕ) 4) (capTargetSpace M L) (discTargetSpace M)
      (stripTargetSpace M) where
  a₁₃ := discA₁₃Y M c
  a₁₄ := stripA₁₄Y M c
  a₂₃ := discA₂₃Y M c
  a₂₄ := stripA₂₄Y M c
  b₃₁ := discB₃₁Y M c
  b₄₁ := stripB₄₁Y M c
  b₃₂ := discB₃₂Y M c
  b₄₂ := stripB₄₂Y M c
  one₁ := excisionOne₁Y M c
  one₂ := excisionOne₂Y M c
  cross₁ := (discCross₁Y M γ c).trans (stripB₄₁Y_stripA₂₄Y M γ c).symm
  cross₂ := (discCross₂Y M γ c).trans (stripB₄₂Y_stripA₁₄Y M γ c).symm
  one₃ := discOne₃Y M c
  one₄ := stripOne₄Y M c
  cross₃ := mixedCross₃Y M c
  cross₄ := mixedCross₄Y M c

/-! ### The fields are the named maps -/

@[simp] theorem excisionSourceMaps_a₁₃ : (excisionSourceMaps M γ c).a₁₃ = discA₁₃ M γ c := rfl
@[simp] theorem excisionSourceMaps_a₁₄ : (excisionSourceMaps M γ c).a₁₄ = stripA₁₄ M c := rfl
@[simp] theorem excisionSourceMaps_a₂₃ : (excisionSourceMaps M γ c).a₂₃ = discA₂₃ M γ c := rfl
@[simp] theorem excisionSourceMaps_a₂₄ : (excisionSourceMaps M γ c).a₂₄ = stripA₂₄ M γ c := rfl
@[simp] theorem excisionSourceMaps_b₃₁ : (excisionSourceMaps M γ c).b₃₁ = discB₃₁ M γ c := rfl
@[simp] theorem excisionSourceMaps_b₄₁ : (excisionSourceMaps M γ c).b₄₁ = stripB₄₁ M c := rfl
@[simp] theorem excisionSourceMaps_b₃₂ : (excisionSourceMaps M γ c).b₃₂ = discB₃₂ M γ c := rfl
@[simp] theorem excisionSourceMaps_b₄₂ : (excisionSourceMaps M γ c).b₄₂ = stripB₄₂ M γ c := rfl

@[simp] theorem excisionTargetMaps_a₁₃ : (excisionTargetMaps M γ c).a₁₃ = discA₁₃Y M c := rfl
@[simp] theorem excisionTargetMaps_a₁₄ : (excisionTargetMaps M γ c).a₁₄ = stripA₁₄Y M c := rfl
@[simp] theorem excisionTargetMaps_a₂₃ : (excisionTargetMaps M γ c).a₂₃ = discA₂₃Y M c := rfl
@[simp] theorem excisionTargetMaps_a₂₄ : (excisionTargetMaps M γ c).a₂₄ = stripA₂₄Y M c := rfl
@[simp] theorem excisionTargetMaps_b₃₁ : (excisionTargetMaps M γ c).b₃₁ = discB₃₁Y M c := rfl
@[simp] theorem excisionTargetMaps_b₄₁ : (excisionTargetMaps M γ c).b₄₁ = stripB₄₁Y M c := rfl
@[simp] theorem excisionTargetMaps_b₃₂ : (excisionTargetMaps M γ c).b₃₂ = discB₃₂Y M c := rfl
@[simp] theorem excisionTargetMaps_b₄₂ : (excisionTargetMaps M γ c).b₄₂ = stripB₄₂Y M c := rfl

/-! ### The strip commutators with the structure fields -/

/-- **Commutator `(1,4)`** of `index_add_of_excision` (Rellich on the window of every end). -/
theorem excisionCommutator₁₄ :
    IsCompactOperator ⇑((excisionTargetMaps M γ c).a₁₄.comp (selectedDeepOperator M) -
      (stripOperator₄ M).comp (excisionSourceMaps M γ c).a₁₄) :=
  stripCommutator₁₄_isCompact M c

/-- **Commutator `(2,4)`** of `index_add_of_excision`. -/
theorem excisionCommutator₂₄ :
    IsCompactOperator ⇑((excisionTargetMaps M γ c).a₂₄.comp (capOperator₂ M L γ) -
      (stripOperator₄ M).comp (excisionSourceMaps M γ c).a₂₄) :=
  stripCommutator₂₄_isCompact M γ c

end JainFirst.Unconditional.Polygon.Caps.Excision
