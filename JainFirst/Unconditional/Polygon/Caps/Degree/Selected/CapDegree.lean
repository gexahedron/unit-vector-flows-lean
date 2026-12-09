module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Selected.Degree
public import JainFirst.Unconditional.Polygon.Caps.Degree.Selected.BaseInterval
public import JainFirst.Unconditional.Polygon.Caps.Degree.Parity.CapParity
import all JainFirst.Unconditional.Polygon.Caps.Degree.Selected.Brane
import all JainFirst.Unconditional.Polygon.Caps.Degree.Interface

/-!
# The cap degree convention at the selected centre (node `cap-degree`, CD-2, CD-3)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11g, Lemma 11.11 and (11.39): the index of a cap with a
brane-compatible boundary path has the parity of the degree of the generator at its end.

* **CD-2 `selectedInputCap_index_mod_two_of_gz`**: `(ind C_in(j.succ) : ZMod 2) = deg (x j)`;
* **CD-3 `selectedOutputCap_index_mod_two_of_gz`**: `(ind C_out : ZMod 2) = deg z + |Dart E|`, and
  `selectedOutputCap_index_mod_two_of_gz'`: `(ind C_out : ZMod 2) = deg z`.

The statements take `GZIdentity Rh Fibre` (package B, Seidel (11.9) for a strip body capped at both ends) as a
hypothesis until it is proved; everything else is proved: the host transports of package A (`transportK`,
`transportOut`, `transportFibre`), the generic cap parity C6 (`inCap_index_mod_two`, `outCap_index_mod_two'`), the
weight intervals of the end model (`selectedEndModel_invertible_interval`) and of the base pairs
(`selectedBase_invertible_interval`), and the degree identification C8 (`selectedEnd_pairDegree`,
`selectedInput_degree_eq`, `selectedOutput_degree_eq`).

The generic input formula is `deg + rk` (`rk = |Dart E|`, the degree of the base pair); here `rk = 2 |E|` is even
(`card_dart_even'`), which is the only place where the evenness is used. The generic output formula
`outCap_index_mod_two'` has no `rk` term; the first form of CD-3 adds `|Dart E| = 0` in `ZMod 2` to match the
consumer's `hout`.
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
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "J₀" => potentialProductStructure Dt
local notation "P⋆" => selectedPair G φ
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)

omit [Fintype Vg] in
/-- `|Dart E| = 2 |E|` vanishes in `ZMod 2`. -/
theorem card_dart_zmod_two : (Fintype.card (Dart Eg) : ZMod 2) = 0 := by
  rw [ZMod.natCast_eq_zero_iff_even]
  refine ⟨Fintype.card Eg, ?_⟩
  rw [Fintype.card_prod, Fintype.card_bool]
  ring

omit [Fintype Vg] in
/-- The real dimension of the selected fibre is `2 |Dart E|`. -/
theorem finrank_selectedFibre : finrank ℝ Fibre = 2 * Fintype.card Dt := by
  rw [Module.finrank_pi_fintype]
  simp [finrank_euclideanSpace, Finset.sum_const, Finset.card_univ, mul_comm]

omit [Fintype Vg] in
theorem finrank_selectedFibre' : finrank ℝ Fibre = 2 * Fintype.card ι := by
  rw [finrank_selectedFibre, Fintype.card_fin]

/-- Two bases of planes indexed by an empty type are carried to each other's orientation by every isomorphism. -/
theorem orientation_map_of_isEmpty {κ : Type*} [Fintype κ] [DecidableEq κ] [IsEmpty κ] {V : Type*}
    [AddCommGroup V] [Module ℝ V] {Λ₀ Λ₁ : Submodule ℝ V} (g : Λ₀ ≃ₗ[ℝ] Λ₁) (e₀ : Basis κ ℝ Λ₀)
    (e₁ : Basis κ ℝ Λ₁) : Orientation.map κ g e₀.orientation = e₁.orientation := by
  rw [← Basis.orientation_map, Basis.orientation_eq_iff_det_pos, Basis.det_apply, Matrix.det_isEmpty]
  exact one_pos

/-- **CD-2: the parity of a selected input cap** (Seidel, Lemma 11.11): for `3 ≤ L` and a brane-compatible path, the
index of the input cap at end `j.succ` has the parity of the degree of the input generator `x j`. Hypothesis: the
gluing identity `GZIdentity` of package B on the selected host. -/
theorem selectedInputCap_index_mod_two_of_gz
    (hGZ : GZIdentity (harmonicAffineEndRadii d₀.val hn) Fibre)
    (M : SelectedLocalModel G φ a hn X d₀ x z u) (j : Fin n) {L : ℝ} (hL : 3 ≤ L)
    (γ : CapPath (selectedEndModel M j.succ).c.form (selectedEndModel M j.succ).c.complexStructure
      (selectedEndModel M j.succ).c.lowerPlane (selectedEndModel M j.succ).c.upperPlane)
    (hγ : InputBraneCompatible M j.succ γ) :
    ((selectedInputCapOperator M j.succ L γ).index : ZMod 2) =
      (selectedGeometry G φ a).degree (X j.castSucc) (X j.succ) (x j) := by
  classical
  have hL0 : (0 : ℝ) ≤ L := by linarith
  rw [selectedInputCapOperator_eq_inCap,
    ((transportK (harmonicAffineEndRadii d₀.val hn) Fibre) j.succ (Fin.succ_ne_zero j) γ L (selectedWeight G φ) hL0).2]
  have hInv : ∃ ε > selectedWeight G φ, ∀ ν : ℝ, |ν| < ε →
      (pairOperator (selectedEndModel M j.succ).c.complexStructure (selectedEndModel M j.succ).c.lowerPlane (selectedEndModel M j.succ).c.upperPlane ν).IsInvertible :=
    selectedEndModel_invertible_interval M j.succ
  have hInvB := selectedBase_invertible_interval G φ (selectedEndModel M j.succ).c.compatible (selectedEndModel M j.succ).c.upperLagrangian finrank_selectedFibre
  have hδ : 0 ≤ selectedWeight G φ := (selectedWeight_pos G φ).le
  rw [selectedInput_degree_eq M j]
  by_cases hD : Nonempty Dt
  · have h := inCap_index_mod_two (harmonicAffineEndRadii d₀.val hn) Fibre hGZ (selectedEndModel M j.succ).c.compatible finrank_selectedFibre' (selectedEndModel M j.succ).c.transverse γ
      (braneLowerBasis G φ (FloerGeometry.stripDataAtEnd (Base) X j.succ)
        (selectedStripDataAtEnd_hamiltonian X j.succ) (selectedEndChord M j.succ) (selectedEndChart M j.succ)
        (selectedEndChord_spec M j.succ).1 (selectedEndChord_spec M j.succ).2.2.1)
      (braneUpperBasis G φ (FloerGeometry.stripDataAtEnd (Base) X j.succ)
        (selectedStripDataAtEnd_hamiltonian X j.succ) (selectedEndChord M j.succ) (selectedEndChart M j.succ)
        (selectedEndChord_spec M j.succ).1 (selectedEndChord_spec M j.succ).2.2.2.1)
      (@hγ hD) hL hδ hInv hInvB
    rw [h,
      selectedEnd_pairDegree M j.succ, Fintype.card_fin, card_dart_zmod_two, add_zero]
  · have : IsEmpty Dt := not_nonempty_iff.mp hD
    have hι : IsEmpty ι := by
      rw [← Fintype.card_eq_zero_iff, Fintype.card_fin]
      exact Fintype.card_eq_zero
    have hr₀ : finrank ℝ (selectedEndModel M j.succ).c.lowerPlane = Fintype.card Dt := by
      have := (selectedEndModel M j.succ).c.lowerLagrangian.two_mul_finrank
      rw [finrank_selectedFibre] at this
      omega
    have hr₁ : finrank ℝ (selectedEndModel M j.succ).c.upperPlane = Fintype.card Dt := by
      have := (selectedEndModel M j.succ).c.upperLagrangian.two_mul_finrank
      rw [finrank_selectedFibre] at this
      omega
    let e₀ : Basis ι ℝ (selectedEndModel M j.succ).c.lowerPlane := Module.finBasisOfFinrankEq ℝ (selectedEndModel M j.succ).c.lowerPlane hr₀
    let e₁ : Basis ι ℝ (selectedEndModel M j.succ).c.upperPlane := Module.finBasisOfFinrankEq ℝ (selectedEndModel M j.succ).c.upperPlane hr₁
    rw [inCap_index_mod_two (harmonicAffineEndRadii d₀.val hn) Fibre hGZ (selectedEndModel M j.succ).c.compatible finrank_selectedFibre' (selectedEndModel M j.succ).c.transverse γ e₀ e₁
      (orientation_map_of_isEmpty _ e₀ e₁) hL hδ hInv hInvB, pairDegree_of_isEmpty,
      roundGraphRelativeChordGeometricDegree_of_isEmpty, Fintype.card_fin, card_dart_zmod_two, add_zero]

/-- **CD-3 (second form): the parity of the selected output cap** (Seidel, Lemma 11.11 for the output end): for
`3 ≤ L` and a brane-compatible path, the index of the output cap has the parity of the degree of the output generator
`z`. No evenness of `|Dart E|` is used (the generic output formula `outCap_index_mod_two'`). Hypothesis:
`GZIdentity` of package B on the selected host. -/
theorem selectedOutputCap_index_mod_two_of_gz'
    (hGZ : GZIdentity (harmonicAffineEndRadii d₀.val hn) Fibre)
    (M : SelectedLocalModel G φ a hn X d₀ x z u) {L : ℝ} (hL : 3 ≤ L)
    (γ : CapPath (selectedEndModel M 0).c.form (selectedEndModel M 0).c.complexStructure
      (selectedEndModel M 0).c.upperPlane (selectedEndModel M 0).c.lowerPlane)
    (hγ : OutputBraneCompatible M γ) :
    ((selectedOutputCapOperator M L γ).index : ZMod 2) =
      (selectedGeometry G φ a).degree (X 0) (X (Fin.last n)) z := by
  classical
  rw [selectedOutputCapOperator_eq_outCap]
  obtain ⟨ε, hε, hI⟩ := selectedEndModel_invertible_interval M 0
  have hInv : ∃ ε > selectedWeight G φ, ∀ ν : ℝ, |ν| < ε →
      (pairOperator (selectedEndModel M 0).c.complexStructure (selectedEndModel M 0).c.upperPlane (selectedEndModel M 0).c.lowerPlane ν).IsInvertible :=
    ⟨ε, hε, fun ν hν ↦ isInvertible_swapModel (δ := ν) (selectedEndModel M 0).c (hI ν hν)⟩
  have hInvB := selectedBase_invertible_interval G φ (selectedEndModel M 0).c.compatible (selectedEndModel M 0).c.lowerLagrangian finrank_selectedFibre
  have hδ : 0 ≤ selectedWeight G φ := (selectedWeight_pos G φ).le
  rw [selectedOutput_degree_eq M]
  by_cases hD : Nonempty Dt
  · have h := outCap_index_mod_two' (harmonicAffineEndRadii d₀.val hn) Fibre hGZ (selectedEndModel M 0).c.compatible finrank_selectedFibre' (selectedEndModel M 0).c.transverse.symm γ
      (braneUpperBasis G φ (FloerGeometry.stripDataAtEnd (Base) X 0)
        (selectedStripDataAtEnd_hamiltonian X 0) (selectedEndChord M 0) (selectedEndChart M 0)
        (selectedEndChord_spec M 0).1 (selectedEndChord_spec M 0).2.2.2.1)
      (braneLowerBasis G φ (FloerGeometry.stripDataAtEnd (Base) X 0)
        (selectedStripDataAtEnd_hamiltonian X 0) (selectedEndChord M 0) (selectedEndChart M 0)
        (selectedEndChord_spec M 0).1 (selectedEndChord_spec M 0).2.2.1)
      (@hγ hD) hL hδ hInv hInvB
    rw [h, selectedEnd_pairDegree M 0]
  · have : IsEmpty Dt := not_nonempty_iff.mp hD
    have hι : IsEmpty ι := by
      rw [← Fintype.card_eq_zero_iff, Fintype.card_fin]
      exact Fintype.card_eq_zero
    have hr₀ : finrank ℝ (selectedEndModel M 0).c.lowerPlane = Fintype.card Dt := by
      have := (selectedEndModel M 0).c.lowerLagrangian.two_mul_finrank
      rw [finrank_selectedFibre] at this
      omega
    have hr₁ : finrank ℝ (selectedEndModel M 0).c.upperPlane = Fintype.card Dt := by
      have := (selectedEndModel M 0).c.upperLagrangian.two_mul_finrank
      rw [finrank_selectedFibre] at this
      omega
    let e₀ : Basis ι ℝ (selectedEndModel M 0).c.lowerPlane := Module.finBasisOfFinrankEq ℝ (selectedEndModel M 0).c.lowerPlane hr₀
    let e₁ : Basis ι ℝ (selectedEndModel M 0).c.upperPlane := Module.finBasisOfFinrankEq ℝ (selectedEndModel M 0).c.upperPlane hr₁
    rw [outCap_index_mod_two' (harmonicAffineEndRadii d₀.val hn) Fibre hGZ (selectedEndModel M 0).c.compatible finrank_selectedFibre' (selectedEndModel M 0).c.transverse.symm γ e₁ e₀
      (orientation_map_of_isEmpty _ e₁ e₀) hL hδ hInv hInvB, pairDegree_of_isEmpty,
      roundGraphRelativeChordGeometricDegree_of_isEmpty]

/-- **CD-3: the parity of the selected output cap**, in the form of the consumer `fixedIndex_parity_of_capping`
(`hout`): `(ind C_out : ZMod 2) = deg z + |Dart E|` (the added term is `0`: `|Dart E| = 2 |E|`). -/
theorem selectedOutputCap_index_mod_two_of_gz
    (hGZ : GZIdentity (harmonicAffineEndRadii d₀.val hn) Fibre)
    (M : SelectedLocalModel G φ a hn X d₀ x z u) {L : ℝ} (hL : 3 ≤ L)
    (γ : CapPath (selectedEndModel M 0).c.form (selectedEndModel M 0).c.complexStructure
      (selectedEndModel M 0).c.upperPlane (selectedEndModel M 0).c.lowerPlane)
    (hγ : OutputBraneCompatible M γ) :
    ((selectedOutputCapOperator M L γ).index : ZMod 2) =
      (selectedGeometry G φ a).degree (X 0) (X (Fin.last n)) z + (Fintype.card (Dart Eg) : ZMod 2) := by
  rw [selectedOutputCap_index_mod_two_of_gz' hGZ M hL γ hγ, card_dart_zmod_two, add_zero]

end JainFirst.Unconditional.Polygon.Caps.Degree
