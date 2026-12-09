module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Selected.CapDegree
public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.Final

/-!
# The cap degree convention, closing statements (node `cap-degree`)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11g, Lemma 11.11 and (11.39). The statements of
`Selected/CapDegree.lean` and `Parity/CapParity.lean` with the gluing identity `gzIdentity` (package B, Seidel (11.9)
for a strip body capped at both ends) substituted, so that no hypothesis beyond the data remains.

At the selected centre, for every cap depth `3 ≤ L` and every cap path matched to the brane orientations:

* **CD-2 `selectedInputCap_index_mod_two`**: `(ind C_in(j.succ) : ZMod 2) = deg (x j)`;
* **CD-3 `selectedOutputCap_index_mod_two`**: `(ind C_out : ZMod 2) = deg z + |Dart E|` (the form read by
  `Capping.fixedIndex_parity_of_capping`), and `selectedOutputCap_index_mod_two'`: `(ind C_out : ZMod 2) = deg z`.

Generic integer statements (CD-4), for every host `R`, every compatible pair `(Ω, J)` and `3 ≤ L`:

* **`baseCap_index`**: the base cap (the quarter rotation `J Λ → Λ` of (11.21)) has index `0`;
* **`inCap_add_outCap_index_closed`**: an input and an output cap of one transverse pair glue to a loop,
  `ind C_in + ind C_out = rk + μ`;
* **`inCap_index_eq_strip_closed`**: a cap is the base cap glued to a strip with moving boundary, up to the Maslov
  indices of the two glued loops.

and the generic parities **`inCap_index_parity`**, **`outCap_index_parity`** for an orientation-matched path:
`ind C_in ≡ pairDegree e₀ e₁ + rk` and `ind C_out ≡ pairDegree ee es`. The rank term is the degree of the base pair;
evenness of `|Dart E| = 2 |E|` removes it only in the selected statements.
-/

public noncomputable section

open Complex Filter Function Manifold Matrix Module Set TauCeti
open scoped ContDiff ENNReal Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps JainFirst.DiscSobolev
open AffineEndRadiiCaps

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ### Generic statements -/

section Generic

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : SymplecticForm V} {J : AlmostComplexStructure V}

/-- **CD-4a: the base cap has index `0`** (Seidel, proof of Lemma 11.11: two copies glue to a disc whose loop has
Maslov index `-rk`). -/
theorem baseCap_index (hJ : Ω.Compatible J) {Λ : Submodule ℝ V} (hΛ : Ω.IsLagrangian Λ) {L δ : ℝ}
    (hL : 3 ≤ L) (hδ : 0 ≤ δ) (hInv : (pairOperator J (Λ.map J.toLinearMap) Λ δ).IsInvertible) :
    (inCap R (basePathIn hJ hΛ) (firstInput hn) L δ).index = 0 :=
  inCap_basePathIn_index R V (gzIdentity R V) hJ hΛ hL hδ hInv

/-- **CD-4b: two caps of one transverse pair** glue to a loop: `ind C_in + ind C_out = rk + μ`. -/
theorem inCap_add_outCap_index_closed (hJ : Ω.Compatible J) {rk : ℕ} (hdim : finrank ℝ V = 2 * rk)
    (A : V ≃L[ℝ] (Fin rk → ℂ)) (hA : ∀ v, A (capJ J v) = Complex.I • A v) {Λ₀ Λ₁ : Submodule ℝ V}
    (hΛ₀ : Ω.IsLagrangian Λ₀) (hΛ₁ : Ω.IsLagrangian Λ₁) (hT : Disjoint Λ₀ Λ₁) (γ : CapPath Ω J Λ₀ Λ₁)
    (η : CapPath Ω J Λ₁ Λ₀) {L L' δ : ℝ} (hL : 3 ≤ L) (hL' : 3 ≤ L') (hδ : 0 ≤ δ)
    (hInv : (pairOperator J Λ₀ Λ₁ δ).IsInvertible) :
    ∃ Λl : TotallyRealLoop (Fin rk → ℂ),
      (∀ z : Circle, circlePlanes Λl z = (gzPlanes R γ η (capPathRefl (J := J) hΛ₀) (capPathRefl (J := J) hΛ₁)
        L L' (z : ℂ)).map (A : V →ₗ[ℝ] (Fin rk → ℂ))) ∧
      (inCap R γ (firstInput hn) L δ).index + (outCap R η L' δ).index = (rk : ℤ) + Λl.maslovIndex :=
  inCap_add_outCap_index R V (gzIdentity R V) hJ hdim A hA hΛ₀ hΛ₁ hT γ η hL hL' hδ hInv

/-- **CD-4c: a cap is the base cap glued to a strip** (Seidel, proof of Lemma 11.11), up to the Maslov indices of
the two glued loops. -/
theorem inCap_index_eq_strip_closed (hJ : Ω.Compatible J) {rk : ℕ} (hdim : finrank ℝ V = 2 * rk)
    (A : V ≃L[ℝ] (Fin rk → ℂ)) (hA : ∀ v, A (capJ J v) = Complex.I • A v) {Λ₀ Λ₁ : Submodule ℝ V}
    (hΛ₀ : Ω.IsLagrangian Λ₀) (hΛ₁ : Ω.IsLagrangian Λ₁) (hT : Disjoint Λ₀ Λ₁) (γ : CapPath Ω J Λ₀ Λ₁)
    (η : CapPath Ω J Λ₁ Λ₀) (σ₀ : CapPath Ω J Λ₀ (Λ₁.map J.toLinearMap)) {L L' δ : ℝ} (hL : 3 ≤ L)
    (hL' : 3 ≤ L') (hδ : 0 ≤ δ) (hInv : (pairOperator J Λ₀ Λ₁ δ).IsInvertible)
    (hInvB : (pairOperator J (Λ₁.map J.toLinearMap) Λ₁ δ).IsInvertible) :
    (zOperator σ₀ (capPathRefl (J := J) hΛ₁) δ).IsFredholm ∧
      ∃ Λa Λb : TotallyRealLoop (Fin rk → ℂ),
        (∀ z : Circle, circlePlanes Λa z = (gzPlanes R γ η (capPathRefl (J := J) hΛ₀) (capPathRefl (J := J) hΛ₁)
          L L' (z : ℂ)).map (A : V →ₗ[ℝ] (Fin rk → ℂ))) ∧
        (∀ z : Circle, circlePlanes Λb z = (gzPlanes R (basePathIn hJ hΛ₁) η σ₀ (capPathRefl (J := J) hΛ₁)
          L L' (z : ℂ)).map (A : V →ₗ[ℝ] (Fin rk → ℂ))) ∧
        (inCap R γ (firstInput hn) L δ).index = (zOperator σ₀ (capPathRefl (J := J) hΛ₁) δ).index +
          (inCap R (basePathIn hJ hΛ₁) (firstInput hn) L δ).index + Λa.maslovIndex - Λb.maslovIndex :=
  inCap_index_eq_strip R V (gzIdentity R V) hJ hdim A hA hΛ₀ hΛ₁ hT γ η σ₀ hL hL' hδ hInv hInvB

/-- **The parity of an input cap with an orientation-matched path** (Seidel, Lemma 11.11 and (11.39)):
`ind C_in ≡ pairDegree e₀ e₁ + rk`, the rank being the degree of the base pair. -/
theorem inCap_index_parity (hJ : Ω.Compatible J) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hdim : finrank ℝ V = 2 * Fintype.card ι) {Λ₀ Λ₁ : Submodule ℝ V} (hT : Disjoint Λ₀ Λ₁)
    (γ : CapPath Ω J Λ₀ Λ₁) (e₀ : Basis ι ℝ Λ₀) (e₁ : Basis ι ℝ Λ₁)
    (hγ : Orientation.map ι γ.endMap e₀.orientation = e₁.orientation) {L δ : ℝ} (hL : 3 ≤ L) (hδ : 0 ≤ δ)
    (hInv : ∃ ε > δ, ∀ ν : ℝ, |ν| < ε → (pairOperator J Λ₀ Λ₁ ν).IsInvertible)
    (hInvB : ∃ ε > δ, ∀ ν : ℝ, |ν| < ε → (pairOperator J (Λ₁.map J.toLinearMap) Λ₁ ν).IsInvertible) :
    ((inCap R γ (firstInput hn) L δ).index : ZMod 2) = pairDegree Ω e₀ e₁ + (Fintype.card ι : ZMod 2) :=
  inCap_index_mod_two R V (gzIdentity R V) hJ hdim hT γ e₀ e₁ hγ hL hδ hInv hInvB

/-- **The parity of an output cap with an orientation-matched path**, with the planes in the order of the output
end: `ind C_out ≡ pairDegree ee es`. -/
theorem outCap_index_parity (hJ : Ω.Compatible J) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hdim : finrank ℝ V = 2 * Fintype.card ι) {Λs Λe : Submodule ℝ V} (hT : Disjoint Λs Λe)
    (γ : CapPath Ω J Λs Λe) (es : Basis ι ℝ Λs) (ee : Basis ι ℝ Λe)
    (hγ : Orientation.map ι γ.endMap es.orientation = ee.orientation) {L δ : ℝ} (hL : 3 ≤ L) (hδ : 0 ≤ δ)
    (hInv : ∃ ε > δ, ∀ ν : ℝ, |ν| < ε → (pairOperator J Λs Λe ν).IsInvertible)
    (hInvB : ∃ ε > δ, ∀ ν : ℝ, |ν| < ε → (pairOperator J (Λe.map J.toLinearMap) Λe ν).IsInvertible) :
    ((outCap R γ L δ).index : ZMod 2) = pairDegree Ω ee es :=
  outCap_index_mod_two' R V (gzIdentity R V) hJ hdim hT γ es ee hγ hL hδ hInv hInvB

end Generic

/-! ### The selected centre -/

section Selected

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

/-- **CD-2: the parity of a selected input cap is the degree of its generator** (Seidel, Lemma 11.11): for `3 ≤ L`
and a cap path matched to the brane orientations, the index of the input cap at end `j.succ` has the parity of the
degree of the input generator `x j`. -/
theorem selectedInputCap_index_mod_two
    (M : SelectedLocalModel G φ a hn X d₀ x z u) (j : Fin n) {L : ℝ} (hL : 3 ≤ L)
    (γ : CapPath (selectedEndModel M j.succ).c.form (selectedEndModel M j.succ).c.complexStructure
      (selectedEndModel M j.succ).c.lowerPlane (selectedEndModel M j.succ).c.upperPlane)
    (hγ : InputBraneCompatible M j.succ γ) :
    ((selectedInputCapOperator M j.succ L γ).index : ZMod 2) =
      (selectedGeometry G φ a).degree (X j.castSucc) (X j.succ) (x j) :=
  selectedInputCap_index_mod_two_of_gz (gzIdentity (harmonicAffineEndRadii d₀.val hn) Fibre) M j hL γ hγ

/-- **CD-3: the parity of the selected output cap is the degree of the output generator.** -/
theorem selectedOutputCap_index_mod_two'
    (M : SelectedLocalModel G φ a hn X d₀ x z u) {L : ℝ} (hL : 3 ≤ L)
    (γ : CapPath (selectedEndModel M 0).c.form (selectedEndModel M 0).c.complexStructure
      (selectedEndModel M 0).c.upperPlane (selectedEndModel M 0).c.lowerPlane)
    (hγ : OutputBraneCompatible M γ) :
    ((selectedOutputCapOperator M L γ).index : ZMod 2) =
      (selectedGeometry G φ a).degree (X 0) (X (Fin.last n)) z :=
  selectedOutputCap_index_mod_two_of_gz' (gzIdentity (harmonicAffineEndRadii d₀.val hn) Fibre) M hL γ hγ

/-- **CD-3 in the form read by `Capping.fixedIndex_parity_of_capping`**: `(ind C_out : ZMod 2) = deg z + |Dart E|`
(`|Dart E| = 2 |E|` vanishes in `ZMod 2`). -/
theorem selectedOutputCap_index_mod_two
    (M : SelectedLocalModel G φ a hn X d₀ x z u) {L : ℝ} (hL : 3 ≤ L)
    (γ : CapPath (selectedEndModel M 0).c.form (selectedEndModel M 0).c.complexStructure
      (selectedEndModel M 0).c.upperPlane (selectedEndModel M 0).c.lowerPlane)
    (hγ : OutputBraneCompatible M γ) :
    ((selectedOutputCapOperator M L γ).index : ZMod 2) =
      (selectedGeometry G φ a).degree (X 0) (X (Fin.last n)) z + (Fintype.card (Dart Eg) : ZMod 2) :=
  selectedOutputCap_index_mod_two_of_gz (gzIdentity (harmonicAffineEndRadii d₀.val hn) Fibre) M hL γ hγ

end Selected

end JainFirst.Unconditional.Polygon.Caps.Degree
