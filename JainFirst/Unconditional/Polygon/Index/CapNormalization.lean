module

public import JainFirst.Unconditional.Polygon.Index.CentreParity
public import JainFirst.Unconditional.Polygon.Caps.Degree.Parity.ReversePath
import all JainFirst.Unconditional.Polygon.Caps.Degree.Selected.Brane

/-!
# Complementary caps in the polygon index formula

For reverse paths at a common chord the two cap indices sum to the complex rank.
This expresses the index of the actual selected centre using an input cap index
at every chord, with opposite signs at the input and output ends.
-/

public noncomputable section

open Complex Function Manifold Module TauCeti JainFirst.DiscSobolev
open scoped BigOperators ContDiff ENNReal Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Unconditional.Polygon.Index

open JainFirst.Floer JainFirst.Floer.CayleyEnds JainFirst.Floer.V4
  JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.Unconditional.Polygon.Centre
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Caps.Degree JainFirst.Unconditional.Polygon.Caps.Excision
open AffineEndRadiiCaps

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem capPathReverse_endMap {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : SymplecticForm V} {J : AlmostComplexStructure V} {Λ₀ Λ₁ : Submodule ℝ V}
    (γ : CapPath Ω J Λ₀ Λ₁) : (capPathReverse γ).endMap = γ.endMap.symm := by
  apply LinearEquiv.ext
  intro v
  apply Subtype.ext
  apply γ.frame_injective 1
  rw [CapPath.endMap_apply, capPathReverse_frame, γ.left (-1) le_rfl]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, γ.frame_inv]
  rw [← CapPath.endMap_apply, LinearEquiv.apply_symm_apply]

/-- The cap operators of a transverse pair with reversed paths have complementary indices. -/
theorem inCap_add_outCap_index_reverse {n : ℕ} {d : Domain n} {hn : 1 ≤ n}
    (R : AffineEndRadii d hn) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {Ω : SymplecticForm V} {J : AlmostComplexStructure V}
    (hJ : Ω.Compatible J) {r : ℕ} (hdim : finrank ℝ V = 2 * r)
    (A : V ≃L[ℝ] (Fin r → ℂ)) (hA : ∀ v, A (capJ J v) = Complex.I • A v)
    {Λ₀ Λ₁ : Submodule ℝ V} (hΛ₀ : Ω.IsLagrangian Λ₀) (hΛ₁ : Ω.IsLagrangian Λ₁)
    (hT : Disjoint Λ₀ Λ₁) (γ : CapPath Ω J Λ₀ Λ₁)
    {L L' δ : ℝ} (hL : 3 ≤ L) (hL' : 3 ≤ L') (hδ : 0 ≤ δ)
    (hInv : (pairOperator J Λ₀ Λ₁ δ).IsInvertible) :
    (inCap R γ (firstInput hn) L δ).index +
      (outCap R (capPathReverse γ) L' δ).index = (r : ℤ) := by
  obtain ⟨loop, hlo, hindex⟩ := inCap_add_outCap_index_closed R hJ hdim A hA hΛ₀ hΛ₁ hT
    γ (capPathReverse γ) hL hL' hδ hInv
  simpa only [gzLoop_maslovIndex_reverse R hΛ₀ hΛ₁ γ A hA hL hL' loop hlo, add_zero]
    using hindex

/-- Changing the depth of a cap preserves its integer index, by using the same
complementary cap in both excision identities. -/
theorem inCap_index_eq_of_depth {n : ℕ} {d : Domain n} {hn : 1 ≤ n}
    (R : AffineEndRadii d hn) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {Ω : SymplecticForm V} {J : AlmostComplexStructure V}
    (hJ : Ω.Compatible J) {r : ℕ} (hdim : finrank ℝ V = 2 * r)
    (A : V ≃L[ℝ] (Fin r → ℂ)) (hA : ∀ v, A (capJ J v) = Complex.I • A v)
    {Λ₀ Λ₁ : Submodule ℝ V} (hΛ₀ : Ω.IsLagrangian Λ₀) (hΛ₁ : Ω.IsLagrangian Λ₁)
    (hT : Disjoint Λ₀ Λ₁) (γ : CapPath Ω J Λ₀ Λ₁)
    {L L' δ : ℝ} (hL : 3 ≤ L) (hL' : 3 ≤ L') (hδ : 0 ≤ δ)
    (hInv : (pairOperator J Λ₀ Λ₁ δ).IsInvertible) :
    (inCap R γ (firstInput hn) L δ).index = (inCap R γ (firstInput hn) L' δ).index := by
  have h₁ := inCap_add_outCap_index_reverse R hJ hdim A hA hΛ₀ hΛ₁ hT γ hL le_rfl hδ hInv
  have h₂ := inCap_add_outCap_index_reverse R hJ hdim A hA hΛ₀ hΛ₁ hT γ hL' le_rfl hδ hInv
  omega

/-- The same cap path has the same index on different hosts. The half-plane
change of coordinates preserves its boundary parameter. -/
theorem inCap_index_eq_of_host {n m : ℕ} {d : Domain n} {e : Domain m}
    {hn : 1 ≤ n} {hm : 1 ≤ m} (R : AffineEndRadii d hn) (S : AffineEndRadii e hm)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : SymplecticForm V} {J : AlmostComplexStructure V} {Λ₀ Λ₁ : Submodule ℝ V}
    (γ : CapPath Ω J Λ₀ Λ₁) (i : Fin (n + 1)) (j : Fin (m + 1)) (L δ : ℝ) :
    (inCap R γ i L δ).index = (inCap S γ j L δ).index := by
  let W := halfPlaneChart (inputCapDomain e)
  let U := halfPlaneChart (inputCapDomain d)
  have hr := S.radius_pos j
  have hr' := R.radius_pos i
  have hforward : ∀ i' j' q, q ∈ (inputCapDomain d).side i' →
      capHostMap W U (S.center j) (R.center i) (S.radius j / R.radius i) q ∈
        (inputCapDomain e).side j' →
      inputCapPlanes S γ j L j' (capHostMap W U (S.center j) (R.center i)
        (S.radius j / R.radius i) q) ≤ inputCapPlanes R γ i L i' q := by
    intro i' j' q hq _
    change γ.plane (inputCapCoordinate S j L _) ≤ γ.plane (inputCapCoordinate R i L q)
    rw [inputCapCoordinate_eq_chart, inputCapCoordinate_eq_chart,
      chartCoordinate_capHostMap W U hr hr' (side_subset_surface' _ i' hq)]
  have hback : ∀ i' j' q, q ∈ (inputCapDomain e).side i' →
      capHostMap U W (R.center i) (S.center j) (R.radius i / S.radius j) q ∈
        (inputCapDomain d).side j' →
      inputCapPlanes R γ i L j' (capHostMap U W (R.center i) (S.center j)
        (R.radius i / S.radius j) q) ≤ inputCapPlanes S γ j L i' q := by
    intro i' j' q hq _
    change γ.plane (inputCapCoordinate R i L _) ≤ γ.plane (inputCapCoordinate S j L q)
    rw [inputCapCoordinate_eq_chart, inputCapCoordinate_eq_chart,
      chartCoordinate_capHostMap U W hr' hr (side_subset_surface' _ i' hq)]
  unfold inCap
  rw [inputCapSobolevData_eq_chart R i, inputCapSobolevData_eq_chart S j]
  exact (capSobolevData_capOperator_index_eq W U hr hr'
    (fun q hq ↦ halfPlaneChart_factor (inputCapDomain e) hq)
    (fun q hq ↦ halfPlaneChart_factor (inputCapDomain d) hq) hforward hback
    (capJ_mul_self V J)).symm

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg}
  {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Rh" => harmonicAffineEndRadii d₀.val hn
local notation "δ" => selectedWeight G φ

/-- Reversing an input-compatible path gives the brane-compatible output path
at the same chord. -/
theorem outputBraneCompatible_of_reverse (M : SelectedLocalModel G φ a hn X d₀ x z u)
    (γ : CapPath (selectedEndModel M 0).c.form (selectedEndModel M 0).c.complexStructure
      (selectedEndModel M 0).c.lowerPlane (selectedEndModel M 0).c.upperPlane)
    (hγ : InputBraneCompatible M 0 γ) : OutputBraneCompatible M (capPathReverse γ) := by
  unfold InputBraneCompatible at hγ
  unfold OutputBraneCompatible
  intro hNonempty
  have h := @hγ hNonempty
  rw [capPathReverse_endMap, ← h, ← orientation_map_trans]
  simp

/-- The output cap at the selected centre complements the input cap of the same end model. -/
theorem selectedOutputCap_index_add_reverse (M : SelectedLocalModel G φ a hn X d₀ x z u)
    (γ : CapPath (selectedEndModel M 0).c.form (selectedEndModel M 0).c.complexStructure
      (selectedEndModel M 0).c.lowerPlane (selectedEndModel M 0).c.upperPlane)
    {L L' : ℝ} (hL : 3 ≤ L) (hL' : 3 ≤ L') :
    (inCap (Rh) γ (firstInput (by omega)) L δ).index +
      (selectedOutputCapOperator M L' (capPathReverse γ)).index = (Fintype.card Dt : ℤ) := by
  obtain ⟨A, hA⟩ := excisionCapGauge_isInvertible M 0
  have hComplex (v : Dt → EuclideanSpace ℝ (Fin 2)) :
      A (capJ (selectedEndModel M 0).c.complexStructure v) = Complex.I • A v := by
    change A.toContinuousLinearMap _ = Complex.I • A.toContinuousLinearMap v
    rw [hA]
    exact excisionCapGauge_complex M 0 v
  obtain ⟨ε, hε, hInvertible⟩ := selectedEndModel_invertible_interval M 0
  have hWeight := selectedWeight_pos G φ
  rw [selectedOutputCapOperator_eq_outCap]
  exact inCap_add_outCap_index_reverse (Rh) (selectedEndModel M 0).c.compatible
    finrank_selectedFibre A hComplex (selectedEndModel M 0).c.lowerLagrangian
    (selectedEndModel M 0).c.upperLagrangian (selectedEndModel M 0).c.transverse
    γ hL hL' hWeight.le (hInvertible _ (by rwa [abs_of_pos hWeight]))

/-- The index of the actual fixed-domain derivative, using reverse caps.
The cap at the output is expressed using the same input convention as every other end. -/
theorem centreDerivative_index_eq_maslov_add_capOutput_sub_capInputs
    (M : SelectedLocalModel G φ a hn X d₀ x z u)
    (γout : CapPath (selectedEndModel M 0).c.form (selectedEndModel M 0).c.complexStructure
      (selectedEndModel M 0).c.lowerPlane (selectedEndModel M 0).c.upperPlane)
    (γin : ∀ j : Fin n, CapPath (selectedEndModel M j.succ).c.form
      (selectedEndModel M j.succ).c.complexStructure (selectedEndModel M j.succ).c.lowerPlane
      (selectedEndModel M j.succ).c.upperPlane)
    {L : ℝ} (c : ExcisionCut M L) :
    M.centreDerivative.index = (excisionLoop M ⟨capPathReverse γout, γin⟩ c).maslovIndex +
      (inCap (Rh) γout (firstInput (by omega)) L δ).index -
      ∑ j : Fin n, (selectedInputCapOperator M j.succ L (γin j)).index := by
  have hL : 3 ≤ L := by linarith [c.five_lt_L]
  have hcap := selectedOutputCap_index_add_reverse M γout hL hL
  have hcentre := centreDerivative_index_add_caps M ⟨capPathReverse γout, γin⟩ c
  dsimp only at hcentre
  omega

end JainFirst.Unconditional.Polygon.Index
