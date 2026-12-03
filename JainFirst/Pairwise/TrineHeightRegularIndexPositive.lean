module

public import JainFirst.Pairwise.TrineSpatialHeightTranslationPhase
public import JainFirst.Pairwise.TrineSpatialCenteredRegularity
public import JainFirst.Pairwise.TrineSpatialHeightCommonWeight
public import JainFirst.Floer.SplitProductIndex
import all JainFirst.Pairwise.TrineSpatialSectionHeightFredholm
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Positive actual index for every regular nonstationary height strip

The original completed spatial derivative has the nonzero physical
translation in its kernel. Surjectivity therefore forces its Fredholm
index to be at least one. The argument applies to the very witness of
`TrineSpatialSectionHasIndex` supplied to it, at one weight interval
chosen before the compatible datum. Isolation is not required.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator
open scoped BigOperators

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 160000

local notation "P" => TrineProduct
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Jets" => TrineSpatialJetFeatures
local notation "J₀" => triangleProductStructure

local instance trinePositiveIndex_factFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance trinePositiveIndex_properJets : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance trinePositiveIndex_properFibre : ProperSpace Fibre := FiniteDimensional.proper ℝ Fibre

/-- Every regular nonstationary actual index witness has positive full
index. The true weighted translation kernel is constructed on that same
native trace domain; no positivity or physical orbit certificate is
assumed. The Fredholm index realization is an explicit hypothesis. -/
theorem exists_trineHeight_family_uniform_actualIndex_pos
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ v : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) v = J₀ p v)
      (δ : ℝ), 0 < δ → δ < κ →
      ∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary →
      ∀ (T : StripProductTransport (trineSpatialIndexedMap u.map)) (n : ℤ),
        TrineSpatialSectionHasIndex u T δ n → TrineSpatialRegularity u T δ → 1 ≤ n := by
  obtain ⟨κ, hκ, hTranslation⟩ := exists_trineHeight_uniform_nativeTranslationPhase ε hε hπ
  refine ⟨κ, hκ, fun D hH hRound δ hδ hδκ input output u hu T n hIndex hRegular ↦ ?_⟩
  obtain ⟨background, S, U, hU, hG, hF, hJet, hBg, hTube, _, _, _, _, hFred, hI⟩ := hIndex
  let g := trineSpatialResidualPrincipal u.map D
  let f := trineSpatialResidualZeroth u.map D
  let L := S.spatialLinearization background U hU g f hG hF
  have hOnto : Surjective L := hRegular background S U hU hG hF hJet hBg
  obtain ⟨orbit, _, _, _, _, hNonzero, hKernel, _⟩ :=
    hTranslation D hH hRound input output u hu T δ hδ hδκ S hTube
      background U hU hBg hJet hG hF
  have hpos : 0 < L.index := regular_index_pos L hFred hOnto orbit hNonzero hKernel
  rw [hI] at hpos
  omega

/-- The retained genericity witness implies positivity for every actual
centered index realization of its strip, at the same chosen weight. -/
theorem exists_trineHeight_family_uniform_actualIndex_pos_of_offCenter
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ v : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) v = J₀ p v)
      (δ : ℝ), 0 < δ → δ < κ →
      ∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary →
        TrineSpatialOffCenterRegularity u δ →
      ∀ (T : StripProductTransport (trineSpatialIndexedMap u.map)) (n : ℤ),
        TrineSpatialSectionHasIndex u T δ n → 1 ≤ n := by
  obtain ⟨κ, hκ, hPos⟩ := exists_trineHeight_family_uniform_actualIndex_pos ε hε hπ
  refine ⟨κ, hκ, fun D hH hRound δ hδ hδκ input output u hu r T n hIndex ↦ ?_⟩
  exact hPos D hH hRound δ hδ hδκ input output u hu T n hIndex
    (r.regularity_of_nativeIndex T hδ.le hIndex)

/-- A finite family of actual regular nonstationary strips whose full
native indices sum to one has exactly one member. Every component keeps
its own physical index witness. This is the index budget only: no
compactification or geometric index-additivity theorem is asserted. -/
theorem exists_trineHeight_family_uniform_actualIndex_one_components
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ v : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) v = J₀ p v)
      (δ : ℝ), 0 < δ → δ < κ →
      ∀ (ι : Type) [Fintype ι]
        (input output : ι → HamiltonianChord D globalTrine globalEquators)
        (u : ∀ i, Strip D (input i) (output i)),
        (∀ i, (u i).Nonstationary) →
        (∀ i, TrineSpatialOffCenterRegularity (u i) δ) →
      ∀ (T : ∀ i, StripProductTransport (trineSpatialIndexedMap (u i).map))
        (index : ι → ℤ),
        (∀ i, TrineSpatialSectionHasIndex (u i) (T i) δ (index i)) →
        (∑ i, index i) = 1 → ∃ i, index i = 1 ∧ ∀ j, j = i := by
  obtain ⟨κ, hκ, hPos⟩ :=
    exists_trineHeight_family_uniform_actualIndex_pos_of_offCenter ε hε hπ
  refine ⟨κ, hκ, fun D hH hRound δ hδ hδκ ι _ input output u hu r T index hIndex hSum ↦ ?_⟩
  have hPositive (i : ι) : 1 ≤ index i :=
    hPos D hH hRound δ hδ hδκ (input i) (output i) (u i) (hu i) (r i)
      (T i) (index i) (hIndex i)
  obtain ⟨i, hi, _⟩ := unique_active_index index
    (fun j ↦ le_trans (by norm_num) (hPositive j)) hSum
  refine ⟨i, hi.1, fun j ↦ ?_⟩
  by_contra hji
  have hz := hi.2 j hji
  have hp := hPositive j
  omega

end JainFirst.Pairwise.TrineAmbient
