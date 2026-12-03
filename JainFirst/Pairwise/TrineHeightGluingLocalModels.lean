module

public import JainFirst.Pairwise.TrineHeightGluingFixedWeight
public import JainFirst.Pairwise.TrineHeightGluingStationary

/-!
# Three actual local inverses at the original gluing weight

The two original component operators use the opposite signed directional
shifts. The middle operator retains the complete smooth weight transition
in the normalized common chord chart. Their right inverses are returned
as the dependent three-element family used by the physical splice inverse.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface NativeInterface.V2 Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

local notation "Target" => TrineProduct
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => ℝ × ℝ
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local notation "PlaneField" => Bool → ℝ → Submodule ℝ Fibre
local notation "Symbol" => Lp (Fibre × Fibre × Fibre →L[ℝ] Fibre) ∞ μ
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) Target Fibre ∞
local notation "Y" => StripLp (E := Fibre) 4
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}

/-- The literal unweighted left, middle, and right comparison domains. -/
def trineHeightGluingLocalPlanes
    (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ)
    (B : Bool → Submodule ℝ Fibre) : Fin 3 → PlaneField :=
  ![trineSpatialPlanes L.representative.map L.transport (trineSpatialStripEdges L.representative),
    (fun side _ ↦ B side),
    trineSpatialPlanes R.representative.map R.transport (trineSpatialStripEdges R.representative)]

/-- The two original physical symbols and the genuine stationary neck
symbol, with exactly the signs of the fixed growing-weight splice. -/
def trineHeightGluingLocalCoefficients
    (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ)
    (ψ : Chart) : Fin 3 → Symbol :=
  ![stripDirectionalSymbol L.coefficient (-δ),
    stripSmoothWeightSpliceSymbol (constantStripJetSymbol
      (triangleProductStructure.chartPushforward ψ.toOpenPartialHomeomorph 0)) δ,
    stripDirectionalSymbol R.coefficient δ]

/-- Any existing full-weight component pair and normalized physical
splice chart supply all three local inverses at that same weight. The
middle gap is chosen before the datum and before all chart choices. -/
theorem exists_trineHeight_family_uniform_threeLocalInverses
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
      (input middle output : HamiltonianChord D globalTrine globalEquators)
      (q₀ : IsolatedStrip middle output) (q₁ : IsolatedStrip input middle)
      (δ : ℝ), 0 < δ → δ < κ →
      ∀ (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ)
        (S : TrineHeightIsolatedPairSplice L R),
        L.directional_radius = δ → R.directional_radius = δ →
        ∃ Q₀ : ∀ i : Fin 3, Y →L[ℝ] StripW1p 0 (trineHeightGluingLocalPlanes L R S.planes i) 4,
          ∀ i : Fin 3,
            (stripJetOperator 0 (trineHeightGluingLocalPlanes L R S.planes i) 4
              (trineHeightGluingLocalCoefficients L R S.chart i)).comp (Q₀ i) =
                ContinuousLinearMap.id ℝ Y := by
  obtain ⟨κ, hκ, hMiddle⟩ :=
    exists_trineHeight_family_uniform_stationaryNeck_isInvertible ε hε hπ
  refine ⟨κ, hκ, fun D hH input middle output q₀ q₁ δ hδ hδκ L R S hL hR ↦ ?_⟩
  have hLeft : |-δ| ≤ L.directional_radius := by
    simpa only [hL, abs_neg, abs_of_nonneg hδ.le] using (le_rfl : δ ≤ δ)
  have hRight : |δ| ≤ R.directional_radius := by
    simpa only [hR, abs_of_nonneg hδ.le] using (le_rfl : δ ≤ δ)
  obtain ⟨_, QL, hQL⟩ := L.directional_inverse (-δ) hLeft
  obtain ⟨_, QR, hQR⟩ := R.directional_inverse δ hRight
  have hQM := hMiddle D hH middle S.chart S.center_mem S.centered S.normalized
    S.planes S.lower S.upper δ (by simpa only [abs_of_nonneg hδ.le] using hδκ)
  have hModels (i : Fin 3) :
      ∃ Q : Y →L[ℝ] StripW1p 0 (trineHeightGluingLocalPlanes L R S.planes i) 4,
        (stripJetOperator 0 (trineHeightGluingLocalPlanes L R S.planes i) 4
          (trineHeightGluingLocalCoefficients L R S.chart i)).comp Q = ContinuousLinearMap.id ℝ Y := by
    fin_cases i
    · exact ⟨QL, hQL⟩
    · exact ⟨_, hQM.self_comp_inverse⟩
    · exact ⟨QR, hQR⟩
  choose Q₀ hQ₀ using hModels
  exact ⟨Q₀, hQ₀⟩

/-- One interval chosen before the datum gives the original isolated
pair, its original-weight physical splice, and the exact three local
coefficients with bounded right inverses. No local inverse is supplied by
the caller, and no weight is decreased after the pair is selected. -/
theorem exists_trineHeight_family_uniform_isolatedPairLocalModels
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set Target, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t,p) w = triangleProductStructure p w)
      (δ : ℝ), 0 < δ → δ < κ →
      (∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary →
          Nonempty (TrineSpatialOffCenterRegularity u δ)) →
      ∀ (input middle output : HamiltonianChord D globalTrine globalEquators)
        (q₀ : IsolatedStrip middle output) (q₁ : IsolatedStrip input middle),
        ∃ (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ)
          (S : TrineHeightIsolatedPairSplice L R),
          L.directional_radius = δ ∧ R.directional_radius = δ ∧
          ∃ Q₀ : ∀ i : Fin 3, Y →L[ℝ] StripW1p 0 (trineHeightGluingLocalPlanes L R S.planes i) 4,
            ∀ i : Fin 3,
              (stripJetOperator 0 (trineHeightGluingLocalPlanes L R S.planes i) 4
                (trineHeightGluingLocalCoefficients L R S.chart i)).comp (Q₀ i) =
                  ContinuousLinearMap.id ℝ Y := by
  obtain ⟨κ₀, hκ₀, hPair⟩ :=
    exists_trineHeight_family_uniform_isolatedPairSplice_fixedWeight ε hε hπ
  obtain ⟨κ₁, hκ₁, hLocal⟩ := exists_trineHeight_family_uniform_threeLocalInverses ε hε hπ
  refine ⟨min κ₀ κ₁, lt_min hκ₀ hκ₁,
    fun D hH hRound δ hδ hδκ hReg input middle output q₀ q₁ ↦ ?_⟩
  obtain ⟨L, R, hL, hR, ⟨S⟩⟩ := hPair D hH hRound δ hδ
    (hδκ.trans_le (min_le_left _ _)) hReg input middle output q₀ q₁
  obtain ⟨Q₀, hQ₀⟩ := hLocal D hH input middle output q₀ q₁ δ hδ
    (hδκ.trans_le (min_le_right _ _)) L R S hL hR
  exact ⟨L, R, S, hL, hR, Q₀, hQ₀⟩

end JainFirst.Pairwise.TrineAmbient
