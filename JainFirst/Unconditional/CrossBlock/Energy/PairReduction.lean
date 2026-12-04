module

public import JainFirst.Unconditional.CrossBlock.Energy.PairArea
public import JainFirst.Unconditional.CrossBlock.Energy.Selection
public import JainFirst.Floer.HamiltonianStationaryClassCore
public import JainFirst.Native.StationaryStripNeighborhood

/-!
# Reduction of the energy–index identity of matched chains to monotonicity of the pair

`PairMonotone`: on every closed labelled class of the pair `(L₀, L₁)` of the fixed cylinder, the actual area
(`pairArea`) is `π` times the full native determinant Maslov number (`C.maslov`). It is a statement about the
pair only; no strip, chain, index or energy occurs in it. It is not proved here.

From it, the energy readback (`chainEnergy_sub_eq_pairArea`) and the index identity (`chainIndex_eq_maslov`), both
for the same closed source-minus-chain class, give the conclusion of the action
`cross-block-bubbles--relative-chain-energy-index` for every selection
(`relativeChainEnergyIndex_of_pairMonotone`), and for the selection constructed by
`exists_mixedStageCobordismRelativeUniformLabelSections` together with its pair readout
(`exists_selection_relativeChainEnergyIndex_of_pairMonotone`).
-/

@[expose] public noncomputable section

open Bundle CategoryTheory Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CrossBlock

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Native.StripAnalysis JainFirst.Pairwise
open JainFirst.Pairwise.GraphTrace

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 195000
set_option linter.unusedSectionVars false

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))

local instance pairReductionExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))

section General

variable {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  (C : MixedStageCobordismRelativeSections D (stripLabels L₀ L₁))

/-- **Monotonicity of the pair on closed classes**: on every closed labelled class of `(L₀, L₁)` the actual
area is `π` times the full native determinant Maslov number. A statement about the pair only. It is intended for,
and only used with, a section datum `C` carrying the actual tangent planes of the two supports (the hypotheses
`hC₀`, `hC₁` of the reduction theorems below); for an arbitrary `C` it can be false. -/
def PairMonotone (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁) : Prop :=
  ∀ k : (PolygonClass.boundary (X := TopCat.of (Xₘ D)) (stripLabels L₀ L₁)).ker,
    pairArea D j₀ j₁ hRange₀ hRange₁ hL₀ hL₁ k.val = Real.pi * (C.maslov k : ℝ)

/-- Monotonicity of the pair gives the energy identity of every closed source-minus-chain class. -/
theorem chainEnergy_eq_pi_maslov_of_pairMonotone {A : StripData (nativeForm D)}
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hTrans : ∀ (g : HamiltonianChord A L₀ L₁) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = g.val chordStart → j₁ p₁ = g.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range)
    (hMono : PairMonotone D j₀ j₁ hRange₀ hRange₁ C hL₀ hL₁)
    {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
    (c : MatchedChain A L₀ L₁ input output) :
    u.energy - c.energy = Real.pi * (C.maslov (closedChainClass u c) : ℝ) := by
  rw [chainEnergy_sub_eq_pairArea D j₀ j₁ hRange₀ hRange₁ hZero hL₀ hL₁ hTrans u c]
  exact hMono (closedChainClass u c)

end General

section Cylinder

variable {R : ℝ} (hR : 0 < R) (profile : ℝ → ℝ)
  (P : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))) (rest : Set (D → UnitSphere))
  (hj₀ : range j₀ = (cobordismFixedBoundaryLower profile P))
  (hj₁ : range j₁ = (cobordismFixedBoundaryUpper hR rest))
  (C : MixedStageCobordismRelativeSections D
    (stripLabels (cobordismFixedBoundaryLower profile P) (cobordismFixedBoundaryUpper hR rest)))
  (hC₀ : ∀ x (hx : j₀ x ∈ (cobordismFixedBoundaryLower profile P)),
    C.plane false ⟨j₀ x, hx⟩ = mixedStageCobordismRelativeEmbeddedTangent D j₀ x)
  (hC₁ : ∀ x (hx : j₁ x ∈ (cobordismFixedBoundaryUpper hR rest)),
    C.plane true ⟨j₁ x, hx⟩ = mixedStageCobordismRelativeEmbeddedTangent D j₁ x)
  {A : StripData (nativeForm D)}

include hC₀ hC₁ in
/-- **Reduction of the action to monotonicity of the pair.** Under the hypotheses of the accepted fixed-cylinder
theorems (zero Hamiltonian, Lagrangian embeddings, transverse chords) and monotonicity of the pair on closed
classes, the energy–index identity of matched chains holds for every selection of the original section
families. -/
theorem relativeChainEnergyIndex_of_pairMonotone
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hTrans : ∀ (g : HamiltonianChord A (cobordismFixedBoundaryLower profile P)
        (cobordismFixedBoundaryUpper hR rest)) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = g.val chordStart → j₁ p₁ = g.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range)
    (hMono : PairMonotone D j₀ j₁ hj₀ hj₁ C hL₀ hL₁)
    {r η : ℝ} (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hj₀ hj₁ A r η) :
    RelativeChainEnergyIndex D j₀ j₁ hj₀ hj₁ selection :=
  relativeChainEnergyIndex_of_chainEnergy D j₀ j₁ hR profile P rest hj₀ hj₁ C selection
    (fun u c ↦ chainIndex_eq_maslov D j₀ j₁ hR profile P rest hj₀ hj₁ C hC₀ hC₁ hZero hL₀ hL₁ hTrans
      selection u c)
    (fun u c ↦ chainEnergy_eq_pi_maslov_of_pairMonotone D j₀ j₁ hj₀ hj₁ C hZero hL₀ hL₁ hTrans hMono
      u c)

include hC₀ hC₁ in
/-- **One selection carrying the pair readout, the chain index identity and, under monotonicity of the pair,
the energy–index identity of matched chains** (`exists_selection_chainIndex_eq_maslov` with the energy
statement discharged by `chainEnergy_eq_pi_maslov_of_pairMonotone`). -/
theorem exists_selection_relativeChainEnergyIndex_of_pairMonotone
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hFinite : Finite (HamiltonianChord A (cobordismFixedBoundaryLower profile P)
      (cobordismFixedBoundaryUpper hR rest)))
    (hTrans : ∀ (g : HamiltonianChord A (cobordismFixedBoundaryLower profile P)
        (cobordismFixedBoundaryUpper hR rest)) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = g.val chordStart → j₁ p₁ = g.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range)
    (hMono : PairMonotone D j₀ j₁ hj₀ hj₁ C hL₀ hL₁) :
    ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), η ≤ r ∧
      ∃ selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hj₀ hj₁ A r η,
      (∀ {input output : HamiltonianChord A (cobordismFixedBoundaryLower profile P)
          (cobordismFixedBoundaryUpper hR rest)} (u v : Strip A input output),
        let hu₀ : ∀ s, u.map (s,chordStart) ∈ range j₀ :=
          fun s ↦ mixedStageCobordismRelative_mem_range_of_eq (j₀ : N₀ → (Xₘ D)) hj₀ (u.atLower s)
        let hu₁ : ∀ s, u.map (s,chordFinish) ∈ range j₁ :=
          fun s ↦ mixedStageCobordismRelative_mem_range_of_eq (j₁ : N₁ → (Xₘ D)) hj₁ (u.atUpper s)
        let hv₀ : ∀ s, v.map (s,chordStart) ∈ range j₀ :=
          fun s ↦ mixedStageCobordismRelative_mem_range_of_eq (j₀ : N₀ → (Xₘ D)) hj₀ (v.atLower s)
        let hv₁ : ∀ s, v.map (s,chordFinish) ∈ range j₁ :=
          fun s ↦ mixedStageCobordismRelative_mem_range_of_eq (j₁ : N₁ → (Xₘ D)) hj₁ (v.atUpper s)
        MixedStageCobordismRelativeUniformPairReadout D j₀ j₁ hR profile P rest C u v hu₀ hu₁ hv₀ hv₁
          (selection u) (selection v)) ∧
      (∀ {input output : HamiltonianChord A (cobordismFixedBoundaryLower profile P)
          (cobordismFixedBoundaryUpper hR rest)} (u : Strip A input output)
        (c : MatchedChain A (cobordismFixedBoundaryLower profile P) (cobordismFixedBoundaryUpper hR rest)
          input output),
        levelIndex D j₀ j₁ hj₀ hj₁ selection u - chainIndex D j₀ j₁ hj₀ hj₁ selection c =
          C.maslov (closedChainClass u c)) ∧
      RelativeChainEnergyIndex D j₀ j₁ hj₀ hj₁ selection := by
  obtain ⟨r, hr, η, hη, hηr, selection, hReadout, hIndex, hReduce⟩ :=
    exists_selection_chainIndex_eq_maslov D j₀ j₁ hR profile P rest hj₀ hj₁ C hC₀ hC₁ hZero hL₀ hL₁
      hFinite hTrans
  exact ⟨r, hr, η, hη, hηr, selection, hReadout, hIndex,
    hReduce fun u c ↦ chainEnergy_eq_pi_maslov_of_pairMonotone D j₀ j₁ hj₀ hj₁ C hZero hL₀ hL₁ hTrans
      hMono u c⟩

/-! ### Stationary strips -/

/-- A stationary actual strip has zero labelled class (`stationaryStrip_polygonClass_zero`). -/
theorem polygonClass_eq_zero_of_stationary
    {input output : HamiltonianChord A (cobordismFixedBoundaryLower profile P)
      (cobordismFixedBoundaryUpper hR rest)}
    (u : Strip A input output) (hu : ¬ u.Nonstationary) : u.polygonClass = 0 :=
  stationaryStrip_polygonClass_zero u (NativeInterface.V2.stationaryStrip_of_not_nonstationary A u hu)

include hC₀ hC₁ in
/-- **A stationary actual strip has full index zero**, for every selection: its class is zero, and the index
identity along the two-level chain `(u, u)` gives `levelIndex u - 2 levelIndex u = 0`. -/
theorem levelIndex_eq_zero_of_stationary
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hTrans : ∀ (g : HamiltonianChord A (cobordismFixedBoundaryLower profile P)
        (cobordismFixedBoundaryUpper hR rest)) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = g.val chordStart → j₁ p₁ = g.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range)
    {r η : ℝ} (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hj₀ hj₁ A r η)
    {input output : HamiltonianChord A (cobordismFixedBoundaryLower profile P)
      (cobordismFixedBoundaryUpper hR rest)}
    (u : Strip A input output) (hu : ¬ u.Nonstationary) :
    levelIndex D j₀ j₁ hj₀ hj₁ selection u = 0 := by
  obtain rfl : input = output := Native.Gluing.stationary_strip_endpoints A hZero u hu
  let c : MatchedChain A (cobordismFixedBoundaryLower profile P) (cobordismFixedBoundaryUpper hR rest)
      input input :=
    { length := 1
      inputs := fun _ ↦ input
      outputs := fun _ ↦ input
      level := fun _ ↦ u
      matched := fun _ ↦ rfl
      output_eq := rfl
      input_eq := rfl }
  have h := chainIndex_eq_maslov D j₀ j₁ hR profile P rest hj₀ hj₁ C hC₀ hC₁ hZero hL₀ hL₁ hTrans
    selection u c
  have hclass : closedChainClass u c = 0 := by
    apply Subtype.ext
    change u.polygonClass - ∑ _i : Fin 2, u.polygonClass = 0
    rw [polygonClass_eq_zero_of_stationary D hR profile P rest u hu]
    simp
  rw [hclass, map_zero] at h
  have hc : chainIndex D j₀ j₁ hj₀ hj₁ selection c = 2 * levelIndex D j₀ j₁ hj₀ hj₁ selection u := by
    change ∑ _i : Fin 2, levelIndex D j₀ j₁ hj₀ hj₁ selection u = _
    rw [Fin.sum_univ_two]
    ring
  rw [hc] at h
  linarith

end Cylinder

end JainFirst.Unconditional.CrossBlock
