module

public import JainFirst.Unconditional.CrossBlock.Energy.ChainIndex
import all JainFirst.Pairwise.CobordismFixedBoundaryNativeTube

/-!
# One selection carrying the pair readout and the chain index identity

`exists_mixedStageCobordismRelativeUniformSignedIndex_eq_disc` constructs one carrier-wide selection of the
original physical section families and proves the same-ended signed readout for it. The readout proof uses
only the fields of the selected families, so it holds for every selection
(`uniformPairReadout_of_selection`). Together with `chainIndex_eq_maslov`, which also holds for every
selection, one selection carries both, and `RelativeChainEnergyIndex` for it is reduced to the energy
identity of the closed source-minus-chain class (`exists_selection_chainIndex_eq_maslov`).
-/

@[expose] public noncomputable section

open Bundle CategoryTheory Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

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
local notation "side" b:max => (ite (b = true) chordFinish chordStart)
local notation "mid" => stripTransportMidpoint
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))

local instance selectionExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {R : ℝ} (hR : 0 < R) (profile : ℝ → ℝ)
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
/-- The same-ended signed readout of `exists_mixedStageCobordismRelativeUniformSignedIndex_eq_disc` holds
for every selection of the original section families (same proof). -/
theorem uniformPairReadout_of_selection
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
    (w z : Strip A input output) :
    let hw₀ : ∀ s, w.map (s,chordStart) ∈ range j₀ :=
      fun s ↦ mixedStageCobordismRelative_mem_range_of_eq (j₀ : N₀ → (Xₘ D)) hj₀ (w.atLower s)
    let hw₁ : ∀ s, w.map (s,chordFinish) ∈ range j₁ :=
      fun s ↦ mixedStageCobordismRelative_mem_range_of_eq (j₁ : N₁ → (Xₘ D)) hj₁ (w.atUpper s)
    let hz₀ : ∀ s, z.map (s,chordStart) ∈ range j₀ :=
      fun s ↦ mixedStageCobordismRelative_mem_range_of_eq (j₀ : N₀ → (Xₘ D)) hj₀ (z.atLower s)
    let hz₁ : ∀ s, z.map (s,chordFinish) ∈ range j₁ :=
      fun s ↦ mixedStageCobordismRelative_mem_range_of_eq (j₁ : N₁ → (Xₘ D)) hj₁ (z.atUpper s)
    MixedStageCobordismRelativeUniformPairReadout D j₀ j₁ hR profile P rest C w z hw₀ hw₁ hz₀ hz₁
      (selection w) (selection z) := by
  intro hw₀ hw₁ hz₀ hz₁
  let g (b : Bool) := if b then input else output
  have hMid (b : Bool) : w.map (side b,mid) = (g b).val chordStart := by
    cases b
    · exact (w.atOutput mid).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero output mid)
    · exact (w.atInput mid).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero input mid)
  have hp (b : Bool) : ∃ p, j₀ p = (g b).val chordStart :=
    Set.mem_range.mp (mixedStageCobordismRelative_mem_range_of_eq (j₀ : N₀ → (Xₘ D)) hj₀ (g b).property.1)
  have hq (b : Bool) : ∃ q, j₁ q = (g b).val chordStart := by
    obtain ⟨q,hq⟩ := Set.mem_range.mp
      (mixedStageCobordismRelative_mem_range_of_eq (j₁ : N₁ → (Xₘ D)) hj₁ (g b).property.2.1)
    exact ⟨q,hq.trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero (g b) chordFinish)⟩
  choose a₀ ha₀ using hp
  choose a₁ ha₁ using hq
  have hGap (b : Bool) :
      Disjoint (mfderiv I₀ (Iₘ D) j₀ (a₀ b)).range (mfderiv I₁ (Iₘ D) j₁ (a₁ b)).range :=
    (hTrans (g b) (a₀ b) (a₁ b) (ha₀ b) (ha₁ b)).disjoint
  let U := selection w
  let V := selection z
  have hSigned := mixedStageCobordismRelativeActualZeroWeightDifference_eq_disc
    D j₀ j₁ hR profile P rest hj₀ hj₁ C hC₀ hC₁ w z U.frame V.frame hw₀ hw₁ hz₀ hz₁ U.reference V.reference
    U.profile V.profile hZero (hω D).isNondegenerate hL₀ hL₁ a₀ a₁
    (fun b ↦ (ha₀ b).trans (hMid b).symm) (fun b ↦ (ha₁ b).trans (hMid b).symm) hGap
  exact mixedStageCobordismRelativeUniformPairReadout_of_reference
    D j₀ j₁ hR profile P rest C w z hw₀ hw₁ hz₀ hz₁ U V hSigned

include hC₀ hC₁ in
/-- **One selection carrying the pair readout and the chain index identity.** Under the hypotheses of
`exists_mixedStageCobordismRelativeUniformSignedIndex_eq_disc` there is one carrier-wide selection of the
original section families with the same-ended signed readout, the chain index identity, and
`RelativeChainEnergyIndex` as soon as the energy identity of the closed source-minus-chain class holds. -/
theorem exists_selection_chainIndex_eq_maslov
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hFinite : Finite (HamiltonianChord A (cobordismFixedBoundaryLower profile P)
      (cobordismFixedBoundaryUpper hR rest)))
    (hTrans : ∀ (g : HamiltonianChord A (cobordismFixedBoundaryLower profile P)
        (cobordismFixedBoundaryUpper hR rest)) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = g.val chordStart → j₁ p₁ = g.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range) :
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
      ((∀ {input output : HamiltonianChord A (cobordismFixedBoundaryLower profile P)
          (cobordismFixedBoundaryUpper hR rest)} (u : Strip A input output)
        (c : MatchedChain A (cobordismFixedBoundaryLower profile P) (cobordismFixedBoundaryUpper hR rest)
          input output),
        u.energy - c.energy = Real.pi * (C.maslov (closedChainClass u c) : ℝ)) →
        RelativeChainEnergyIndex D j₀ j₁ hj₀ hj₁ selection) := by
  obtain ⟨r, hr, η, hη, hηr, hFamilies⟩ := exists_mixedStageCobordismRelativeUniformLabelSections D j₀ j₁
    hj₀ hj₁ hL₀ hL₁ hZero hFinite hTrans
  let selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hj₀ hj₁ A r η :=
    fun {_ _} w ↦ Classical.choice (hFamilies w)
  have hIndex := fun {input output : HamiltonianChord A (cobordismFixedBoundaryLower profile P)
      (cobordismFixedBoundaryUpper hR rest)} (u : Strip A input output)
    (c : MatchedChain A (cobordismFixedBoundaryLower profile P) (cobordismFixedBoundaryUpper hR rest)
      input output) ↦
    chainIndex_eq_maslov D j₀ j₁ hR profile P rest hj₀ hj₁ C hC₀ hC₁ hZero hL₀ hL₁ hTrans selection u c
  exact ⟨r, hr, η, hη, hηr, selection,
    fun u v ↦ uniformPairReadout_of_selection D j₀ j₁ hR profile P rest hj₀ hj₁ C hC₀ hC₁ hZero hL₀ hL₁
      hTrans selection u v,
    hIndex,
    fun hEnergy ↦ relativeChainEnergyIndex_of_chainEnergy D j₀ j₁ hR profile P rest hj₀ hj₁ C selection
      hIndex hEnergy⟩

end JainFirst.Unconditional.CrossBlock
