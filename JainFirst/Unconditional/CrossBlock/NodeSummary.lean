module

public import JainFirst.Unconditional.CrossBlock.Exclusion
public import JainFirst.Unconditional.CrossBlock.Energy.FactorReductionFinal
public import JainFirst.Unconditional.CrossBlock.Compactness.MassClosed
public import JainFirst.Pairwise.MixedStageCobordismRelativeLabelledMaslov
public import JainFirst.Pairwise.MixedStageCobordismRelativeProductLagrangians

/-!
# Node summary of `cross-block-bubbles` on the literal product cylinder

An assembly of compiled theorems; no new mathematics. On the literal product supports
`cobordismFixedBoundaryLowerEmbedding hprofile P` and `cobordismFixedBoundaryUpperEmbedding hR Q` (the form of the
accepted `exists_mixedStageCobordismRelativeSelectedUniformSignedIndex_eq_disc`), the remaining inputs of the node
appear in one statement:

* the sections `C` carrying the actual tangent planes are constructed (`exists_mixedStageCobordismRelativeNativeSections`),
  the Lagrangian embeddings of the literal supports derived (`mixedStageCobordismRelativeLowerEmbedding_isLagrangian`,
  `mixedStageCobordismRelativeUpperEmbedding_isLagrangian`), and one carrier-wide selection of the original section
  families produced (`exists_selection_chainIndex_eq_maslov`);
* for that one selection, the energy–index identity `RelativeChainEnergyIndex` (`relativeChainEnergyIndex_of_factors'`)
  and the mass budget `ProfileBubbleMass` (`Confined.profileBubbleMass_literal_of_window`) hold; both of these hold
  for every selection, so they are applied to the same one;
* under regularity of all strips at one weight of the window (`AllStripsRegular`), energy concentration of an
  index-two sequence between distinct exterior chords is excluded (`not_concentrates`).

`crossBlock_exclusion_literal` is the statement with `input ≠ output`; `crossBlock_exclusion_literal_of_crossIncoming`
the same for exterior chords over the two literal incoming crossings of a test window of the same trace.
-/

@[expose] public noncomputable section

open Bundle CategoryTheory Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CrossBlock

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 195000
set_option linter.unusedSectionVars false

variable (D : Type) [Fintype D]
local notation "Pair" => UnitSphere × UnitSphere
local notation "PModel" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "TraceModel" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hPair" => (isSymplectic_sphereAreaForm.isNondegenerate.prod
  isSymplectic_sphereAreaForm.isNondegenerate)

local instance nodeSummaryExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ H₀ N₀ B₁ H₁ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

variable {R : ℝ} (hR : 0 < R) [hRsmall : Fact (R < 1 / 8)]
  {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
  (P : SmoothEmbedding I₀ ((PModel).prod (sphereProductModel D)) ∞ N₀ (Pair × (D → UnitSphere)))
  (Q : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere))

local instance nodeSummaryTraceChartedSpace : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance nodeSummaryTraceManifold : IsManifold TraceModel ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- **Exclude bubbles in actual cross-block strips: the node `cross-block-bubbles` with its exact remaining
inputs**, on the literal product cylinder with lower support `cobordismFixedBoundaryLowerEmbedding hprofile P` and
upper support `cobordismFixedBoundaryUpperEmbedding hR Q`.

There are `r ≥ η > 0` and one carrier-wide selection of the original section families of all actual strips for
which the energy–index identity of matched chains (`RelativeChainEnergyIndex`) and the `+2π` mass budget
(`ProfileBubbleMass`) hold, and such that, if all actual strips are regular at one weight `δ` of the window
(`AllStripsRegular`), the energy of no sequence of actual full-index-two strips between distinct exterior chords
concentrates at a source point of the closed strip (`¬ Concentrates`): no nonconstant disc or sphere bubble forms,
on the boundary or in the interior. The sections carrying the actual tangent planes, the Lagrangian embeddings of the
two literal supports and the selection are constructed in the proof; they are not hypotheses.

Hypotheses and the blueprint nodes that are to supply them:

* `hR`, `Fact (R < 1/8)`, `hprofile`, `P`, `Q`, `A`: the data of the accepted fixed-cylinder theorems
  (`exists_mixedStageCobordismRelativeSelectedUniformSignedIndex_eq_disc`).
* `hZero` (zero Hamiltonian), `hClosed₀`, `hClosed₁` (closed factor ranges), `hLag₀`, `hLag₁` (Lagrangian factor
  maps), `hQne` (nonempty remaining factor brane), `hFinite` (finitely many chords), `hTrans` (chords transverse at
  their points): the accepted fixed-cylinder hypotheses, verbatim in the form of
  `exists_mixedStageCobordismRelativeSelectedUniformSignedIndex_eq_disc`; to be supplied by
  `cylindrical-test-curves--actual-brane-attachment` (identification of the labels with the actual branes: `hZero`,
  closed ranges, Lagrangian maps, `hQne`), `cylindrical-test-curves--whole-cylindrical-chords-finite` (`hFinite`)
  and `cylindrical-test-curves--all-strip-fredholm` (`hTrans`).
* `hFactorP : LowerFactorMaslovArea D P hLag₀`, `hFactorQ : RestFactorMaslovArea D Q hLag₁` (relative area `= π ×`
  Maslov number on the two factor branes): `degree-energy-bound--vertex-maslov-degree`,
  `degree-energy-bound--stage-maslov-degree` and `degree-energy-bound--compact-stage-class-area`, after the
  attachment of the literal factors to the stage branes.
* `hPeriodP`, `hPeriodQ` (`FactorEvenPeriods` of `range P`, `range Q`: disc areas in `2πℤ`):
  `degree-energy-bound--compact-stage-class-area`, after the attachment.
* `hCompact`, `hWindow` (one compact region `K` of the cylinder containing the images of all actual strips):
  `cylindrical-window`.
* `AllStripsRegular` (premise inside the conclusion, the regularity input at one weight `δ` of the window):
  `cylindrical-test-curves--all-strip-regularity`.

The bridge from gradient blow-up of a sequence of strips to `Concentrates` of a subsequence or translate is the
compactness step of the consumer of this node; it is not part of this statement. -/
theorem crossBlock_exclusion_literal {A : StripData (nativeForm D)}
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hClosed₀ : IsClosed (range P)) (hClosed₁ : IsClosed (range Q))
    (hLag₀ : ((hPair).prod (sphereProductForm_isSymplectic D).isNondegenerate).IsLagrangianMap I₀
      (P : N₀ → Pair × (D → UnitSphere)))
    (hLag₁ : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianMap I₁
      (Q : N₁ → (D → UnitSphere)))
    (hQne : (range Q).Nonempty)
    (hFinite : Finite (HamiltonianChord A (cobordismFixedBoundaryLower profile (range P))
      (cobordismFixedBoundaryUpper hR (range Q))))
    (hTrans : ∀ (g : HamiltonianChord A (cobordismFixedBoundaryLower profile (range P))
        (cobordismFixedBoundaryUpper hR (range Q)))
      (x₀ : ℝ × N₀) (x₁ : cylindricalTrace hR × N₁),
      cobordismFixedBoundaryLowerEmbedding hprofile P x₀ = g.val chordStart →
      cobordismFixedBoundaryUpperEmbedding hR Q x₁ = g.val chordStart →
      IsCompl (mfderiv (𝓘(ℝ).prod I₀) (Iₘ D) (cobordismFixedBoundaryLowerEmbedding hprofile P) x₀).range
        (mfderiv ((TraceModel).prod I₁) (Iₘ D) (cobordismFixedBoundaryUpperEmbedding hR Q) x₁).range)
    (hFactorP : LowerFactorMaslovArea D P hLag₀) (hFactorQ : RestFactorMaslovArea D Q hLag₁)
    (hPeriodP : FactorEvenPeriods ((PModel).prod (sphereProductModel D))
      ((sphereAreaForm.prod sphereAreaForm).prod (sphereProductForm D)) (range P))
    (hPeriodQ : FactorEvenPeriods (sphereProductModel D) (sphereProductForm D) (range Q))
    {K : Set (Xₘ D)} (hCompact : IsCompact K)
    (hWindow : ∀ {input output : HamiltonianChord A (cobordismFixedBoundaryLower profile (range P))
      (cobordismFixedBoundaryUpper hR (range Q))} (v : Strip A input output), range v.map ⊆ K) :
    ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), η ≤ r ∧
      ∃ selection : MixedStageCobordismRelativeUniformFamilySelection D
          (cobordismFixedBoundaryLowerEmbedding hprofile P) (cobordismFixedBoundaryUpperEmbedding hR Q)
          (cobordismFixedBoundaryLowerEmbedding_range hprofile P)
          (cobordismFixedBoundaryUpperEmbedding_range hR Q) A r η,
        RelativeChainEnergyIndex D
          (cobordismFixedBoundaryLowerEmbedding hprofile P) (cobordismFixedBoundaryUpperEmbedding hR Q)
          (cobordismFixedBoundaryLowerEmbedding_range hprofile P)
          (cobordismFixedBoundaryUpperEmbedding_range hR Q) selection ∧
        ProfileBubbleMass D
          (cobordismFixedBoundaryLowerEmbedding hprofile P) (cobordismFixedBoundaryUpperEmbedding hR Q)
          (cobordismFixedBoundaryLowerEmbedding_range hprofile P)
          (cobordismFixedBoundaryUpperEmbedding_range hR Q) selection ∧
        ∀ δ : ℝ, AllStripsRegular D
            (cobordismFixedBoundaryLowerEmbedding hprofile P) (cobordismFixedBoundaryUpperEmbedding hR Q)
            (cobordismFixedBoundaryLowerEmbedding_range hprofile P)
            (cobordismFixedBoundaryUpperEmbedding_range hR Q) selection δ →
          ∀ {input output : HamiltonianChord A (cobordismFixedBoundaryLower profile (range P))
              (cobordismFixedBoundaryUpper hR (range Q))},
            input ≠ output → ∀ u : ℕ → Strip A input output,
              (∀ n, levelIndex D
                (cobordismFixedBoundaryLowerEmbedding hprofile P) (cobordismFixedBoundaryUpperEmbedding hR Q)
                (cobordismFixedBoundaryLowerEmbedding_range hprofile P)
                (cobordismFixedBoundaryUpperEmbedding_range hR Q) selection (u n) = 2) →
              ¬ Concentrates D u := by
  obtain ⟨C, hC₀, hC₁⟩ :=
    exists_mixedStageCobordismRelativeNativeSections D hR hprofile P Q hClosed₀ hClosed₁ hLag₀ hLag₁
  have hL₀ := mixedStageCobordismRelativeLowerEmbedding_isLagrangian D hprofile P hLag₀
  have hL₁ := mixedStageCobordismRelativeUpperEmbedding_isLagrangian D hR Q hLag₁
  obtain ⟨r, hr, η, hη, hηr, selection, -, -, -⟩ := exists_selection_chainIndex_eq_maslov D
    (cobordismFixedBoundaryLowerEmbedding hprofile P) (cobordismFixedBoundaryUpperEmbedding hR Q) hR profile
    (range P) (range Q) (cobordismFixedBoundaryLowerEmbedding_range hprofile P)
    (cobordismFixedBoundaryUpperEmbedding_range hR Q) C hC₀ hC₁ hZero hL₀ hL₁ hFinite hTrans
  have hEI : RelativeChainEnergyIndex D
      (cobordismFixedBoundaryLowerEmbedding hprofile P) (cobordismFixedBoundaryUpperEmbedding hR Q)
      (cobordismFixedBoundaryLowerEmbedding_range hprofile P)
      (cobordismFixedBoundaryUpperEmbedding_range hR Q) selection :=
    relativeChainEnergyIndex_of_factors' D
      (cobordismFixedBoundaryLowerEmbedding hprofile P) (cobordismFixedBoundaryUpperEmbedding hR Q)
      hR hRsmall.out hprofile P hClosed₀ hLag₀ Q hClosed₁ hLag₁ hQne
      (cobordismFixedBoundaryLowerEmbedding_range hprofile P) (cobordismFixedBoundaryUpperEmbedding_range hR Q)
      C hC₀ hC₁ hZero hL₀ hL₁ hTrans hFactorP hFactorQ selection
  have hMass : ProfileBubbleMass D
      (cobordismFixedBoundaryLowerEmbedding hprofile P) (cobordismFixedBoundaryUpperEmbedding hR Q)
      (cobordismFixedBoundaryLowerEmbedding_range hprofile P)
      (cobordismFixedBoundaryUpperEmbedding_range hR Q) selection :=
    Confined.profileBubbleMass_literal_of_window D hR hprofile P Q selection hEI hCompact hWindow
      hZero hClosed₀ hClosed₁ hLag₀ hLag₁ hFinite hTrans hPeriodP hPeriodQ
  refine ⟨r, hr, η, hη, hηr, selection, hEI, hMass, ?_⟩
  intro δ hReg input output hEnds u hTwo
  exact not_concentrates D
    (cobordismFixedBoundaryLowerEmbedding hprofile P) (cobordismFixedBoundaryUpperEmbedding hR Q)
    (cobordismFixedBoundaryLowerEmbedding_range hprofile P) (cobordismFixedBoundaryUpperEmbedding_range hR Q)
    selection hEI hMass hReg hEnds u hTwo

/-- **The node summary at the two literal incoming crossings.** `crossBlock_exclusion_literal` with the exterior
chords over the two literal incoming crossing points of a test window `T` of the same cylindrical trace
(`CrossIncomingEnds T input output`, which implies `input ≠ output`) in place of `input ≠ output`. Hypotheses and
their sources as in `crossBlock_exclusion_literal`. -/
theorem crossBlock_exclusion_literal_of_crossIncoming (T : NativeCylindricalTestWindow hR)
    {A : StripData (nativeForm D)}
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hClosed₀ : IsClosed (range P)) (hClosed₁ : IsClosed (range Q))
    (hLag₀ : ((hPair).prod (sphereProductForm_isSymplectic D).isNondegenerate).IsLagrangianMap I₀
      (P : N₀ → Pair × (D → UnitSphere)))
    (hLag₁ : (sphereProductForm_isSymplectic D).isNondegenerate.IsLagrangianMap I₁
      (Q : N₁ → (D → UnitSphere)))
    (hQne : (range Q).Nonempty)
    (hFinite : Finite (HamiltonianChord A (cobordismFixedBoundaryLower profile (range P))
      (cobordismFixedBoundaryUpper hR (range Q))))
    (hTrans : ∀ (g : HamiltonianChord A (cobordismFixedBoundaryLower profile (range P))
        (cobordismFixedBoundaryUpper hR (range Q)))
      (x₀ : ℝ × N₀) (x₁ : cylindricalTrace hR × N₁),
      cobordismFixedBoundaryLowerEmbedding hprofile P x₀ = g.val chordStart →
      cobordismFixedBoundaryUpperEmbedding hR Q x₁ = g.val chordStart →
      IsCompl (mfderiv (𝓘(ℝ).prod I₀) (Iₘ D) (cobordismFixedBoundaryLowerEmbedding hprofile P) x₀).range
        (mfderiv ((TraceModel).prod I₁) (Iₘ D) (cobordismFixedBoundaryUpperEmbedding hR Q) x₁).range)
    (hFactorP : LowerFactorMaslovArea D P hLag₀) (hFactorQ : RestFactorMaslovArea D Q hLag₁)
    (hPeriodP : FactorEvenPeriods ((PModel).prod (sphereProductModel D))
      ((sphereAreaForm.prod sphereAreaForm).prod (sphereProductForm D)) (range P))
    (hPeriodQ : FactorEvenPeriods (sphereProductModel D) (sphereProductForm D) (range Q))
    {K : Set (Xₘ D)} (hCompact : IsCompact K)
    (hWindow : ∀ {input output : HamiltonianChord A (cobordismFixedBoundaryLower profile (range P))
      (cobordismFixedBoundaryUpper hR (range Q))} (v : Strip A input output), range v.map ⊆ K) :
    ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), η ≤ r ∧
      ∃ selection : MixedStageCobordismRelativeUniformFamilySelection D
          (cobordismFixedBoundaryLowerEmbedding hprofile P) (cobordismFixedBoundaryUpperEmbedding hR Q)
          (cobordismFixedBoundaryLowerEmbedding_range hprofile P)
          (cobordismFixedBoundaryUpperEmbedding_range hR Q) A r η,
        RelativeChainEnergyIndex D
          (cobordismFixedBoundaryLowerEmbedding hprofile P) (cobordismFixedBoundaryUpperEmbedding hR Q)
          (cobordismFixedBoundaryLowerEmbedding_range hprofile P)
          (cobordismFixedBoundaryUpperEmbedding_range hR Q) selection ∧
        ProfileBubbleMass D
          (cobordismFixedBoundaryLowerEmbedding hprofile P) (cobordismFixedBoundaryUpperEmbedding hR Q)
          (cobordismFixedBoundaryLowerEmbedding_range hprofile P)
          (cobordismFixedBoundaryUpperEmbedding_range hR Q) selection ∧
        ∀ δ : ℝ, AllStripsRegular D
            (cobordismFixedBoundaryLowerEmbedding hprofile P) (cobordismFixedBoundaryUpperEmbedding hR Q)
            (cobordismFixedBoundaryLowerEmbedding_range hprofile P)
            (cobordismFixedBoundaryUpperEmbedding_range hR Q) selection δ →
          ∀ {input output : HamiltonianChord A (cobordismFixedBoundaryLower profile (range P))
              (cobordismFixedBoundaryUpper hR (range Q))},
            CrossIncomingEnds T input output → ∀ u : ℕ → Strip A input output,
              (∀ n, levelIndex D
                (cobordismFixedBoundaryLowerEmbedding hprofile P) (cobordismFixedBoundaryUpperEmbedding hR Q)
                (cobordismFixedBoundaryLowerEmbedding_range hprofile P)
                (cobordismFixedBoundaryUpperEmbedding_range hR Q) selection (u n) = 2) →
              ¬ Concentrates D u := by
  obtain ⟨r, hr, η, hη, hηr, selection, hEI, hMass, hExcl⟩ := crossBlock_exclusion_literal D hR hprofile P Q
    hZero hClosed₀ hClosed₁ hLag₀ hLag₁ hQne hFinite hTrans hFactorP hFactorQ hPeriodP hPeriodQ hCompact hWindow
  exact ⟨r, hr, η, hη, hηr, selection, hEI, hMass,
    fun δ hReg _ _ hCross u hTwo ↦ hExcl δ hReg hCross.ne u hTwo⟩

end JainFirst.Unconditional.CrossBlock
