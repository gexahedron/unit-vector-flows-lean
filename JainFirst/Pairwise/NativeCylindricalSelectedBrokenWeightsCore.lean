module

public import JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeightsCuts
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReversePrescribedCentres
public import JainFirst.Floer.CompactControlledEmbeddedRetracts

/-!
# Original classes at every prescribed index-two cylindrical breaking

The geometric broken limit is the existing class-free strip predicate:
the actual two translated maps converge on compact closed windows, their
centers separate, and their original energies converge.  The index-two
extractor supplies an exhaustive chain, and the prescribed-center capture
theorem transfers its residual-mass control to these very two strips.

Growing physical cuts then prove the original relative-class sum.  The
argument on every subsequence gives the eventual identity for the entire
original sequence.  Neither selected profiles nor complementary small
mass nor a class-conservation premise is an input to the public result.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise.GraphTrace
open JainFirst.Unconditional.Gluing JainFirst.Unconditional.CrossBlock
open JainFirst.Unconditional.CrossBlock.Confined
open JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 195000
set_option synthInstance.maxSize 512

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))
local notation "ambient" D:max => cobordismFixedBoundary_fullAmbientInclusion D
local notation "LinearAmbient" D:max => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))

local instance selectedBrokenWeightsExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData (nativeForm D)} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ A r η)

/-- Extract physical class conservation for the same prescribed broken
pair from the actual index-two source sequence.  Residual local mass is
derived from the exhaustive profile selector and its center capture. -/
theorem exists_polygonClass_eq_add_subsequence_of_stripBrokenConverges
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    (hMass : ProfileBubbleMass D j₀ j₁ hRange₀ hRange₁ selection)
    {δ : ℝ} (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    {K : Set (Xₘ D)} (hCompact : IsCompact K)
    (hWindow : ∀ {input output : HamiltonianChord A L₀ L₁} (z : Strip A input output),
      range z.map ⊆ K)
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hFinite : Finite (HamiltonianChord A L₀ L₁))
    (hTrans : ∀ (g : HamiltonianChord A L₀ L₁) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = g.val chordStart → j₁ p₁ = g.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range)
    {input middle output : HamiltonianChord A L₀ L₁} (hEnds : input ≠ output)
    (w : ℕ → Strip A input output)
    (hTwo : ∀ n, levelIndex D j₀ j₁ hRange₀ hRange₁ selection (w n) = 2)
    (u : Strip A middle output) (v : Strip A input middle)
    (hu : u.Nonstationary) (hv : v.Nonstationary)
    (hBroken : StripBrokenConverges A w u v) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᶠ n in atTop, (w (σ n)).polygonClass = u.polygonClass + v.polygonClass := by
  classical
  have hEnergy (n : ℕ) : (w n).energy ≤ (w 0).energy :=
    (NativeCylindricalRigid.energy_eq_first_of_constant_index
      D j₀ j₁ hRange₀ hRange₁ selection hEI w hTwo n).le
  have he := cobordismFixedBoundary_fullAmbientInclusion_isometry D
  have he' := (ambient D).isImmersion
  have hDisc : IsDiscrete (L₀ ∩ L₁) :=
    (finite_inter_of_finite_chords hZero hFinite).isDiscrete
  obtain ⟨C, hC⟩ := exists_exhaustive_profiles_index_two D j₀ j₁ hRange₀ hRange₁ selection
    hEI hMass hReg hCompact hWindow hZero hL₀ hL₁ hC₀ hC₁ hFinite hTrans hEnds w hTwo
  obtain ⟨_, a, b, _, _, _, _, hGap, _, hWin, hSmall⟩ :=
    prescribed_broken_centres_captured_by_exhaustiveProfiles D j₀ j₁ hRange₀ hRange₁
      he he' hL₀ hL₁ hC₀ hC₁ hZero hDisc hCompact w (fun n ↦ hWindow (w n))
      hEnergy C hC u v hu hv hBroken
  have h₀ : output.val chordStart ∈ range j₀ := hRange₀.symm ▸ output.property.1
  have h₁ : output.val chordFinish ∈ range j₁ := hRange₁.symm ▸ output.property.2.1
  obtain ⟨x₀, _⟩ := h₀
  obtain ⟨x₁, _⟩ := h₁
  let : Nonempty N₀ := ⟨x₀⟩
  let : Nonempty N₁ := ⟨x₁⟩
  obtain ⟨retracts, _⟩ := exists_squareNeighborhoodRetracts_of_ambientEmbedding (ambient D) j₀ j₁
  have hR : Nonempty (SquareNeighborhoodRetracts (Xₘ D) (LinearAmbient D) L₀ L₁) := by
    rw [← hRange₀, ← hRange₁]
    exact ⟨retracts⟩
  obtain ⟨retracts'⟩ := hR
  let chords : Fin 3 → HamiltonianChord A L₀ L₁ := ![output, middle, input]
  let levels : ∀ i : Fin 2, Strip A (chords i.succ) (chords i.castSucc) :=
    Fin.cases u (Fin.cases v (fun i ↦ Fin.elim0 i))
  let center : Fin 2 → ℕ → ℝ := ![a, b]
  have hOrder : ∀ i j : Fin 2, i < j →
      Tendsto (fun n ↦ center j n - center i n) atTop atTop := by
    intro i j hij
    have hi : i = 0 := by apply Fin.ext; omega
    have hj : j = 1 := by apply Fin.ext; omega
    subst i
    subst j
    exact hGap
  have hBody : ∀ i R ε, 0 < ε → ∀ᶠ n in atTop,
      ∀ s ∈ Icc (-R) R, ∀ t : ChordInterval,
        dist ((w (C.subsequence n)).slice (s + center i n) t) ((levels i).slice s t) < ε := by
    intro i R ε hε
    fin_cases i
    · exact physical_body_close_of_shiftedCompactLimit (w ∘ C.subsequence) u a
        (fun T hT hTS ↦ (hWin T hT hTS).1) R ε hε
    · exact physical_body_close_of_shiftedCompactLimit (w ∘ C.subsequence) v b
        (fun T hT hTS ↦ (hWin T hT hTS).2) R ε hε
  have hSmall' : ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ i, R ≤ |s - center i n|) → (w (C.subsequence n)).longitudinalWindowMass s 2 < ε := by
    intro ε hε
    obtain ⟨R, hR, hS⟩ := hSmall ε hε
    refine ⟨R, hR, hS.mono ?_⟩
    intro n hn s hs
    exact hn s (hs 0) (hs 1)
  obtain ⟨τ, hτ, hClass⟩ := exists_prescribed_finite_class_subsequence he he' (hω D)
    hL₀ hL₁ hRange₀.symm hRange₁.symm hC₀ hC₁ hZero hDisc retracts' hCompact
    (w := w ∘ C.subsequence) (fun n ↦ hEnergy (C.subsequence n))
    (fun n ↦ hWindow (w (C.subsequence n))) chords rfl rfl levels center hOrder hBody hSmall'
  refine ⟨C.subsequence ∘ τ, C.strictMono.comp hτ, ?_⟩
  have hSum : (∑ i : Fin 2, (levels i).polygonClass) =
      u.polygonClass + v.polygonClass := by
    calc
      (∑ i : Fin 2, (levels i).polygonClass) =
          (levels 0).polygonClass + (levels 1).polygonClass :=
        Fin.sum_univ_two (fun i : Fin 2 ↦ (levels i).polygonClass)
      _ = u.polygonClass + v.polygonClass := rfl
  exact hClass.mono fun _ hn ↦ hn.trans hSum

/-- Every original full-index-two strip sufficiently far along a prescribed
geometric breaking has exactly the sum of those two original relative
classes.  The known geometric hypotheses are retained; all profile and
small-complement inputs are derived.  The geometric convergence predicate
contains no class-conservation assumption. -/
theorem eventually_polygonClass_eq_add_of_stripBrokenConverges
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    (hMass : ProfileBubbleMass D j₀ j₁ hRange₀ hRange₁ selection)
    {δ : ℝ} (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    {K : Set (Xₘ D)} (hCompact : IsCompact K)
    (hWindow : ∀ {input output : HamiltonianChord A L₀ L₁} (z : Strip A input output),
      range z.map ⊆ K)
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hFinite : Finite (HamiltonianChord A L₀ L₁))
    (hTrans : ∀ (g : HamiltonianChord A L₀ L₁) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = g.val chordStart → j₁ p₁ = g.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range)
    {input middle output : HamiltonianChord A L₀ L₁} (hEnds : input ≠ output)
    (w : ℕ → Strip A input output)
    (hTwo : ∀ n, levelIndex D j₀ j₁ hRange₀ hRange₁ selection (w n) = 2)
    (u : Strip A middle output) (v : Strip A input middle)
    (hu : u.Nonstationary) (hv : v.Nonstationary)
    (hBroken : StripBrokenConverges A w u v) :
    ∀ᶠ n in atTop, (w n).polygonClass = u.polygonClass + v.polygonClass := by
  by_contra hb
  obtain ⟨ν, hν, hBad⟩ := extraction_of_frequently_atTop (not_eventually.1 hb)
  have hBroken' : StripBrokenConverges A (w ∘ ν) u v := by
    obtain ⟨c, neck, hNeck, hWin, hEnergy⟩ := hBroken
    refine ⟨c ∘ ν, neck ∘ ν, hNeck.comp hν.tendsto_atTop, ?_, hEnergy.comp hν.tendsto_atTop⟩
    intro T hT hTS
    obtain ⟨hU, hV⟩ := hWin T hT hTS
    exact ⟨Metric.tendstoUniformlyOn_iff.2 (fun ε hε ↦ hν.tendsto_atTop.eventually
        (Metric.tendstoUniformlyOn_iff.1 hU ε hε)),
      Metric.tendstoUniformlyOn_iff.2 (fun ε hε ↦ hν.tendsto_atTop.eventually
        (Metric.tendstoUniformlyOn_iff.1 hV ε hε))⟩
  obtain ⟨σ, _, hClass⟩ := exists_polygonClass_eq_add_subsequence_of_stripBrokenConverges
    D j₀ j₁ hRange₀ hRange₁ selection hEI hMass hReg hCompact hWindow hZero
    hL₀ hL₁ hC₀ hC₁ hFinite hTrans hEnds (w ∘ ν) (fun n ↦ hTwo (ν n)) u v hu hv hBroken'
  obtain ⟨n, hn⟩ := hClass.exists
  exact hBad (σ n) hn

end JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights.exists_polygonClass_eq_add_subsequence_of_stripBrokenConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights.exists_polygonClass_eq_add_subsequence_of_stripBrokenConverges

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights.eventually_polygonClass_eq_add_of_stripBrokenConverges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights.eventually_polygonClass_eq_add_of_stripBrokenConverges
