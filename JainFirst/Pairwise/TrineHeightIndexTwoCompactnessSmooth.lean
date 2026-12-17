module

public import JainFirst.Pairwise.TrineHeightIndexTwoProfiles
public import JainFirst.Pairwise.TrineHeightBrokenBoundaryFinite
public import JainFirst.Pairwise.TrineHeightProfileSmoothConvergence
public import JainFirst.Floer.BrokenStrips
import all JainFirst.Floer.StripTopologyCore

/-!
# Actual smooth breaking in index two

The selected profiles define an original `BrokenStrip` with its exact
matched Hamiltonian chords. The all-order physical convergence gives
the original `StripConvergesWithoutBubbles` relation, including both
closed sides, energy and integral relative class. In index two it has
one or two levels; two levels are original isolated quotient points.
No gluing chart or manifold-with-boundary structure is asserted.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "J₀" => triangleProductStructure

/-- Every constructed indexed profile chain gives smooth breaking in the
original relation. Its actual level count, total energy bound and any
proved isolation of the profile quotient points are preserved. -/
theorem TrineHeightIndexedProfileChain.exists_brokenStrip
    {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    {u : ℕ → Strip D input output} {δ A : ℝ} {m : ℤ}
    (P : TrineHeightIndexedProfileChain u δ A m) :
    ∃ b : BrokenStrip input output,
      b.length = P.extraLevels + 1 ∧
      StripConvergesWithoutBubbles (u ∘ P.subsequence) b ∧ b.energy ≤ A ∧
      ((∀ i, IsOpen ({(stripPoint D (P.profile i).input (P.profile i).output
          ⟨(P.profile i).strip, P.nonstationary i⟩)} :
            Set (Floer.StripModuli (P.profile i).input (P.profile i).output))) →
        ∀ i, IsOpen ({(stripPoint D (b.chord i.succ) (b.chord i.castSucc)
          ⟨b.level i, b.nonstationary i⟩)} :
            Set (Floer.StripModuli (b.chord i.succ) (b.chord i.castSucc)))) := by
  classical
  let chords : Fin (P.extraLevels + 1 + 1) → HamiltonianChord D globalTrine globalEquators :=
    Fin.cases (P.profile 0).output (fun i ↦ (P.profile i).input)
  have hInput (i : Fin (P.extraLevels + 1)) : chords i.succ = (P.profile i).input := rfl
  have hOutput (i : Fin (P.extraLevels + 1)) : chords i.castSucc = (P.profile i).output := by
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j
      exact P.matched j
  have hRetarget (i : Fin (P.extraLevels + 1)) :
      ∃ (v : Strip D (chords i.succ) (chords i.castSucc)) (hv : v.Nonstationary),
        v.map = (P.profile i).strip.map ∧ v.energy = (P.profile i).strip.energy ∧
        v.polygonClass = (P.profile i).strip.polygonClass ∧
        (IsOpen ({(stripPoint D (P.profile i).input (P.profile i).output
          ⟨(P.profile i).strip, P.nonstationary i⟩)} :
            Set (Floer.StripModuli (P.profile i).input (P.profile i).output)) →
          IsOpen ({(stripPoint D (chords i.succ) (chords i.castSucc) ⟨v, hv⟩)} :
            Set (Floer.StripModuli (chords i.succ) (chords i.castSucc)))) := by
    rw [hInput i, hOutput i]
    exact ⟨(P.profile i).strip, P.nonstationary i, rfl, rfl, rfl, fun h ↦ h⟩
  choose v hv hMap hEnergy hClass hIso using hRetarget
  let b : BrokenStrip input output :=
    ⟨P.extraLevels + 1, chords, P.output_eq.symm,
      (hInput (Fin.last P.extraLevels)).trans P.input_eq, v, hv⟩
  have hConvergence : StripConvergesWithoutBubbles (u ∘ P.subsequence) b := by
    refine ⟨P.shift, P.separated, ?_, ?_, ?_⟩
    · intro i
      simpa only [b, hMap] using
        trineSelectedStripProfile_smooth_convergence (P.profile i) (P.concentration_empty i)
    · change Tendsto (fun n ↦ (u (P.subsequence n)).energy) atTop (𝓝 (∑ i, (v i).energy))
      simpa only [hEnergy] using P.energy_limit
    · change ∀ᶠ n in atTop, (u (P.subsequence n)).polygonClass = ∑ i, (v i).polygonClass
      simpa only [hClass] using P.class_conservation
  have hEnergyBound : b.energy ≤ A := by
    change (∑ i, (v i).energy) ≤ A
    simp only [hEnergy]
    exact le_of_tendsto P.energy_limit
      (Eventually.of_forall fun n ↦ P.source_bound (P.subsequence n))
  exact ⟨b, rfl, hConvergence, hEnergyBound, fun h i ↦ hIso i (h i)⟩

/-- Actual index-two sequences below the disc threshold converge smoothly
without bubbles in the original breaking relation. The broken limit has
one or two levels. In the two-level case every original quotient point
is isolated, and the original total-energy pair carrier is finite. -/
theorem exists_trineHeight_family_uniform_indexTwo_smooth_breaking
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = J₀ p w)
      (δ : ℝ), 0 < δ → δ < κ →
      (∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (v : Strip D input output), v.Nonstationary →
          Nonempty (TrineSpatialOffCenterRegularity v δ)) →
      ∀ {input output : HamiltonianChord D globalTrine globalEquators}
        (u : ℕ → Strip D input output) {A : ℝ},
        (∀ n, (u n).energy ≤ A) → A < 2 * Real.pi →
        (∀ n, (u n).Nonstationary) →
        (∀ n, ∃ T : StripProductTransport (trineSpatialIndexedMap (u n).map),
          (∀ i, SphereStripCertifiedTails
            (stripSphereCoordinate (trineSpatialIndexedMap (u n).map) i) (T.coords i).matrix) ∧
          TrineSpatialSectionHasIndex (u n) T δ 2) →
        {q : TrineBrokenIsolatedPair input output | q.energy ≤ A}.Finite ∧
        ∃ (σ : ℕ → ℕ) (b : BrokenStrip input output),
          StrictMono σ ∧ StripConvergesWithoutBubbles (u ∘ σ) b ∧
          1 ≤ b.length ∧ b.length ≤ 2 ∧ b.energy ≤ A ∧
          (b.length = 2 → ∀ i,
            IsOpen ({(stripPoint D (b.chord i.succ) (b.chord i.castSucc)
              ⟨b.level i, b.nonstationary i⟩)} :
                Set (Floer.StripModuli (b.chord i.succ) (b.chord i.castSucc)))) := by
  obtain ⟨κP, hκP, hProfiles⟩ :=
    exists_trineHeight_family_uniform_indexTwo_profiles ε hε hπ
  obtain ⟨κF, hκF, hFinite⟩ :=
    exists_trineHeight_family_uniform_subdisc_brokenPairs_finite ε hε hπ
  refine ⟨min κP κF, lt_min hκP hκF, ?_⟩
  intro D hH hRound δ hδ hδκ hSelected input output u A hBound hDisc hu hIndex
  refine ⟨(hFinite D hH hRound δ hδ (hδκ.trans_le (min_le_right _ _))
    hSelected).1 input output A hDisc, ?_⟩
  obtain ⟨P, hLength, hIso⟩ := hProfiles D hH hRound δ hδ
    (hδκ.trans_le (min_le_left _ _)) hSelected u hBound hDisc hu hIndex
  obtain ⟨b, hCount, hBreaking, hEnergy, hIso'⟩ := P.exists_brokenStrip
  refine ⟨P.subsequence, b, P.strictMono, hBreaking,
    (by omega), (by omega), hEnergy, ?_⟩
  intro hTwo
  exact hIso' (hIso (by omega))

end JainFirst.Pairwise.TrineAmbient
