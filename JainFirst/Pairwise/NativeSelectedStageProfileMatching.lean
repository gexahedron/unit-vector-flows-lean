module

public import JainFirst.Unconditional.OrderedLevels.Nondegenerate
public import JainFirst.Pairwise.NativeGraphSelectedBreakWeights
public import JainFirst.Floer.NativeStripSelectedCuts
public import JainFirst.NativeStripExteriorCuts
public import JainFirst.NativeStripNeckMatching
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.GraphNativeStripConcentration
import all JainFirst.Floer.V4.PairExistence.RoundGraphBoundaryAdaptedChart
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# Matching the actual selected principal levels of every ordinary stage

The ordered-level extraction already retains each filled native strip and its
full chord ends.  Its complementary local-mass estimate now identifies all
adjacent ends and both original exterior ends.  The proof uses genuine moving
cuts and the native neck theorem on the literal vertex/stage branes.

Every supplied selected profile is retained.  Concentration in its body is
allowed, the energy bound is unrestricted, and the empty stage is included.
No regularity, index-additivity, class conservation or no-bubble premise is
used.  Matching does not assert no neck energy or a complete building.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.OrderedLevels

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "B" => graphBranes G φ Floer.V2.Label.vertex
local notation "C" s => nativeStageBrane s
local notation "hω" => sphereProductForm_isSymplectic D

/-- The complete actual chord-start set of each ordinary stage is discrete.
The original finite chord carrier, not a selected finite subset, supplies it. -/
theorem ordinaryStage_chordInitial_discrete
    {axes : D → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) (s : Finset E) :
    IsDiscrete (chordInitialPoints (P.data s) G.vertexConstraint (edgeStage s)) := by
  let := chordFiniteness G φ axes F aL P s
  let : Finite (chordInitialPoints (P.data s) G.vertexConstraint (edgeStage s)) :=
    Finite.of_equiv (HamiltonianChord (P.data s) G.vertexConstraint (edgeStage s))
      (chordInitialEquiv (P.data s) (hω).isNondegenerate)
  exact (Set.toFinite _).isDiscrete

/-- All full ends of an already selected nonempty profile family match,
including both exterior ends.  The same profiles may retain concentration. -/
theorem ordinaryStage_selected_profile_endpoints
    {axes : D → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {s : Finset E}
    {input output : HamiltonianChord (P.data s) G.vertexConstraint (edgeStage s)}
    {u : ℕ → Strip (P.data s) input output} {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    {N : ℕ} {c : Fin (N + 1) → ℕ → ℝ} {χ : ℝ}
    (p : ∀ i, GraphCoefficients.ActualStageSelectedProfile G u (c i) χ)
    (hOrder : ∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop)
    (hSmall : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ r : ℝ,
      (∀ i, R ≤ |r - c i n|) → (u n).longitudinalWindowMass r 2 < η) :
    output = (p 0).output ∧
      (∀ i : Fin N, (p i.castSucc).input = (p i.succ).output) ∧
      (p (Fin.last N)).input = input := by
  let : (B).model.Boundaryless := graphBrane_model_boundaryless G φ Floer.V2.Label.vertex
  let : CompactSpace (B).carrier := compact_graphBrane_carrier G φ Floer.V2.Label.vertex
  let : IsManifold (B).model ∞ (B).carrier := (graphBranes_valid G φ Floer.V2.Label.vertex).1
  let : (C s).model.Boundaryless := by change (nativeStageModel s).Boundaryless; infer_instance
  let : CompactSpace (C s).carrier := by change CompactSpace (NativeStageCarrier s); infer_instance
  let : IsManifold (C s).model ∞ (C s).carrier := (nativeStageBrane_valid s).1
  obtain ⟨σ, R, _, hR, _, hOrd, hLeft, hRight, _, _, hSmall'⟩ :=
    exists_nativeStrip_selected_movingCuts p hOrder hSmall
  let center (i : Fin (N + 1)) (n : ℕ) := c i (σ n)
  let lcut (i : Fin (N + 1)) (n : ℕ) := center i n - R n
  let rcut (i : Fin (N + 1)) (n : ℕ) := center i n + R n
  have hGap (i : Fin N) (n : ℕ) : rcut i.castSucc n < lcut i.succ n :=
    hOrd i.castSucc i.succ (Fin.castSucc_lt_succ (i := i)) n
  have hMono (n : ℕ) : Monotone (fun i ↦ center i n) := by
    intro i j hij
    rcases hij.lt_or_eq with h | rfl
    · have h' := hOrd i j h n
      change center i n + R n < center j n - R n at h'
      linarith only [h', hR n]
    · rfl
  have hMassL : ∀ η > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ r ≤ lcut 0 n, (u (σ n)).longitudinalWindowMass r 2 < η := by
    intro η hη
    filter_upwards [hSmall' η hη] with n hn r hr
    apply hn r
    intro i
    have hl := hMono n (Fin.zero_le i)
    change r ≤ center 0 n - R n at hr
    exact (by linarith only [hr, hl] : R n ≤ -(r - center i n)).trans (neg_le_abs _)
  have hMassR : ∀ η > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ r ≥ rcut (Fin.last N) n, (u (σ n)).longitudinalWindowMass r 2 < η := by
    intro η hη
    filter_upwards [hSmall' η hη] with n hn r hr
    apply hn r
    intro i
    have hr' := hMono n (Fin.le_last i)
    change center (Fin.last N) n + R n ≤ r at hr
    exact (by linarith only [hr, hr'] : R n ≤ r - center i n).trans (le_abs_self _)
  have hMassM (i : Fin N) :=
    nativeStrip_local_mass_between_selected_cuts σ R hR hOrd hSmall' i.castSucc i.succ rfl
  obtain ⟨l, r, hBounds, hOut, hIn, _, _⟩ :=
    exists_hamiltonianStrip_exterior_cuts hω (u ∘ σ) (lcut 0) (rcut (Fin.last N))
  have hLocalL : ∀ η > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ r ∈ Icc (l n) (lcut 0 n), (u (σ n)).longitudinalWindowMass r 2 < η :=
    fun η hη ↦ (hMassL η hη).mono fun _ hn r hr ↦ hn r hr.2
  have hLocalR : ∀ η > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ z ∈ Icc (rcut (Fin.last N) n) (r n), (u (σ n)).longitudinalWindowMass z 2 < η :=
    fun η hη ↦ (hMassR η hη).mono fun _ hn z hz ↦ hn z hz.1
  have hL₀ : G.vertexConstraint = range (B).embedding := (range_vertexBraneParam G φ).symm
  have hL₁ : edgeStage s = range (C s).embedding := (range_nativeStageParam s).symm
  have hnd := stageNondegenerate G φ axes F aL P s
  have hDisc := ordinaryStage_chordInitial_discrete G φ P s
  have hOutEq := (hamiltonianStrip_neck_chords_match_of_local_mass (P.data s)
    (sphereProductInclusion_isometry D) (sphereProductInclusion_isImmersion D) hω
    hnd.1 hnd.2.1 hL₀ hL₁ hDisc output (p 0).output (u ∘ σ)
    (fun n ↦ hA (σ n)) l (lcut 0)
    (Eventually.of_forall fun n ↦ (hBounds n).1.le) hLocalL hOut (hLeft 0)).1
  have hInEq := (hamiltonianStrip_neck_chords_match_of_local_mass (P.data s)
    (sphereProductInclusion_isometry D) (sphereProductInclusion_isImmersion D) hω
    hnd.1 hnd.2.1 hL₀ hL₁ hDisc (p (Fin.last N)).input input (u ∘ σ)
    (fun n ↦ hA (σ n)) (rcut (Fin.last N)) r
    (Eventually.of_forall fun n ↦ (hBounds n).2.le) hLocalR (hRight (Fin.last N)) hIn).1
  refine ⟨hOutEq, fun i ↦ ?_, hInEq⟩
  exact (hamiltonianStrip_neck_chords_match_of_local_mass (P.data s)
    (sphereProductInclusion_isometry D) (sphereProductInclusion_isImmersion D) hω
    hnd.1 hnd.2.1 hL₀ hL₁ hDisc (p i.castSucc).input (p i.succ).output (u ∘ σ)
    (fun n ↦ hA (σ n)) (rcut i.castSucc) (lcut i.succ)
    (Eventually.of_forall fun n ↦ (hGap i n).le) (hMassM i)
    (hRight i.castSucc) (hLeft i.succ)).1

end JainFirst.Pairwise
