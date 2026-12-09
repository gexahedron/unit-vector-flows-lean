module

public import JainFirst.Unconditional.ContinuationWeight.Interfaces
public import JainFirst.Unconditional.ContinuationData.Interfaces
public import JainFirst.Floer.ContinuationCore
public import JainFirst.Floer.StripDomain

/-!
# Continuation end jets: statements and interfaces (no proofs)

Blueprint action `continuation-analysis--end-jets` ("Control the actual continuation end jets"):
"Every full native solution for `K_b` has the weighted end jets required by its original
continuation charts at the retained weight."

Inputs:

* `continuation-data` (`JainFirst/Unconditional/ContinuationData/`);
* `continuation-analysis--common-weight` (`JainFirst/Unconditional/ContinuationWeight/`, supplying
  the single retained common weight `δ > 0` across all required endpoint families of `K_b`).

For EVERY parameter `b : HilbertParameters` and EVERY full native solution
`u : ContinuationStrip (K.family.data b) lowerTrack upperTrack input.val output.val` across ALL
required continuation families of `K_b`:

1. **All-order ambient readout jets toward the actual parametrized end chords** at rates
   `rate_pos > δ` (at `atTop`) and `rate_neg > δ` (at `atBot`), for EVERY smooth finite-dimensional
   readout `ι : M → V` and EVERY derivative order `k : ℕ`:
   `‖iteratedFDerivWithin ℝ k (fun z ↦ ι (stripMap u.map z) - ι (g.val (chordParameter z.2))) Floer.closedStrip (s, t)‖ ≤ C * exp (-rate * |s|)`.
2. **All-order native `extChartAt` exponential chord asymptotics** at the same rates `rate_pos > δ`
   and `rate_neg > δ`, matching `NativeInterface.ExponentialChordAsymptotics` on every compact
   time segment `K ⊆ [0, 1]` whose end-chord image lies in `(extChartAt I x₀).source`.
3. **Global uniform closed-strip jet bounds** on ALL of `Floer.closedStrip` for every smooth
   finite-dimensional readout `ι : M → V` and every derivative order `k : ℕ`, and in particular
   the **global geometric first-jet bound**
   `∃ B ≥ 0, ∀ w ∈ Floer.closedStrip, ‖fderivWithin ℝ (ι ∘ stripMap u.map) Floer.closedStrip w‖ ≤ B`
   required for finite-feature coefficients (`HamiltonianImageContinuationTrineNativeSection`).
4. **Weighted exponential tail integrability at the retained common weight `δ`**:
   because `rate > δ`, every derivative order multiplied by `exp (δ * |s|)` decays as
   `C * exp (-(rate - δ) * |s|)` with `rate - δ > 0`.

All four required continuation families of `K_b` are covered:

* **Compact ordinary-stage continuation pairs** `(P₁.data s₁, P₂.data s₂)` across ALL stages
  `s₁, s₂ : Finset E`, including the protected base stage `s = ∅`;
* **Compact ordinary-to-cylindrical physical pairs** `(P.data s, originalHeightData a_cyl i)` and
  their reverse, across ALL stages `s` (including `s = ∅`) and ALL `i : Finset E × Bool`;
* **Compact ordinary-to-cylindrical final-time pairs**
  `(chordFinalFrameData (P.data s) hσ, originalFinalData a_cyl i)` and their reverse;
* **Moving-boundary cylindrical comparison pairs** (`forward = true` and `forward = false`) on
  the noncompact edge-first ambient `CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)`
  over `actualSharedData`, `movingLowerTrack`, and `upperBrane`.

No continuation section construction, Fredholm proof, or uniform compactness bound across
sequences of strips is claimed here.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationEndJets

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface
  JainFirst.NativeInterface.V2 JainFirst.Pairwise JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationWeight
  JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1

section Predicates

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- All-order exponential end jets at one end (`out = false` → positive end `atTop`,
`out = true` → negative end `atBot`) toward the actual parametrized end chord `g`, at a rate
strictly above the retained common weight `δ`:
* all-order smooth ambient readout jets for EVERY finite-dimensional smooth readout `ι : M → V`;
* all-order native `extChartAt` exponential chord asymptotics matching
  `NativeInterface.ExponentialChordAsymptotics`. -/
def ContinuationEndJetsAt {D : ContinuationData form}
    {lowerTrack upperTrack : ChordInterval → Set M} {input output : C(ChordInterval, M)}
    (u : ContinuationStrip D lowerTrack upperTrack input output)
    (out : Bool) (g : C(ChordInterval, M)) (rate : ℝ) : Prop :=
  (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (ι : M → V) (_ : ContMDiff I 𝓘(ℝ, V) ∞ ι) (k : ℕ),
    ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ s t : ℝ, t ∈ Width → (if out then s ≤ -R else R ≤ s) →
      ‖iteratedFDerivWithin ℝ k
        (fun z : Point ↦ ι (stripMap u.map z) - ι (g (chordParameter z.2)))
        Floer.closedStrip (s, t)‖ ≤ C * Real.exp (-rate * |s|)) ∧
  (∀ (x₀ : M) (K : Set ℝ), IsCompact K → K ⊆ Width →
      (∀ t ∈ K, g (chordParameter t) ∈ (extChartAt I x₀).source) →
    ∀ k : ℕ, ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ s t : ℝ, t ∈ K → (if out then s ≤ -R else R ≤ s) →
      stripMap u.map (s, t) ∈ (extChartAt I x₀).source ∧
      ‖iteratedFDerivWithin ℝ k
        (fun z : Point ↦ extChartAt I x₀ (stripMap u.map z) -
          extChartAt I x₀ (g (chordParameter z.2)))
        Floer.closedStrip (s, t)‖ ≤ C * Real.exp (-rate * |s|))

/-- Global uniform closed-strip jet bounds (all orders `k` and explicitly first jet `k = 1`,
discharging the geometric bound `hB` required by finite-feature continuation sections) for every
smooth finite-dimensional readout `ι : M → V`. -/
def ContinuationGlobalClosedStripJets {D : ContinuationData form}
    {lowerTrack upperTrack : ChordInterval → Set M} {input output : C(ChordInterval, M)}
    (u : ContinuationStrip D lowerTrack upperTrack input output) : Prop :=
  (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (ι : M → V) (_ : ContMDiff I 𝓘(ℝ, V) ∞ ι) (k : ℕ),
    ∃ B ≥ (0 : ℝ), ∀ w ∈ Floer.closedStrip,
      ‖iteratedFDerivWithin ℝ k (ι ∘ stripMap u.map) Floer.closedStrip w‖ ≤ B) ∧
  (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (ι : M → V) (_ : ContMDiff I 𝓘(ℝ, V) ∞ ι),
    ∃ B ≥ (0 : ℝ), ∀ w ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (ι ∘ stripMap u.map) Floer.closedStrip w‖ ≤ B)

/-- Complete two-ended continuation jet certificate for one full native continuation strip `u` at
the retained common weight `δ`: positive rates `rate_pos > δ` and `rate_neg > δ`, all-order
ambient readout and native `extChartAt` end jets at both ends, and global closed-strip jet bounds
(including the geometric first-jet bound `hB`) for every smooth finite-dimensional readout. -/
def ContinuationStripFullEndJets {D : ContinuationData form}
    {lowerTrack upperTrack : ChordInterval → Set M} {input output : C(ChordInterval, M)}
    (u : ContinuationStrip D lowerTrack upperTrack input output) (δ : ℝ) : Prop :=
  ∃ rate_pos rate_neg : ℝ, 0 < rate_pos ∧ 0 < rate_neg ∧ δ < rate_pos ∧ δ < rate_neg ∧
    ContinuationEndJetsAt u false input rate_pos ∧
    ContinuationEndJetsAt u true output rate_neg ∧
    ContinuationGlobalClosedStripJets u

end Predicates

section ActionStatements

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Mₛ" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "σₛ" => sphereProductForm D
local notation "hσₛ" => sphereProductForm_isSymplectic D

/-- End jets for EVERY continuation strip of EVERY compact ordinary-stage continuation family
`(P₁.data s₁, P₂.data s₂)` across ALL stages `s₁, s₂ : Finset E` (including the protected base
stage `s = ∅`) and ALL parameters `b : HilbertParameters`, at the retained common weight `δ`. -/
def OrdinaryContinuationEndJets {a : D → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters} (δ : ℝ) : Prop :=
  ∀ (P₁ P₂ : OrdinaryStageFamily G φ a F aL) (s₁ s₂ : Finset E)
    (K : CompactContinuationFamily (P₁.data s₁) (P₂.data s₂)) (b : HilbertParameters)
    (lowerTrack upperTrack : ChordInterval → Set Mₛ),
    (∀ r : ℝ, r ≤ 0 → lowerTrack (stripParameter r) = G.vertexConstraint ∧
      upperTrack (stripParameter r) = edgeStage s₁) →
    (∀ r : ℝ, 1 ≤ r → lowerTrack (stripParameter r) = G.vertexConstraint ∧
      upperTrack (stripParameter r) = edgeStage s₂) →
    ∀ {input : mixedStageChord G (P₂.data s₂) s₂} {output : mixedStageChord G (P₁.data s₁) s₁}
      (u : ContinuationStrip (K.family.data b) lowerTrack upperTrack input.val output.val),
      ContinuationStripFullEndJets u δ

/-- End jets for EVERY continuation strip between an ordinary stage `P.data s` (including `s = ∅`)
and a retained cylindrical physical end `originalHeightData hRef upper hUpper a_cyl i` in BOTH
directions, AND between their final-time frames `chordFinalFrameData (P.data s) hσₛ` and
`originalFinalData hRef upper hUpper a_cyl i` in BOTH directions, for ALL `b : HilbertParameters`,
at the retained common weight `δ`. -/
def OrdinaryToCylindricalContinuationEndJets {a : D → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    (edge : E) {Jref : SmoothAlmostComplexStructure Iₛ Mₛ} (hRef : (σₛ).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure Iₛ Mₛ)
    (hUpper : ∀ i, (σₛ).Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (a_cyl : D → Vec3) (δ : ℝ) : Prop :=
  -- (1) Physical: ordinary -> cylindrical
  (∀ (P : OrdinaryStageFamily G φ a F aL) (s : Finset E) (i : Finset E × Bool)
      (K : CompactContinuationFamily (P.data s) (originalHeightData hRef upper hUpper a_cyl i))
      (b : HilbertParameters) (lowerTrack upperTrack : ChordInterval → Set Mₛ),
    let L₁_cyl := (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).support
    (∀ r : ℝ, r ≤ 0 → lowerTrack (stripParameter r) = G.vertexConstraint ∧
      upperTrack (stripParameter r) = edgeStage s) →
    (∀ r : ℝ, 1 ≤ r → lowerTrack (stripParameter r) = G.vertexConstraint ∧
      upperTrack (stripParameter r) = L₁_cyl) →
    ∀ {input : HamiltonianChord (originalHeightData hRef upper hUpper a_cyl i)
          G.vertexConstraint L₁_cyl}
      {output : mixedStageChord G (P.data s) s}
      (u : ContinuationStrip (K.family.data b) lowerTrack upperTrack input.val output.val),
      ContinuationStripFullEndJets u δ) ∧
  -- (2) Physical: cylindrical -> ordinary
  (∀ (P : OrdinaryStageFamily G φ a F aL) (s : Finset E) (i : Finset E × Bool)
      (K : CompactContinuationFamily (originalHeightData hRef upper hUpper a_cyl i) (P.data s))
      (b : HilbertParameters) (lowerTrack upperTrack : ChordInterval → Set Mₛ),
    let L₁_cyl := (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).support
    (∀ r : ℝ, r ≤ 0 → lowerTrack (stripParameter r) = G.vertexConstraint ∧
      upperTrack (stripParameter r) = L₁_cyl) →
    (∀ r : ℝ, 1 ≤ r → lowerTrack (stripParameter r) = G.vertexConstraint ∧
      upperTrack (stripParameter r) = edgeStage s) →
    ∀ {input : mixedStageChord G (P.data s) s}
      {output : HamiltonianChord (originalHeightData hRef upper hUpper a_cyl i)
          G.vertexConstraint L₁_cyl}
      (u : ContinuationStrip (K.family.data b) lowerTrack upperTrack input.val output.val),
      ContinuationStripFullEndJets u δ) ∧
  -- (3) Final-time frame: ordinary -> cylindrical
  (∀ (P : OrdinaryStageFamily G φ a F aL) (s : Finset E) (i : Finset E × Bool)
      (K : CompactContinuationFamily (chordFinalFrameData (P.data s) hσₛ)
        (originalFinalData hRef upper hUpper a_cyl i))
      (b : HilbertParameters) (lowerTrack upperTrack : ChordInterval → Set Mₛ),
    let L₀_ord := chordFinalLower (P.data s) G.vertexConstraint
    let L₀_cyl := chordFinalLower (originalHeightData hRef upper hUpper a_cyl i) G.vertexConstraint
    let L₁_cyl := (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).support
    (∀ r : ℝ, r ≤ 0 → lowerTrack (stripParameter r) = L₀_ord ∧
      upperTrack (stripParameter r) = edgeStage s) →
    (∀ r : ℝ, 1 ≤ r → lowerTrack (stripParameter r) = L₀_cyl ∧
      upperTrack (stripParameter r) = L₁_cyl) →
    ∀ {input : HamiltonianChord (originalFinalData hRef upper hUpper a_cyl i) L₀_cyl L₁_cyl}
      {output : HamiltonianChord (chordFinalFrameData (P.data s) hσₛ) L₀_ord (edgeStage s)}
      (u : ContinuationStrip (K.family.data b) lowerTrack upperTrack input.val output.val),
      ContinuationStripFullEndJets u δ) ∧
  -- (4) Final-time frame: cylindrical -> ordinary
  (∀ (P : OrdinaryStageFamily G φ a F aL) (s : Finset E) (i : Finset E × Bool)
      (K : CompactContinuationFamily (originalFinalData hRef upper hUpper a_cyl i)
        (chordFinalFrameData (P.data s) hσₛ))
      (b : HilbertParameters) (lowerTrack upperTrack : ChordInterval → Set Mₛ),
    let L₀_ord := chordFinalLower (P.data s) G.vertexConstraint
    let L₀_cyl := chordFinalLower (originalHeightData hRef upper hUpper a_cyl i) G.vertexConstraint
    let L₁_cyl := (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).support
    (∀ r : ℝ, r ≤ 0 → lowerTrack (stripParameter r) = L₀_cyl ∧
      upperTrack (stripParameter r) = L₁_cyl) →
    (∀ r : ℝ, 1 ≤ r → lowerTrack (stripParameter r) = L₀_ord ∧
      upperTrack (stripParameter r) = edgeStage s) →
    ∀ {input : HamiltonianChord (chordFinalFrameData (P.data s) hσₛ) L₀_ord (edgeStage s)}
      {output : HamiltonianChord (originalFinalData hRef upper hUpper a_cyl i) L₀_cyl L₁_cyl}
      (u : ContinuationStrip (K.family.data b) lowerTrack upperTrack input.val output.val),
      ContinuationStripFullEndJets u δ)

/-- End jets for EVERY moving-boundary cylindrical comparison continuation strip on the noncompact
edge-first ambient `CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)` across BOTH
directions (`forward = true` and `forward = false`), EVERY proper stage `s` (`edge ∉ s`), and
EVERY parameter `b : HilbertParameters`, at the SAME retained common weight `δ`. -/
def CylindricalMovingContinuationEndJets (edge : E)
    {Jref : SmoothAlmostComplexStructure Iₛ Mₛ} (hRef : (σₛ).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure Iₛ Mₛ)
    (hUpper : ∀ i, (σₛ).Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)
    (a_cyl : D → Vec3) (δ : ℝ) : Prop :=
  ∀ (s : Finset E), edge ∉ s → ∀ (forward : Bool)
    (K : CylindricalContinuationFamily G φ edge hRef upper hUpper hR W s a_cyl forward)
    (b : HilbertParameters)
    {input : HamiltonianChord
      (actualSharedData edge hRef upper hUpper s a_cyl (R * GraphTrace.horizontalTraceRotation.im))
      (movingLowerTrack G edge hRef upper hUpper W a_cyl forward chordFinish)
      (upperBrane edge hR s).support}
    {output : HamiltonianChord
      (actualSharedData edge hRef upper hUpper s a_cyl (R * GraphTrace.horizontalTraceRotation.im))
      (movingLowerTrack G edge hRef upper hUpper W a_cyl forward chordStart)
      (upperBrane edge hR s).support}
    (u : ContinuationStrip (K.family.data b)
      (movingLowerTrack G edge hRef upper hUpper W a_cyl forward)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val),
    ContinuationStripFullEndJets u δ

/-- **Action `continuation-analysis--end-jets` ("Control the actual continuation end jets")**:
given ANY retained common weight `δ > 0` certified by `ContinuationCommonWeightAt` (action
`continuation-analysis--common-weight`), EVERY full native continuation strip for `K_b` across ALL
four required continuation families has all-order ambient readout jets, all-order native `extChartAt`
chord asymptotics at rates strictly above `δ`, and global uniform closed-strip jet bounds
(including the geometric first-jet bound `hB`). -/
def ContinuationEndJetsAction : Prop :=
  ∀ (a : D → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
    (aL : HilbertParameters) (edge : E)
    {Jref : SmoothAlmostComplexStructure Iₛ Mₛ} (hRef : (σₛ).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure Iₛ Mₛ)
    (hUpper : ∀ i, (σₛ).Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)
    (a_cyl : D → Vec3) (δ : ℝ),
    ContinuationCommonWeightAt G φ a F aL edge hRef upper hUpper hR W a_cyl δ →
    OrdinaryContinuationEndJets G φ (a := a) (F := F) (aL := aL) δ ∧
    OrdinaryToCylindricalContinuationEndJets G φ (a := a) (F := F) (aL := aL)
      edge hRef upper hUpper hR a_cyl δ ∧
    CylindricalMovingContinuationEndJets G φ edge hRef upper hUpper hR W a_cyl δ

end ActionStatements

end JainFirst.Unconditional.ContinuationEndJets
