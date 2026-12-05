module

public import JainFirst.Unconditional.StageGluing.Recovery.Family

/-!
# Recovery of the selected-stage completed correction: frozen statements (no proofs)

Lane `rcs` (survey `research/agents/stage_gluing/recovery/PLAN.md`). The six blueprint actions that were Conditional
on `strip-gluing--stage-completed-correction`, stated for the SAME selected data: the member `P`, its weight `δ`
(`hw : StageWeight G φ P δ`), its regular retained sections `hreg`, the retained framed families
`retainedFrames G φ hw b.left.val b.right.val` of the members `b` of the complete finite carrier
`AllStageBrokenConfigurations G φ P` (all stages, `∅` included), and the retained all-stage correction family chosen
once, `allStageCorrectionFamily G φ hε hπ hPacket hcap hd P hw hreg` (`Family.lean`; it depends only on the
completed correction), whose zeros at `s ≠ ∅` are literally `retainedCorrection … .correction`. The native recovery
`A.nativeStrip b R hR` (every `R ≥ A.threshold`, the action's own threshold) is `retainedFrames_nativeStrip` of the
retained zero; its map is literally the restored-offset map `(A.preglue b R hR).nativeChart.map (A.correction b R hR)`.

Actions 1–3 and 6 hold for every `R ≥ A.threshold`. Actions 4 and 5 hold from a later common neck `N ≥ A.threshold`,
stated existentially (no neck is chosen inside the family); `N` comes from finiteness of the carrier and the three
eventual all-stage supplied-zero theorems (`Invariants.lean`, `exists_invariantNeck`).

* Per family `A`: `SmoothRecoveryAt`, `PhysicalEquationAt`, `FiniteEnergyAt`, `ClassAdditionAt`, `TotalEnergyAt`,
  `PhysicalJetsAt`, bundled in `RecoveryProperties`.
* One closed hypothesis-form Prop per action (`StageSmoothRecovery`, `StagePhysicalEquation`, `StageFiniteEnergy`,
  `StageClassAddition`, `ProperStageTotalEnergy`, `ProperStagePhysicalJets`), whose hypotheses are exactly those of
  `StageCompletedCorrection` (`BaseCorrection/InterfacesBase.lean:218`).
* Bundles: `StageRecovery` (hypothesis form) and `StageRecoveryOrder` (order-of-choices form, the order of
  `StageCompletedCorrectionOrder`, `InterfacesBase.lean:231`).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set Topology TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Recovery

open JainFirst JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise
open JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity
open JainFirst.Pairwise.NativeBaseStage (OriginalLocalPacket)
open JainFirst.Pairwise.NativeBaseStageRetained (BaseModelWeightCap)
open JainFirst.Unconditional.StageGluing.Frames (RetainedFrames retainedFrames)
open JainFirst.Unconditional.StageGluing.BaseCorrection (AllStageBrokenConfigurations)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance recoveryInterfacesFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ## The six properties of one family -/

/-- **Smooth recovery** (`strip-gluing--stage-smooth-recovery`) for the family `A`: for every member `b` of the
carrier and every `R ≥ A.threshold`, the recovered native strip of the retained zero has exactly the literal
restored-offset map, and this map is smooth on the closed strip. -/
def SmoothRecoveryAt {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
    {hreg : AllStripsRegular G φ P hw} (A : AllStageCorrectionFamily P hw hreg) : Prop :=
  ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : A.threshold ≤ R),
    (A.nativeStrip b R hR).map = (A.preglue b R hR).nativeChart.map (A.correction b R hR) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Dart E)) ∞
        (stripMap ((A.preglue b R hR).nativeChart.map (A.correction b R hR))) Floer.closedStrip

/-- **Physical equation** (`strip-gluing--stage-physical-equation`) for `A`: for every member and every
`R ≥ A.threshold`, the literal map of the retained zero satisfies the original Hamiltonian-perturbed Cauchy–Riemann
equation `∂ₛu + J(t,u)(∂ₜu − X_H(t,u)) = 0` of `P.data b.stage` (`stripResidual`) at every point of the open strip. -/
def PhysicalEquationAt {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
    {hreg : AllStripsRegular G φ P hw} (A : AllStageCorrectionFamily P hw hreg) : Prop :=
  ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : A.threshold ≤ R), ∀ z ∈ Floer.openStrip,
    stripResidual (P.data b.stage) ((A.preglue b R hR).nativeChart.map (A.correction b R hR)) z = 0

/-- **Finite energy** (`strip-gluing--stage-finite-energy`) for `A`: for every member and every `R ≥ A.threshold`,
the
original `stripDensity` of `P.data b.stage` of the literal map of the retained zero is integrable on the open
strip. -/
def FiniteEnergyAt {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
    {hreg : AllStripsRegular G φ P hw} (A : AllStageCorrectionFamily P hw hreg) : Prop :=
  ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : A.threshold ≤ R),
    IntegrableOn (stripDensity (P.data b.stage) ((A.preglue b R hR).nativeChart.map (A.correction b R hR)))
      Floer.openStrip

/-- **Class addition** (`strip-gluing--stage-class-addition`) for `A`: there is a common neck `N ≥ A.threshold` such
that for every member `b` and every `R ≥ N` the original integral class of the recovered strip is the sum of the
original classes of the two components `b.left.val` (`middle → output`) and `b.right.val` (`input → middle`). -/
def ClassAdditionAt {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
    {hreg : AllStripsRegular G φ P hw} (A : AllStageCorrectionFamily P hw hreg) : Prop :=
  ∃ N : ℝ, ∃ hN : A.threshold ≤ N, ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : N ≤ R),
    (A.nativeStrip b R (hN.trans hR)).polygonClass = b.left.val.polygonClass + b.right.val.polygonClass

/-- **Total energy** (`gluing-convergence--proper-stage-total-energy`) for `A`: (i) there is a common neck
`N ≥ A.threshold` such that for every member `b` and every `R ≥ N` the original energy of the recovered strip is
exactly the sum of the original energies of the broken pair `b.left.val`, `b.right.val`; (ii) for every member `b`,
along every cofinal indexing filter of neck lengths `≥ A.threshold`, the original total energies of the recovered
strips converge to that sum. -/
def TotalEnergyAt {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
    {hreg : AllStripsRegular G φ P hw} (A : AllStageCorrectionFamily P hw hreg) : Prop :=
  (∃ N : ℝ, ∃ hN : A.threshold ≤ N, ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : N ≤ R),
    (A.nativeStrip b R (hN.trans hR)).energy = b.left.val.energy + b.right.val.energy) ∧
  ∀ (b : AllStageBrokenConfigurations G φ P) {ι : Type} {p : Filter ι} (length : ι → ℝ),
    Tendsto length p atTop → ∀ hNeck : ∀ i, A.threshold ≤ length i,
      Tendsto (fun i ↦ (A.nativeStrip b (length i) (hNeck i)).energy) p
        (𝓝 (b.left.val.energy + b.right.val.energy))

/-- **Physical jets** (`gluing-convergence--proper-stage-physical-jets`) for `A`: for every member `b` and every
cofinal sequence of neck lengths `length n ≥ A.threshold` (the same retained zeros, no subsequence), the recovered strips
translated by `-length n` converge to `b.left.val`, and translated by `+length n` converge to `b.right.val`, in every
physical chart derivative (`iteratedFDerivWithin` of order `k` in the chart `extChartAt` at any point `y`),
uniformly on every compact window `K` of the closed strip inside the chart source. -/
def PhysicalJetsAt {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
    {hreg : AllStripsRegular G φ P hw} (A : AllStageCorrectionFamily P hw hreg) : Prop :=
  ∀ (b : AllStageBrokenConfigurations G φ P) (length : ℕ → ℝ), Tendsto length atTop atTop →
    ∀ hNeck : ∀ n, A.threshold ≤ length n,
    (∀ y (K : Set (ℝ × ℝ)), IsCompact K →
      K ⊆ Floer.closedStrip ∩ (stripMap b.left.val.map) ⁻¹' (extChartAt (sphereProductModel (Dart E)) y).source →
      ∀ k, TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt (sphereProductModel (Dart E)) y ∘ stripMap
          ((A.nativeStrip b (length n) (hNeck n)).longitudinalShift (-(length n))).map) Floer.closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt (sphereProductModel (Dart E)) y ∘ stripMap b.left.val.map)
          Floer.closedStrip) atTop K) ∧
    (∀ y (K : Set (ℝ × ℝ)), IsCompact K →
      K ⊆ Floer.closedStrip ∩ (stripMap b.right.val.map) ⁻¹' (extChartAt (sphereProductModel (Dart E)) y).source →
      ∀ k, TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt (sphereProductModel (Dart E)) y ∘ stripMap
          ((A.nativeStrip b (length n) (hNeck n)).longitudinalShift (length n)).map) Floer.closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt (sphereProductModel (Dart E)) y ∘ stripMap b.right.val.map)
          Floer.closedStrip) atTop K)

/-- The six properties of one family. -/
def RecoveryProperties {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
    {hreg : AllStripsRegular G φ P hw} (A : AllStageCorrectionFamily P hw hreg) : Prop :=
  SmoothRecoveryAt A ∧ PhysicalEquationAt A ∧ FiniteEnergyAt A ∧ ClassAdditionAt A ∧ TotalEnergyAt A ∧
    PhysicalJetsAt A

/-! ## One closed Prop per blueprint action (hypothesis form)

Hypotheses of each: exactly those of `StageCompletedCorrection`, i.e. the original local packet at `δ`
(`OriginalLocalPacket`), a base model cap above `δ` (`BaseModelWeightCap`, `δ < cap`), the member `P`, its weight
`hw` and its regular retained sections `hreg` (all conclusions of proved nodes: the joint initial selector and
`mixed-regularity`). The family is the retained `allStageCorrectionFamily` of the completed-correction action. -/

/-- **Action `strip-gluing--stage-smooth-recovery`** ("The same selected-stage completed correction has a smooth
physical representative equal to its literal restored-offset map"): for the retained all-stage correction family of
`P`, every member of the complete carrier (all stages, `∅` included) and every `R ≥` its threshold (the
completed-correction action's `R₀`), the recovered native
strip of the retained zero has exactly the literal restored-offset map
`(retainedFrames G φ hw b.left.val b.right.val).restored R _ |>.nativeChart.map (correction)`, which is smooth on the
closed strip. -/
def StageSmoothRecovery {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {axes : Dart E → Vec3} {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi) {rate δ cap : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (hPacket : OriginalLocalPacket εL hε hπ rate δ F aL) (hcap : BaseModelWeightCap G φ εL cap) (hd : δ < cap)
    (P : OrdinaryStageFamily G φ axes F aL) (hw : StageWeight G φ P δ) (hreg : AllStripsRegular G φ P hw),
    SmoothRecoveryAt (allStageCorrectionFamily G φ hε hπ hPacket hcap hd P hw hreg)

/-- **Action `strip-gluing--stage-physical-equation`** ("The same smooth selected-stage correction satisfies the
original Hamiltonian-perturbed Cauchy–Riemann equation on the open strip"): for the retained family, every member and
every `R ≥` its threshold, the literal map of the retained zero solves the original equation of `P.data b.stage` at every
point of the open strip. -/
def StagePhysicalEquation {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {axes : Dart E → Vec3} {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi) {rate δ cap : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (hPacket : OriginalLocalPacket εL hε hπ rate δ F aL) (hcap : BaseModelWeightCap G φ εL cap) (hd : δ < cap)
    (P : OrdinaryStageFamily G φ axes F aL) (hw : StageWeight G φ P δ) (hreg : AllStripsRegular G φ P hw),
    PhysicalEquationAt (allStageCorrectionFamily G φ hε hπ hPacket hcap hd P hw hreg)

/-- **Action `strip-gluing--stage-finite-energy`** ("The same recovered selected-stage physical correction has
finite original stripDensity energy"): for the retained family, every member and every `R ≥` its threshold, the
original
`stripDensity` of the literal map of the retained zero is integrable on the open strip. -/
def StageFiniteEnergy {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {axes : Dart E → Vec3} {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi) {rate δ cap : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (hPacket : OriginalLocalPacket εL hε hπ rate δ F aL) (hcap : BaseModelWeightCap G φ εL cap) (hd : δ < cap)
    (P : OrdinaryStageFamily G φ axes F aL) (hw : StageWeight G φ P δ) (hreg : AllStripsRegular G φ P hw),
    FiniteEnergyAt (allStageCorrectionFamily G φ hε hπ hPacket hcap hd P hw hreg)

/-- **Action `strip-gluing--stage-class-addition`** ("The original integral class of each recovered selected-stage
correction equals the sum of its original two component classes"): for the retained family there is a common neck
`N`, later than the family's threshold, such that for every member `b` of the carrier (all stages, `∅` included) and
every `R ≥ N` the integral class of the recovered strip is `b.left.val.polygonClass + b.right.val.polygonClass`. The
later neck `N` is not chosen inside the family: it comes from finiteness of the carrier
(`finite_allStageBrokenConfigurations`, from the original local packet) and the eventual all-stage class theorem
`eventually_retainedFrames_nativeStrip_class_add_allStage` (`Pairwise/NativeBaseStagePreglueClass.lean:211`) at every
member. -/
def StageClassAddition {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {axes : Dart E → Vec3} {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi) {rate δ cap : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (hPacket : OriginalLocalPacket εL hε hπ rate δ F aL) (hcap : BaseModelWeightCap G φ εL cap) (hd : δ < cap)
    (P : OrdinaryStageFamily G φ axes F aL) (hw : StageWeight G φ P δ) (hreg : AllStripsRegular G φ P hw),
    ClassAdditionAt (allStageCorrectionFamily G φ hε hπ hPacket hcap hd P hw hreg)

/-- **Action `gluing-convergence--proper-stage-total-energy`** ("the original total energies of the same recovered
ordinary-stage gluing family converge to the sum of its original broken-pair energies"): for the retained family
(the proof covers every stage, `∅` included), along every cofinal indexing filter of neck lengths `≥` its threshold,
the original energies of the recovered strips of every member `b` converge to `b.left.val.energy + b.right.val.energy`;
moreover there is a common neck `N`, later than the threshold, past which the energy is exactly that sum for every
member. `N` is not chosen inside the family: it comes from finiteness of the carrier
(`finite_allStageBrokenConfigurations`) and the eventual all-stage energy theorem
`eventually_retainedFrames_nativeStrip_energy_add_allStage` (`Pairwise/NativeBaseStagePreglueEnergy.lean:70`); the
limit uses the same eventual equality along the cofinal filter. -/
def ProperStageTotalEnergy {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {axes : Dart E → Vec3} {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi) {rate δ cap : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (hPacket : OriginalLocalPacket εL hε hπ rate δ F aL) (hcap : BaseModelWeightCap G φ εL cap) (hd : δ < cap)
    (P : OrdinaryStageFamily G φ axes F aL) (hw : StageWeight G φ P δ) (hreg : AllStripsRegular G φ P hw),
    TotalEnergyAt (allStageCorrectionFamily G φ hε hπ hPacket hcap hd P hw hreg)

/-- **Action `gluing-convergence--proper-stage-physical-jets`** ("The same actual ordinary-stage native gluing family
converges to its original two components in every physical chart derivative on compact closed-strip windows"): for
the retained family, every member `b` (the proof covers every stage, `∅` included) and every cofinal sequence of neck
lengths `≥` its threshold, the two translated recovered strips converge to `b.left.val` and `b.right.val` in every chart
derivative, uniformly on compact closed-strip windows, along the whole sequence. -/
def ProperStagePhysicalJets {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {axes : Dart E → Vec3} {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi) {rate δ cap : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (hPacket : OriginalLocalPacket εL hε hπ rate δ F aL) (hcap : BaseModelWeightCap G φ εL cap) (hd : δ < cap)
    (P : OrdinaryStageFamily G φ axes F aL) (hw : StageWeight G φ P δ) (hreg : AllStripsRegular G φ P hw),
    PhysicalJetsAt (allStageCorrectionFamily G φ hε hπ hPacket hcap hd P hw hreg)

/-! ## Bundles -/

/-- **The six actions together, hypothesis form**: the retained family of the completed-correction action has all
six properties. -/
def StageRecovery {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {axes : Dart E → Vec3} {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi) {rate δ cap : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (hPacket : OriginalLocalPacket εL hε hπ rate δ F aL) (hcap : BaseModelWeightCap G φ εL cap) (hd : δ < cap)
    (P : OrdinaryStageFamily G φ axes F aL) (hw : StageWeight G φ P δ) (hreg : AllStripsRegular G φ P hw),
    RecoveryProperties (allStageCorrectionFamily G φ hε hπ hPacket hcap hd P hw hreg)

/-- **The six actions together, order-of-choices form** (the order of `StageCompletedCorrectionOrder`): for axes
generic for all stages, a cap; for every local height `εL` the joint initial selector's rate, weight `δ` below the cap,
local packet `(F, aL)` with the original local packet at `δ`, a base model cap above `δ` and the weight of every
member; then for every member `P₀` a member `P` (equal to `P₀` off the height stages) such that for its weight its
retained sections are regular and the retained all-stage correction family (`allStageCorrectionFamily` with these
very packet and cap) has the six properties. -/
def StageRecoveryOrder {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ axes : Dart E → Vec3, GenericHeightAxes G φ axes →
    ∃ cap : ℝ, HeightWeightCap G φ axes cap ∧
      ∀ {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi),
        ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < cap ∧
          ∃ (F : TrineAmbient.TrineKleinHilbertHeightFamily εL) (aL : HilbertParameters)
            (hPacket : OriginalLocalPacket εL hε hπ rate δ F aL) (baseCap : ℝ)
            (hBase : BaseModelWeightCap G φ εL baseCap) (hd : δ < baseCap),
            (∀ P : OrdinaryStageFamily G φ axes F aL, StageWeight G φ P δ) ∧
            ∀ P₀ : OrdinaryStageFamily G φ axes F aL,
              ∃ P : OrdinaryStageFamily G φ axes F aL,
                (∀ s : Finset E, ¬ HeightStage G s → P.data s = P₀.data s) ∧
                ∀ hw : StageWeight G φ P δ,
                  ∃ hreg : AllStripsRegular G φ P hw,
                    RecoveryProperties (allStageCorrectionFamily G φ hε hπ hPacket hBase hd P hw hreg)

end JainFirst.Unconditional.StageGluing.Recovery
