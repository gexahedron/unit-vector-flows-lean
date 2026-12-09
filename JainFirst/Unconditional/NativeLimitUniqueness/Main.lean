module

public import JainFirst.Unconditional.NativeLimitUniqueness.Assembly
public import JainFirst.Unconditional.NativeLimitUniqueness.Reading
public import JainFirst.Unconditional.DiscFaceBuildings.Main
public import JainFirst.Unconditional.NativeStripConvergence.SphereCharts
public import JainFirst.Pairwise.GraphVertexNativeEnergy
public import JainFirst.Pairwise.GraphStageNativeMaslov
public import JainFirst.GraphNativeStripConcentration
public import JainFirst.Pairwise.TrineHeightSelectedProfiles

/-!
# Designated native limit uniqueness for the paper's actual pairs

Blueprint action
`ordinary-low-dimensional-compactification--limit-uniqueness`.

For every ordinary stage, including the empty stage, and for the retained
local trine datum, two elements of the original class-stratified stable
compactification approached by the same original native configuration
sequence are equal. The assigned buildings are the published assembled
interior, positive-face and stationary-disc buildings. The source sequence,
the complete original chords, the class stratum and both ordered broken
components are retained.

Endpoint names follow the native carrier: `input` is the positive end and
`output` the negative end. Thus the paper's arrow `x → y` is the same
physical native strip with `input := y`, `output := x`. This is the existing
endpoint dictionary used by the stage and trine count adapters; it does
not reverse a strip, its oriented class or its coefficient weight.

The compact-mass, ambient embedding, native-chart, component-stability,
disc-building and area hypotheses of the generic comparison are all proved
for these exact families. No extraction theorem, Hausdorffness hypothesis,
new representative selection or uniqueness premise is supplied here.

`stage_limit_uniqueness`, `base_limit_uniqueness` and
`trine_limit_uniqueness` are closed forms of the action: their full-building
carrier nonemptiness is constructed from the first configuration of the
given sequence. The `*_fullConverges_unique` theorems expose the same result
directly on the original `toFull` API.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeLimitUniqueness

open Floer Floer.V4 NativeInterface.V2 Extraction NativeStripConvergence
  NativeRetainedUnaryGeometry DiscFaceBuildings
  _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient OrdinaryStage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

section Stage

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ}
  {F : TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL) (s : Finset E)

/-- **The action for every original ordinary stage.** The exact original
native sequence has at most one designated stable-compactification limit.
The statement includes the empty stage and has no additional analytic or
nonemptiness premise. -/
theorem stage_limit_uniqueness :
    UnaryLimitUniqueness (stage_inputs G φ P s) (Stage.componentStable G φ P s)
      none (some s) := by
  exact unary_limit_uniqueness
    (ordinary_compactMassReadback G φ (stage := s) (A := P.data s))
    (sphereProductForm_isSymplectic (Dart E))
    (sphereProductInclusion_isometry (Dart E)).isEmbedding
    (sphereProductInclusion_isImmersion (Dart E))
    (twoPointCharts_sphereProduct (Dart E))
    (stage_inputs G φ P s) (Stage.componentStable G φ P s)
    (by
      intro j d
      cases j with
      | none => exact GraphCoefficients.graphVertexDisc_area_eq_pi_nativeMaslov G φ d
      | some s' => exact NativeGraphStage.disc_area_eq_pi_mul_maslov G φ s' d)
    (Option.some_ne_none s).symm

/-- **The original base pair `P(∅)`.** No nonempty-stage premise is used. -/
theorem base_limit_uniqueness :
    UnaryLimitUniqueness (stage_inputs G φ P ∅) (Stage.componentStable G φ P ∅)
      none (some ∅) :=
  stage_limit_uniqueness G φ P ∅

/-- The stage action on the literal published `toFull` map and original
class-stratified `StableCompactification` carrier. The carrier instance is
only the one required to write that existing API; the closed theorem above
constructs it from the supplied sequence. -/
theorem stage_fullConverges_unique
    [Nonempty (FullBuilding (Stage.geometry G φ P s) (Stage.boundaryStructure (E := E)))]
    (input output : mixedStageChord G (P.data s) s)
    (B : NativeInterface.RelativeClass (mixedStageLabels G))
    (u : ℕ → (Stage.geometry G φ P s).Configurations ![none,some s]
      (unaryInputs (Stage.geometry G φ P s) none (some s) input) output)
    (c c' : Floer.V2.StableCompactification (Stage.geometry G φ P s)
      (Stage.boundaryStructure (E := E)) (Stage.boundaryMaslov G φ) ![none,some s]
      (unaryInputs (Stage.geometry G φ P s) none (some s) input) output B)
    (hc : FullConverges (Stage.geometry G φ P s) (Stage.boundaryStructure (E := E))
      ![none,some s] (unaryInputs (Stage.geometry G φ P s) none (some s) input) output u
      ((assembledFaceBuildings (Stage.geometry G φ P s) (Stage.boundaryStructure (E := E))
        (Stage.boundaryMaslov G φ) (Stage.componentStable G φ P s)
        (stageDiscFaceBuilding G φ P s)).toFull 1 ![none,some s]
          (unaryInputs (Stage.geometry G φ P s) none (some s) input) output B c))
    (hc' : FullConverges (Stage.geometry G φ P s) (Stage.boundaryStructure (E := E))
      ![none,some s] (unaryInputs (Stage.geometry G φ P s) none (some s) input) output u
      ((assembledFaceBuildings (Stage.geometry G φ P s) (Stage.boundaryStructure (E := E))
        (Stage.boundaryMaslov G φ) (Stage.componentStable G φ P s)
        (stageDiscFaceBuilding G φ P s)).toFull 1 ![none,some s]
          (unaryInputs (Stage.geometry G φ P s) none (some s) input) output B c')) : c = c' :=
  stage_limit_uniqueness G φ P s input output B u c c' hc hc'

/-- The same literal `toFull` conclusion for the original base pair. -/
theorem base_fullConverges_unique
    [Nonempty (FullBuilding (Stage.geometry G φ P ∅) (Stage.boundaryStructure (E := E)))]
    (input output : mixedStageChord G (P.data ∅) ∅)
    (B : NativeInterface.RelativeClass (mixedStageLabels G))
    (u : ℕ → (Stage.geometry G φ P ∅).Configurations ![none,some ∅]
      (unaryInputs (Stage.geometry G φ P ∅) none (some ∅) input) output)
    (c c' : Floer.V2.StableCompactification (Stage.geometry G φ P ∅)
      (Stage.boundaryStructure (E := E)) (Stage.boundaryMaslov G φ) ![none,some ∅]
      (unaryInputs (Stage.geometry G φ P ∅) none (some ∅) input) output B)
    (hc : FullConverges (Stage.geometry G φ P ∅) (Stage.boundaryStructure (E := E))
      ![none,some ∅] (unaryInputs (Stage.geometry G φ P ∅) none (some ∅) input) output u
      ((assembledFaceBuildings (Stage.geometry G φ P ∅) (Stage.boundaryStructure (E := E))
        (Stage.boundaryMaslov G φ) (Stage.componentStable G φ P ∅)
        (stageDiscFaceBuilding G φ P ∅)).toFull 1 ![none,some ∅]
          (unaryInputs (Stage.geometry G φ P ∅) none (some ∅) input) output B c))
    (hc' : FullConverges (Stage.geometry G φ P ∅) (Stage.boundaryStructure (E := E))
      ![none,some ∅] (unaryInputs (Stage.geometry G φ P ∅) none (some ∅) input) output u
      ((assembledFaceBuildings (Stage.geometry G φ P ∅) (Stage.boundaryStructure (E := E))
        (Stage.boundaryMaslov G φ) (Stage.componentStable G φ P ∅)
        (stageDiscFaceBuilding G φ P ∅)).toFull 1 ![none,some ∅]
          (unaryInputs (Stage.geometry G φ P ∅) none (some ∅) input) output B c')) : c = c' :=
  stage_fullConverges_unique G φ P ∅ input output B u c c' hc hc'

end Stage

section Trine

variable {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
  (aL : JainFirst.Analysis.HilbertParameters)

/-- **The action for the exact retained local trine datum `F.data aL`.**
All analytic and geometric inputs are discharged for its original two
branes and complete chord carrier. -/
theorem trine_limit_uniqueness :
    UnaryLimitUniqueness (trine_inputs F aL) (Trine.componentStable F aL)
      false true := by
  exact unary_limit_uniqueness (trine_compactMassReadback (A := F.data aL))
    isSymplectic_trineProductForm trineSpatialInclusion_isometry.isEmbedding
    trineSpatialInclusion_isImmersion twoPointCharts_trineProduct
    (trine_inputs F aL) (Trine.componentStable F aL)
    (by
      intro side d
      cases side with
      | false => exact trineNativeBoundaryDisc_area_eq_pi_mul_maslov false d
      | true => exact trineNativeBoundaryDisc_area_eq_pi_mul_maslov true d)
    Bool.false_ne_true

/-- The local-trine action on the literal published assembled map and the
original integral class stratum. -/
theorem trine_fullConverges_unique
    [Nonempty (FullBuilding (Trine.geometry F aL) Trine.boundaryStructure)]
    (input output : HamiltonianChord (F.data aL) globalTrine globalEquators)
    (B : NativeInterface.RelativeClass (stripLabels globalTrine globalEquators))
    (u : ℕ → (Trine.geometry F aL).Configurations ![false,true]
      (unaryInputs (Trine.geometry F aL) false true input) output)
    (c c' : Floer.V2.StableCompactification (Trine.geometry F aL) Trine.boundaryStructure
      Trine.boundaryMaslov ![false,true]
      (unaryInputs (Trine.geometry F aL) false true input) output B)
    (hc : FullConverges (Trine.geometry F aL) Trine.boundaryStructure
      ![false,true] (unaryInputs (Trine.geometry F aL) false true input) output u
      ((assembledFaceBuildings (Trine.geometry F aL) Trine.boundaryStructure
        Trine.boundaryMaslov (Trine.componentStable F aL) (trineDiscFaceBuilding F aL)).toFull
          1 ![false,true] (unaryInputs (Trine.geometry F aL) false true input) output B c))
    (hc' : FullConverges (Trine.geometry F aL) Trine.boundaryStructure
      ![false,true] (unaryInputs (Trine.geometry F aL) false true input) output u
      ((assembledFaceBuildings (Trine.geometry F aL) Trine.boundaryStructure
        Trine.boundaryMaslov (Trine.componentStable F aL) (trineDiscFaceBuilding F aL)).toFull
          1 ![false,true] (unaryInputs (Trine.geometry F aL) false true input) output B c')) : c = c' :=
  trine_limit_uniqueness F aL input output B u c c' hc hc'

end Trine

end JainFirst.Unconditional.NativeLimitUniqueness
