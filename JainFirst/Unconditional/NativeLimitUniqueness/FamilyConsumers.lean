module

public import JainFirst.Unconditional.NativeLimitUniqueness.Consumer
public import JainFirst.Unconditional.NativeLimitUniqueness.Reading
public import JainFirst.Unconditional.DiscFaceBuildings.Main
public import JainFirst.Unconditional.NativeStripConvergence.SphereCharts
public import JainFirst.Pairwise.GraphVertexNativeEnergy
public import JainFirst.Pairwise.GraphStageNativeMaslov
public import JainFirst.GraphNativeStripConcentration
public import JainFirst.Pairwise.TrineHeightSelectedProfiles

/-!
# Uniqueness for the paper families on the actual native convergence API

These theorems discharge the uniqueness conjunct of
`Gluing.FibreConvergence` for every original ordinary stage, its empty-stage
base pair, and the retained local trine datum. The two native convergence
witnesses may choose different configuration lifts. All analytic premises
are proved for the original family data, and the closed contracts obtain
carrier nonemptiness from the original moduli sequence.

The native positive-end-first parameter order is retained: paper `x → y`
corresponds to `input := y`, `output := x` on the same physical strip and
oriented class. No matrix convention or coefficient weight is changed by
these uniqueness statements.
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

/-- The actual native-convergence uniqueness contract for every ordinary
stage, including the empty stage, with no additional analytic premise. -/
theorem stage_nativeConv_uniqueness :
    UnaryNativeLimitUniqueness (stage_inputs G φ P s) (Stage.componentStable G φ P s)
      none (some s) := by
  exact unary_nativeConv_uniqueness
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

/-- The original empty-stage base pair on the native-convergence API. -/
theorem base_nativeConv_uniqueness :
    UnaryNativeLimitUniqueness (stage_inputs G φ P ∅) (Stage.componentStable G φ P ∅)
      none (some ∅) :=
  stage_nativeConv_uniqueness G φ P ∅

/-- Direct uniqueness on the literal published ordinary-stage assembled
building assignment and original full-chord, integral-class carrier. -/
theorem stage_nativeConv_unique
    [Nonempty (FullBuilding (Stage.geometry G φ P s) (Stage.boundaryStructure (E := E)))]
    (input output : mixedStageChord G (P.data s) s)
    (B : NativeInterface.RelativeClass (mixedStageLabels G))
    (seq : ℕ → (Stage.geometry G φ P s).OneDimensionalPolygons ![none,some s]
      (unaryInputs (Stage.geometry G φ P s) none (some s) input) output B)
    (c c' : Floer.V2.StableCompactification (Stage.geometry G φ P s)
      (Stage.boundaryStructure (E := E)) (Stage.boundaryMaslov G φ) ![none,some s]
      (unaryInputs (Stage.geometry G φ P s) none (some s) input) output B)
    (hc : Gluing.nativeConv
      (assembledFaceBuildings (Stage.geometry G φ P s) (Stage.boundaryStructure (E := E))
        (Stage.boundaryMaslov G φ) (Stage.componentStable G φ P s)
        (stageDiscFaceBuilding G φ P s)) ![none,some s]
      (unaryInputs (Stage.geometry G φ P s) none (some s) input) output B seq c)
    (hc' : Gluing.nativeConv
      (assembledFaceBuildings (Stage.geometry G φ P s) (Stage.boundaryStructure (E := E))
        (Stage.boundaryMaslov G φ) (Stage.componentStable G φ P s)
        (stageDiscFaceBuilding G φ P s)) ![none,some s]
      (unaryInputs (Stage.geometry G φ P s) none (some s) input) output B seq c') : c = c' :=
  stage_nativeConv_uniqueness G φ P s input output B seq c c' hc hc'

/-- Direct uniqueness for the literal original base pair. -/
theorem base_nativeConv_unique
    [Nonempty (FullBuilding (Stage.geometry G φ P ∅) (Stage.boundaryStructure (E := E)))]
    (input output : mixedStageChord G (P.data ∅) ∅)
    (B : NativeInterface.RelativeClass (mixedStageLabels G))
    (seq : ℕ → (Stage.geometry G φ P ∅).OneDimensionalPolygons ![none,some ∅]
      (unaryInputs (Stage.geometry G φ P ∅) none (some ∅) input) output B)
    (c c' : Floer.V2.StableCompactification (Stage.geometry G φ P ∅)
      (Stage.boundaryStructure (E := E)) (Stage.boundaryMaslov G φ) ![none,some ∅]
      (unaryInputs (Stage.geometry G φ P ∅) none (some ∅) input) output B)
    (hc : Gluing.nativeConv
      (assembledFaceBuildings (Stage.geometry G φ P ∅) (Stage.boundaryStructure (E := E))
        (Stage.boundaryMaslov G φ) (Stage.componentStable G φ P ∅)
        (stageDiscFaceBuilding G φ P ∅)) ![none,some ∅]
      (unaryInputs (Stage.geometry G φ P ∅) none (some ∅) input) output B seq c)
    (hc' : Gluing.nativeConv
      (assembledFaceBuildings (Stage.geometry G φ P ∅) (Stage.boundaryStructure (E := E))
        (Stage.boundaryMaslov G φ) (Stage.componentStable G φ P ∅)
        (stageDiscFaceBuilding G φ P ∅)) ![none,some ∅]
      (unaryInputs (Stage.geometry G φ P ∅) none (some ∅) input) output B seq c') : c = c' :=
  stage_nativeConv_unique G φ P ∅ input output B seq c c' hc hc'

end Stage

section Trine

variable {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
  (aL : JainFirst.Analysis.HilbertParameters)

/-- The retained local trine datum has unique designated native limits,
including comparisons that use different lifts of its original moduli points. -/
theorem trine_nativeConv_uniqueness :
    UnaryNativeLimitUniqueness (trine_inputs F aL) (Trine.componentStable F aL)
      false true := by
  exact unary_nativeConv_uniqueness (trine_compactMassReadback (A := F.data aL))
    isSymplectic_trineProductForm trineSpatialInclusion_isometry.isEmbedding
    trineSpatialInclusion_isImmersion twoPointCharts_trineProduct
    (trine_inputs F aL) (Trine.componentStable F aL)
    (by
      intro side d
      cases side with
      | false => exact trineNativeBoundaryDisc_area_eq_pi_mul_maslov false d
      | true => exact trineNativeBoundaryDisc_area_eq_pi_mul_maslov true d)
    Bool.false_ne_true

/-- Direct local-trine uniqueness on the literal published assembled
building assignment and original integral class stratum. -/
theorem trine_nativeConv_unique
    [Nonempty (FullBuilding (Trine.geometry F aL) Trine.boundaryStructure)]
    (input output : HamiltonianChord (F.data aL) globalTrine globalEquators)
    (B : NativeInterface.RelativeClass (stripLabels globalTrine globalEquators))
    (seq : ℕ → (Trine.geometry F aL).OneDimensionalPolygons ![false,true]
      (unaryInputs (Trine.geometry F aL) false true input) output B)
    (c c' : Floer.V2.StableCompactification (Trine.geometry F aL) Trine.boundaryStructure
      Trine.boundaryMaslov ![false,true]
      (unaryInputs (Trine.geometry F aL) false true input) output B)
    (hc : Gluing.nativeConv
      (assembledFaceBuildings (Trine.geometry F aL) Trine.boundaryStructure
        Trine.boundaryMaslov (Trine.componentStable F aL) (trineDiscFaceBuilding F aL))
      ![false,true] (unaryInputs (Trine.geometry F aL) false true input) output B seq c)
    (hc' : Gluing.nativeConv
      (assembledFaceBuildings (Trine.geometry F aL) Trine.boundaryStructure
        Trine.boundaryMaslov (Trine.componentStable F aL) (trineDiscFaceBuilding F aL))
      ![false,true] (unaryInputs (Trine.geometry F aL) false true input) output B seq c') : c = c' :=
  trine_nativeConv_uniqueness F aL input output B seq c c' hc hc'

end Trine

end JainFirst.Unconditional.NativeLimitUniqueness
