module

public import JainFirst.Pairwise.NativeOrdinaryTwistedEquationGeometry
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Pairwise.OrdinaryStagePreglueSection
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube
import all JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSourcePlanes

/-!
# Joint continuity of the original ordinary-stage tube after its retained twist

The original model charts need not vary continuously at their moving centres.
The already retained exterior-corner twist removes that choice from the physical
readout.  The resulting tube is continuous jointly in the original neck, the
whole compactified square, and its displacement.  This uses the given preglue
and transport matrices, including at the empty stage, and makes no new choice of
frame, chart, radius, strip or correction.
-/

@[expose] public noncomputable section

open Function Manifold Matrix Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.NativeOrdinaryCoherentContinuity

open Floer Floer.V4 NativeInterface.V2 OrdinaryStagePreglue
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageGluing.Frames.NeckContinuity
open NativeOrdinaryTwistedSpliceSource

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  (W : RetainedFrames G φ hw u v)

local notation "D" => Dart E
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Pt" => D → UnitSphere
local notation "Square" => ChordInterval × ChordInterval
local notation "q₀" => ((chordStart, chordStart) : Square)
local notation "T" R:max => W.frames.transport (R : ℝ) (Subtype.property R)
local notation "B" R:max => W.restored (R : ℝ) (Subtype.property R)

private theorem core_eq_of_maps {m n : MixedStageCompatibleCoreMap G stage}
    (h : m.map = n.map) : m = n := by
  cases m
  cases n
  cases h
  rfl

private theorem sphereTransport_eq_of_matrices {U : C(Square, UnitSphere)}
    {l r : SphereStripTransport U} (h : ∀ q : Square, l.matrix q = r.matrix q) : l = r := by
  have hm : l.matrix = r.matrix := ContinuousMap.ext h
  cases l
  cases r
  cases hm
  rfl

private theorem transport_eq_of_matrices {U : C(Square, Pt)}
    {l r : StripProductTransport U}
    (h : ∀ d : D, ∀ q : Square, (l.coords d).matrix q = (r.coords d).matrix q) : l = r := by
  have hc : l.coords = r.coords := funext fun d ↦ sphereTransport_eq_of_matrices (h d)
  cases l
  cases r
  cases hc
  rfl

/-- The retained coefficient tube has exactly the original core, axes and
transport matrices.  Its radius and region are not replaced. -/
theorem restored_compactTube_eq_neckCore (R : NeckRay W) :
    (B R).coefficientSection.tube.compactTube =
      mixedStageCompatibleCoreSpatialCompactTube G φ W.axes (neckCore W R) (T R) := by
  rw [(B R).coefficientSection.compactTube_eq]
  let m := FullPhysicalPreglue.core G ((B R).construction.physical G φ P)
  have hm : m = neckCore W R := core_eq_of_maps (W.restored_map R.val R.property)
  have ha : (B R).auxiliaryAxes = W.axes := (W.restored_framed R.val R.property).1
  suffices hh : ∀ (m n : MixedStageCompatibleCoreMap G stage) (a b : D → Vec3)
      (L : StripProductTransport (m.straightened a)) (K : StripProductTransport (n.straightened b)),
      m = n → a = b → (∀ d q, (L.coords d).matrix q = (K.coords d).matrix q) →
      mixedStageCompatibleCoreSpatialCompactTube G φ a m L =
        mixedStageCompatibleCoreSpatialCompactTube G φ b n K from
    hh m (neckCore W R) (B R).auxiliaryAxes W.axes (B R).transport (T R) hm ha
      (W.restored_transport R.val R.property)
  intro m n a b L K hmn hab hMatrix
  subst n
  subst b
  cases transport_eq_of_matrices hMatrix
  rfl

/-- Joint physical readout after the already selected corner twist.
This is the same tube on its entire original displacement domain. -/
theorem continuous_twisted_compactTube (hW : NeckContinuousFrames W) :
    Continuous (fun p : NeckRay W × (Square × Fibre) ↦
      (B p.1).coefficientSection.tube.compactTube
        (p.2.1, cornerTwist (T p.1) p.2.2)) := by
  have hU : Continuous (fun p : NeckRay W × Square ↦
      (neckCore W p.1).straightened W.axes p.2) :=
    continuous_straightened_family (neckCore W) W.axes hW.map
  have hDir : Continuous (fun p : NeckRay W × (Square × Fibre) ↦
      fun d : D ↦ (T p.1).matrixMap p.2.1 d *ᵥ
        (((T p.1).matrixMap q₀ d)ᵀ *ᵥ
          sphereRawTangent (output.val chordStart d) (p.2.2 d))) := by
    apply continuous_pi
    intro d
    have ht : Continuous (fun p : NeckRay W × (Square × Fibre) ↦
        sphereRawTangent (output.val chordStart d) (p.2.2 d)) := by
      let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap.comp
        (mfderiv (𝓡 2) 𝓘(ℝ, Vec3) (fun x : UnitSphere ↦ (x : Vec3))
          (output.val chordStart d))
      exact L.continuous.comp ((continuous_apply d).comp (continuous_snd.comp continuous_snd))
    exact ((hW.matrix d).comp continuous_fst |>.eval (continuous_fst.comp continuous_snd)).matrix_mulVec
      (((hW.matrix d).comp continuous_fst |>.eval continuous_const).matrix_transpose.matrix_mulVec ht)
  have hPhys : Continuous (fun p : NeckRay W × (Square × Fibre) ↦
      mixedStageRawTube G φ W.axes (p.2.1.2 : ℝ)
        ((neckCore W p.1).straightened W.axes p.2.1)
        (fun d : D ↦ (T p.1).matrixMap p.2.1 d *ᵥ
          (((T p.1).matrixMap q₀ d)ᵀ *ᵥ sphereRawTangent (output.val chordStart d) (p.2.2 d)))) :=
    (contMDiff_mixedStageRawTube G φ W.axes).continuous.comp
      ((continuous_subtype_val.comp (continuous_snd.comp (continuous_fst.comp continuous_snd))).prodMk
        ((hU.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk hDir))
  refine hPhys.congr fun p ↦ ?_
  rw [restored_compactTube_eq_neckCore φ W p.1, mixedStageCompatibleCoreSpatialCompactTube]
  apply congrArg (mixedStageRawTube G φ W.axes (p.2.1.2 : ℝ)
    ((neckCore W p.1).straightened W.axes p.2.1))
  funext d
  exact (arbitraryMatrix_direction_twist W p.1 ((T p.1).matrixMap p.2.1) p.2.2 d).symm

end JainFirst.Pairwise.NativeOrdinaryCoherentContinuity
