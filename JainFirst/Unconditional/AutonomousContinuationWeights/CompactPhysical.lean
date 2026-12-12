module

public import JainFirst.Pairwise.OutgoingSelectedFrame
public import JainFirst.Unconditional.CylindricalEndBlocks.Characters
public import JainFirst.Unconditional.ContinuationBoundaryWeights.CompactPhysicalEndpointEvaluation
public import JainFirst.Floer.SplitProductIsolatedFactors
public import JainFirst.Floer.HamiltonianStationaryClassCore
import all JainFirst.Unconditional.ContinuationBoundaryWeights.CompactPhysicalEndpointEvaluation
import all JainFirst.Unconditional.ContinuationBoundaryWeights.FixedUpperSupport
import all JainFirst.Pairwise.NativeGraphBackground
import all JainFirst.Pairwise.NativeGraphStrips
import all JainFirst.Pairwise.NativeCylindricalEndGraphNormalization
import all JainFirst.Pairwise.NativeCylindricalEndWeightedImage

/-!
# Autonomous weights on the compact comparison pairs

The compact continuation evaluator uses the trace labels on both sides.
At an ordinary incoming end it differs from the original stage evaluation
by the normalization of the two chord caps. At the outgoing end one must
first transport the ordinary sphere member by the edge isotopy.
-/

public noncomputable section

open CategoryTheory Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.AutonomousContinuationWeights.Compact

open Floer Floer.V4 Floer.V4.UpperTransport Floer.SplitProduct
  JainFirst.Pairwise Pairwise.GraphCoefficients Pairwise.GraphTrace
  Pairwise.NativeCylindricalOriginalEnds CylindricalEndBlocks ContinuationBoundaryWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 120000

variable {V E K : Type} [Fintype E] [DecidableEq E] [Field K]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (e : E)
  (f : E → Kˣ)

local notation "σ" => sphereProductForm (Dart E)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "EndSup" i:max => nativeTraceEndUpperSupport hR hsmall e i
local notation "physical" i:max => compactPhysicalClassWeight G φ hR hsmall e i f rfl

/-- On the trace labels the native continuation inclusion reads exactly
the chosen strip representative, with both full ends. -/
theorem physical_autonomous (i : Finset E × Bool) (P : StripData σ)
    {x y : HamiltonianChord P G.vertexConstraint (EndSup i)} (u : Strip P x y) :
    u.toContinuation.map = u.map ∧
    (∀ t, u.toContinuation.map (chordStart,t) = y.val t ∧
      u.toContinuation.map (chordFinish,t) = x.val t) ∧
    (physical i) u.toContinuation.polygonClass =
      stripWeight f (-nativeTraceEndPolygonDegrees G φ hR hsmall e
        (nativeTraceEndPairClassMap G hR hsmall e i u.polygonClass)) := by
  refine ⟨rfl,fun t ↦ ⟨u.atOutput t,u.atInput t⟩,?_⟩
  rw [Strip.toContinuation_polygonClass]
  rfl

/-- Every nonstationary representative gives the installed orbit weight. -/
theorem physical_orbit (i : Finset E × Bool) (P : StripData σ)
    {x y : HamiltonianChord P G.vertexConstraint (EndSup i)}
    (u : Strip P x y) (hu : u.Nonstationary) :
    (physical i) u.toContinuation.polygonClass =
      stripWeight f (-nativeTraceEndModuliEvaluation G φ hR hsmall e P i
        (Quotient.mk (stripTranslation x y) ⟨u,hu⟩ : StripModuli x y)) :=
  (physical_autonomous G φ hR hsmall e f i P u).2.2

/-- The diagonal has no translation orbit. Both chord paths coincide and
the two units cancel for any prescribed cap normalization. -/
theorem physical_stationary (i : Finset E × Bool) (P : StripData σ)
    {x y : HamiltonianChord P G.vertexConstraint (EndSup i)}
    (u : Strip P x y) (hu : ¬ u.Nonstationary)
    (g : HamiltonianChord P G.vertexConstraint (EndSup i) → Kˣ) :
    x = y ∧ (physical i) u.toContinuation.polygonClass = 1 ∧
    g y * (physical i) u.toContinuation.polygonClass * (g x)⁻¹ = 1 := by
  have hs := (stationaryStrip_iff_not_nonstationary P u).mpr hu
  have hxy : x = y := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    exact (hs (chordStart,t)).symm.trans (u.atOutput t)
  have hw : (physical i) u.toContinuation.polygonClass = 1 := by
    rw [(physical_autonomous G φ hR hsmall e f i P u).2.2,
      stationaryStrip_polygonClass_zero u hs, map_zero, map_zero, neg_zero]
    simp [stripWeight]
  exact ⟨hxy,hw,by rw [hw,hxy,mul_one,mul_inv_cancel]⟩

/-- Both incoming stages, including the empty torus stage, use the same
trace normalization on every native strip, even a stationary one. -/
theorem ordinary_incoming (s : Finset E) (P : StripData σ)
    {x y : HamiltonianChord P G.vertexConstraint (edgeStage s)} (u : Strip P x y) :
    let g := nativeTraceEndFalseNormalizationGauge G φ hR hsmall e P s
    (physical (s,false)) u.toContinuation.polygonClass =
      stripWeight f (g y) * stageStripWeight G φ f u * (stripWeight f (g x))⁻¹ := by
  intro g
  rw [(physical_autonomous G φ hR hsmall e f (s,false) P u).2.2]
  exact stripWeight_neg_of_gauge f
    ((exists_nativeTraceEndFalse_normalizationGauge G φ hR hsmall e P s).choose_spec u)

variable (s : Finset E) (P : StripData (sphereProductForm (Dart E)))

local notation "A" => outgoingIsotopy hR hsmall e P
local notation "i₀" => endIndex e s 0
local notation "B" => upperFrameData A P hσ
local notation "OldChord" => HamiltonianChord P G.vertexConstraint (edgeStage (insert e s))
local notation "NewChord" => HamiltonianChord B G.vertexConstraint (EndSup i₀)

/-- Comparison with the ordinary sphere matrix at the inserted stage.
The inverse orbit map covers every physical nonstationary representative.
Its generator map and its forward representative formula come from the
same edge motion. The sign of the cap is reversed because the graph
exponent is the negative of the degree. -/
theorem ordinary_outgoing :
    ∃ (r : OldChord ≃ NewChord) (g : OldChord → E → ℤ),
      (∀ x t, (r x).val t = nativeTraceEdgeEndHomotopy hR hsmall e (t,x.val t)) ∧
      ∀ x y, ∃ m : StripModuli x y ≃ₜ StripModuli (r x) (r y),
        (∀ u : {u : Strip P x y // u.Nonstationary},
          ∃ v : {v : Strip B (r x) (r y) // v.Nonstationary},
            m (Quotient.mk (stripTranslation x y) u) =
              Quotient.mk (stripTranslation (r x) (r y)) v ∧
            ∀ z, v.val.map z = nativeTraceEdgeEndHomotopy hR hsmall e (z.2,u.val.map z)) ∧
        ∀ (v : Strip B (r x) (r y)) (hv : v.Nonstationary),
          (physical i₀) v.toContinuation.polygonClass =
            stripWeight f (-g y) *
              stripWeight f (stageModuliExponent G φ
                (m.symm (Quotient.mk (stripTranslation (r x) (r y)) ⟨v,hv⟩))) *
              (stripWeight f (-g x))⁻¹ := by
  obtain ⟨r,g,hr,hg⟩ := outgoing_graph_exponents_with_representatives G φ hR hsmall e s P
  refine ⟨r,g,hr,fun x y ↦ ?_⟩
  obtain ⟨m,hm,h⟩ := hg x y
  refine ⟨m,hm,fun v hv ↦ ?_⟩
  let q : StripModuli (r x) (r y) :=
    Quotient.mk (stripTranslation (r x) (r y)) ⟨v,hv⟩
  have he := h (m.symm q)
  rw [m.apply_symm_apply] at he
  have hc : nativeTraceEndModuliEvaluation G φ hR hsmall e B i₀ q -
      (-stageModuliExponent G φ (m.symm q)) = -g x - -g y := by
    calc
      _ = -(-nativeTraceEndModuliEvaluation G φ hR hsmall e B i₀ q -
          stageModuliExponent G φ (m.symm q)) := by abel
      _ = _ := by rw [he]; abel
  rw [physical_orbit G φ hR hsmall e f i₀ B v hv]
  simpa only [neg_neg] using stripWeight_neg_of_gauge f hc

end JainFirst.Unconditional.AutonomousContinuationWeights.Compact
