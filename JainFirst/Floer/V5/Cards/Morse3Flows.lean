module

public import JainFirst.Floer.V5.Cards.Morse3Spheres
public import JainFirst.Floer.V5.Cards.Morse2Adapted
import all JainFirst.Floer.V5.Geometry
import all JainFirst.Floer.V5.GeometricPremises
import all JainFirst.Floer.V5.Cards.MorseFlows
import all JainFirst.Floer.V5.BraneParameters
import all JainFirst.Floer.V2.GraphCountConstruction
import all JainFirst.Floer.V5.FlowMorseBreaking
import all TauCeti.Geometry.Manifold.ModelTransport.Boundaryless
import all TauCeti.Geometry.Manifold.Morse.PseudoGradient.ModelTransport
import all Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# One common flow datum with explicit edge and torus models

Choose the sphere sums for the edge and torus supports and retain a generic admissible
Morse function on the vertex support. One common autonomous datum satisfies smoothness,
the exact metric equations, coherence and adaptedness on all supports. On the edge and
torus supports it also satisfies Morse--Smale transversality, uniqueness at index zero,
and the minimum-slice pairing, for this same datum.

The vertex support is explicitly excluded from those last three conclusions. Its RP³
Morse--Smale model and smooth identification are still required for the full MOR3 card.
-/

public noncomputable section

open Bundle Function Set TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V5.Morse3

variable {V E : Type} [Fintype V] [Fintype E]

local instance (X : V2.Label) :
    CompactSpace (BoundarylessModel (braneModel V E X) (braneSpace V E X)) :=
  (BoundarylessModel.homeomorph (braneModel V E X) (braneSpace V E X)).compactSpace

local instance (X : V2.Label) :
    T2Space (BoundarylessModel (braneModel V E X) (braneSpace V E X)) :=
  (BoundarylessModel.homeomorph (braneModel V E X) (braneSpace V E X)).t2Space

local instance : ChartedSpace (braneChartSpace V E .torus) (Dart E → Metric.sphere (0 : ℂ) 1) :=
  inferInstanceAs (ChartedSpace (braneChartSpace V E .torus) (braneSpace V E .torus))

/-- The explicit sphere models coexist on one actual V5.1 flow datum. The vertex
support has adaptedness, but its Morse--Smale and unique-index-zero conclusions remain open. -/
theorem exists_common_sphere_flows (v : UnitSphere) (w : Circle) :
    ∃ (m : MorseData V E) (F : FlowData (V := V) (E := E)),
      m.function .edge = sphereSum (ι := E) v ∧
      m.minimum .edge = (fun _ : E ↦ -v) ∧
      m.function .torus = sphereSum (ι := Dart E) w ∧
      m.minimum .torus = (fun _ : Dart E ↦ -w) ∧
      MorseAdmissible m ∧ SmoothFlows F ∧ V5_1.FlowCoherence F ∧
      (∀ {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g),
        D.morse = m → MorseFlows D F) ∧
      (∀ X : V2.Label, BoundarylessModel.IsAdaptedPseudoGradient (braneModel V E X)
        (m.function X) (pureSupportVector F X)) ∧
      ∀ X : V2.Label, X ≠ .vertex →
        (∀ p, mfderiv (braneModel V E X) 𝓘(ℝ) (m.function X) p = 0 →
          manifoldMorseIndex (braneModel V E X) (m.function X) p = 0 → p = m.minimum X) ∧
        ∃ hA : IsAdaptedPseudoGradient
          (m.function X ∘ (BoundarylessModel.homeomorph
            (braneModel V E X) (braneSpace V E X)).symm)
          (BoundarylessModel.transportVectorField (braneModel V E X) (pureSupportVector F X)),
          hA.IsMorseSmale ∧
          ∀ q : braneSpace V E X,
            mfderiv (braneModel V E X) 𝓘(ℝ) (m.function X) q = 0 →
            manifoldMorseIndex (braneModel V E X) (m.function X) q = 1 →
            ∃ σ : hA.morseTrajectorySlice q (m.minimum X) →
                hA.morseTrajectorySlice q (m.minimum X),
              Involutive σ ∧ ∀ u, σ u ≠ u := by
  let : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
  obtain ⟨m₀, hm₀⟩ := exists_morseAdmissible (V := V) (E := E)
  obtain ⟨bV, AV, hAV, hbV⟩ := exists_metric_adapted_pseudoGradient (hm₀ .vertex).1
  obtain ⟨hfE, hminE, hcE, huE, bE, AE, hbE, hAE, hsE, _⟩ :=
    sphere_product_model (n := 2) (ι := E) (by decide) v
  obtain ⟨hfT, hminT, hcT, huT, bT, AT, hbT, hAT, hsT, _⟩ :=
    sphere_product_model (n := 1) (ι := Dart E) (by decide) w
  let m : MorseData V E :=
    { function := fun X ↦ match X with
        | .vertex => m₀.function .vertex
        | .edge => sphereSum (ι := E) v
        | .torus => sphereSum (ι := Dart E) w
      minimum := fun X ↦ match X with
        | .vertex => m₀.minimum .vertex
        | .edge => fun _ ↦ -v
        | .torus => fun _ ↦ -w }
  let A : ∀ X : V2.Label, (p : braneSpace V E X) → TangentSpace (braneModel V E X) p
    | .vertex => AV
    | .edge => AE
    | .torus => AT
  let b : BraneMetrics V E
    | .vertex => bV
    | .edge => bE
    | .torus => bT
  have hm : MorseAdmissible m := by
    intro X
    cases X
    · exact hm₀ .vertex
    · exact ⟨hfE, mem_criticalPoints_iff_mfderiv_eq_zero.2 hcE, hminE⟩
    · exact ⟨hfT, mem_criticalPoints_iff_mfderiv_eq_zero.2 hcT, hminT⟩
  have hA (X : V2.Label) : BoundarylessModel.IsAdaptedPseudoGradient (braneModel V E X)
      (m.function X) (A X) := by
    cases X
    · exact hAV
    · exact hAE
    · exact hAT
  have hb (X : V2.Label) (p : braneSpace V E X) (z : TangentSpace (braneModel V E X) p) :
      (b X).inner p (A X p) z = -(mfderiv (braneModel V E X) 𝓘(ℝ) (m.function X) p z) := by
    cases X
    · exact hbV p z
    · exact hbE p z
    · exact hbT p z
  have hu (X : V2.Label) (hX : X ≠ .vertex) :
      ∀ p, mfderiv (braneModel V E X) 𝓘(ℝ) (m.function X) p = 0 →
        manifoldMorseIndex (braneModel V E X) (m.function X) p = 0 → p = m.minimum X := by
    cases X
    · exact (hX rfl).elim
    · exact huE
    · exact huT
  have hs (X : V2.Label) (hX : X ≠ .vertex) : (hA X).IsMorseSmale := by
    cases X
    · exact (hX rfl).elim
    · exact hsE
    · exact hsT
  let F := supportFlowData A
  refine ⟨m, F, rfl, rfl, rfl, rfl, hm, ?_,
    supportFlowData_coherent A, ?_, fun X ↦ hA X, ?_⟩
  · refine ⟨fun X ↦ (hA _).contMDiff, ?_⟩
    intro n X S p
    exact (hA _).contMDiff.comp contMDiff_snd
  · intro G g D hD
    refine ⟨fun X ↦ (b X).inner, fun X ↦ (b X).contMDiff,
      fun X ↦ (b X).symm, fun X ↦ (b X).pos, ?_, ?_⟩
    · intro X p z
      change (b (V2.decoration X)).inner p (A (V2.decoration X) p) z =
        -mvfderiv (braneModel V E (V2.decoration X)) (D.morse.function _) p z
      rw [hD]
      exact hb (V2.decoration X) p z
    · intro n X S p
      refine ⟨1, zero_lt_one, fun _ _ a z ↦ ?_⟩
      change (b (V2.decoration (S.left X p))).inner a
        (A (V2.decoration (S.left X p)) a) z =
        -mvfderiv (braneModel V E (V2.decoration (S.left X p))) (D.morse.function _) a z
      rw [hD]
      exact hb (V2.decoration (S.left X p)) a z
  · intro X hX
    refine ⟨hu X hX, hA X, hs X hX, fun q hq hi ↦ ?_⟩
    exact minimum_morseTrajectorySlice_pairing (F := F) (X := some X) hm (hA X) (hs X hX)
      (hu X hX) hq hi

end JainFirst.Floer.V5.Morse3
