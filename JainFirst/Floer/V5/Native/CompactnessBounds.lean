module

public import JainFirst.Floer.V5.Native.CompactnessCorners
import all JainFirst.Floer.V5.Native.CompactnessEnergy
import all JainFirst.Floer.V5_1.Energy
import all JainFirst.Floer.V5_1.Regularity
import all JainFirst.Floer.V5_1.Native

/-!
# Reduction to the exact V5.1 energy-control card

The conclusion of `energyControl_of_area_curvature_bounds` is the root's actual
`EnergyControl`, for the same native configurations and the same quotient index.
The support predicate of the root supplies compact support inside every component.
Signed curvature integrability follows from finite energy. The remaining input is
a uniform bound on actual symplectic area and absolute curvature cost. No energy
identity is an assumed field or premise.

Identifying these areas with the labelled class evaluations and proving their
uniform low-index bound remains open. This conditional theorem does not discharge
the `energy_control` card until its displayed inputs have been proved.
-/

public noncomputable section

open MeasureTheory Set TauCeti
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace JainFirst.Floer.V5_1.NativeCompactness

open V5

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g)
  (K : InteriorHamiltonians (E := E)) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (F : FlowData (V := V) (E := E))

/-- Compact support in the interior of every actual component, without restrictions
on the irrelevant values of K outside that component's disc. -/
def TreeCompactSupport {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : TreedMap (V := V) (E := E) X) : Prop :=
  ∀ v, ∃ C : Set ℂ, IsCompact C ∧ C ⊆ openDisc ∧
    ∀ w ∈ openDisc, w ∉ C → ∀ p,
      K.realPart _ (X ∘ u.shape.position v) (u.domain v) w p = 0 ∧
      K.imagPart _ (X ∘ u.shape.position v) (u.domain v) w p = 0

/-- Signed curvature integrability, required before estimating its absolute integral. -/
def TreeSignedCurvatureIntegrable {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : TreedMap (V := V) (E := E) X) : Prop :=
  ∀ v, IntegrableOn (fun w ↦ hamiltonianCurvature K _
    (X ∘ u.shape.position v) (u.domain v) w (closedExtension (u.map v) w)) openDisc

/-- Actual raw area, with zero area assigned to a disc-free Morse trajectory. -/
def rawArea : ∀ n X, RawConfiguration (V := V) (E := E) n X → ℝ
  | 0, _, u => treeArea u
  | 1, _, .inl u => treeArea u
  | 1, _, .inr _ => 0
  | _ + 2, _, u => treeArea u

/-- Actual raw signed curvature, with no contribution from pure Morse flow. -/
def rawCurvature : ∀ n X, RawConfiguration (V := V) (E := E) n X → ℝ
  | 0, _, u => treeCurvature K u
  | 1, _, .inl u => treeCurvature K u
  | 1, _, .inr _ => 0
  | _ + 2, _, u => treeCurvature K u

/-- Component support, read from the raw native configuration. -/
def RawCompactSupport : ∀ n X, RawConfiguration (V := V) (E := E) n X → Prop
  | 0, _, u => TreeCompactSupport K u
  | 1, _, .inl u => TreeCompactSupport K u
  | 1, _, .inr _ => True
  | _ + 2, _, u => TreeCompactSupport K u

/-- The root's interior-support condition supplies support for every raw native map. -/
theorem raw_compactSupport_of_interiorSupported (h : InteriorSupported D K)
    (n : ℕ) (X : Fin (n + 1) → Option V2.Label)
    (r : RawConfiguration (V := V) (E := E) n X) : RawCompactSupport K n X r := by
  cases n with
  | zero =>
    exact fun v ↦ component_compactSupport_of_interiorSupported D K h _ _ _
  | succ n => cases n with
    | zero => cases r with
      | inl u =>
        exact fun v ↦ component_compactSupport_of_interiorSupported D K h _ _ _
      | inr u => trivial
    | succ n =>
      exact fun v ↦ component_compactSupport_of_interiorSupported D K h _ _ _

/-- The signed curvature of every raw configuration is controlled by its actual cost. -/
theorem abs_rawCurvature_le_cost (n : ℕ) (X : Fin (n + 1) → Option V2.Label)
    (r : RawConfiguration (V := V) (E := E) n X) :
    |rawCurvature K n X r| ≤ (rawEnergyCost D K n X r).2 := by
  cases n with
  | zero => exact abs_treeCurvature_le_cost K r
  | succ n => cases n with
    | zero => cases r with
      | inl u => exact abs_treeCurvature_le_cost K u
      | inr u => simp [rawCurvature, rawEnergyCost]
    | succ n => exact abs_treeCurvature_le_cost K r

/-- Finite native energy and compact interior support prove signed integrability
on every component; it is not an additional analytic card. -/
theorem tree_signedCurvature_integrable {n : ℕ}
    {X : Fin (n + 1) → Option V2.Label}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    (u : TreeConfiguration D K φ F X x z) (hsupport : TreeCompactSupport K u.val) :
    TreeSignedCurvatureIntegrable K u.val := by
  intro v
  obtain ⟨C, hC, hCsub, hK⟩ := hsupport v
  exact (component_energy_and_curvature_integrable D K
    (X ∘ u.val.shape.position v) (u.val.domain v) (u.property.2.2.1 v).1
      hC hCsub hK (u.property.2.2.1 v).2.2.1).1

/-- The literal raw native energy satisfies the curvature identity and the root's
componentwise absolute-integrability guard. Pure trajectories are included. -/
theorem raw_energy_identity (n : ℕ) (X : Fin (n + 1) → Option V2.Label)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n)))
    (u : NativeConfiguration D K φ F n X x z)
    (hsupport : RawCompactSupport K n X (rawConfiguration D K φ F n X x z u)) :
    let r := rawConfiguration D K φ F n X x z u
    (rawEnergyCost D K n X r).1 = rawArea n X r - rawCurvature K n X r ∧
      RawCurvatureIntegrable K n X r := by
  cases n with
  | zero =>
    exact ⟨treeEnergy_eq_area_sub_curvature D K φ F u hsupport,
      fun v ↦ (tree_signedCurvature_integrable D K φ F u hsupport v).abs⟩
  | succ n => cases n with
    | zero => cases u with
      | inl u =>
        exact ⟨treeEnergy_eq_area_sub_curvature D K φ F u hsupport,
          fun v ↦ (tree_signedCurvature_integrable D K φ F u hsupport v).abs⟩
      | inr u => simp [rawConfiguration, rawEnergyCost, rawArea, rawCurvature,
          RawCurvatureIntegrable]
    | succ n =>
      exact ⟨treeEnergy_eq_area_sub_curvature D K φ F u hsupport,
        fun v ↦ (tree_signedCurvature_integrable D K φ F u hsupport v).abs⟩

/-- The actual native energy/curvature identity follows from the root's existing
support predicate, including its componentwise absolute-curvature-integrability guard. -/
theorem native_energy_identity (h : InteriorSupported D K)
    (n : ℕ) (X : Fin (n + 1) → Option V2.Label)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n)))
    (u : NativeConfiguration D K φ F n X x z) :
    let r := rawConfiguration D K φ F n X x z u
    (rawEnergyCost D K n X r).1 = rawArea n X r - rawCurvature K n X r ∧
      RawCurvatureIntegrable K n X r :=
  raw_energy_identity D K φ F n X x z u
    (raw_compactSupport_of_interiorSupported D K h n X _)

/-- Uniform actual-area and curvature-cost bounds imply the exact V5.1 card.
The open uniform bound concerns the same good low-index native representatives. -/
theorem energyControl_of_area_curvature_bounds (A : NativeAnalyticData D K φ F)
    (hsupport : InteriorSupported D K)
    (hbound : ∀ n X x z, ∃ B > (0 : ℝ),
      ∀ u : NativeConfiguration D K φ F (n + 1) X x z,
        GoodRepresentative D K φ F u →
        (quotientIndex D K φ F A u = 0 ∨ quotientIndex D K φ F A u = 1) →
        let r := rawConfiguration D K φ F (n + 1) X x z u
        |rawArea (n + 1) X r| ≤ B ∧ (rawEnergyCost D K (n + 1) X r).2 ≤ B) :
    EnergyControl D K φ F A := by
  intro n X x z
  obtain ⟨B, hB, hBbound⟩ := hbound n X x z
  refine ⟨2 * B, by positivity, fun u hgood hu ↦ ?_⟩
  obtain ⟨hidentity, hint⟩ := native_energy_identity D K φ F hsupport (n + 1) X x z u
  have hb := hBbound u hgood hu
  have hc := abs_rawCurvature_le_cost D K (n + 1) X
    (rawConfiguration D K φ F (n + 1) X x z u)
  refine ⟨hint, ?_, by linarith [hb.2]⟩
  rw [hidentity]
  exact (abs_sub _ _).trans (by linarith [hb.1, hb.2])

end JainFirst.Floer.V5_1.NativeCompactness
