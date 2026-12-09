module

public import JainFirst.Floer.V5.GeometricPremises
public import JainFirst.TiltedTorusEmbeddings
import all JainFirst.Floer.V5.Geometry
import all JainFirst.Floer.V5.GeometricPremises
import all JainFirst.TiltedTorusEmbeddings

/-!
# The TILT discharge for the hybrid root

The map-level TILT theorem already supplies the actual embedding differentials.
Only the order of the two summands and the vacuous vertex-edge intersection need
adaptation. No regularity or transversality premise is added to the TILT theorem.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace JainFirst.Floer.V5_1

open V5

/-- The new TILT theorem discharges all placed-torus premises under the root's disjointness.
The resulting numbering and placement are the ones used in the rest of the construction. -/
theorem exists_tiltedTorusPremises {V E : Type} [Fintype V] [Fintype E]
    (G : Graph V E) (hc : G.Cubic) (hlo : G.Loopless)
    (hd : ¬ (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty) :
    ∃ (φ : ∀ v, Fin 3 ≃ G.Incident v) (s : Dart E → ℝ),
      TiltedTorusPremises G φ
        (JainFirst.TiltedTorus.productRotation
          (fun d ↦ JainFirst.TiltedTorus.slopeRotation (s d))) := by
  obtain ⟨φ, s, _, hfv, hfe, hcv, hce, htv, hte, hiso, hω, hJ⟩ :=
    JainFirst.TiltedTorus.exists_tiltedTorus_transverse G hc hlo 1 zero_lt_one
  let g : TorusPlacement E :=
    JainFirst.TiltedTorus.productRotation (fun d ↦ JainFirst.TiltedTorus.slopeRotation (s d))
  refine ⟨φ, s, hiso, hJ, hω, hfv, hfe, hcv, hce, ?_⟩
  have hp (X : V2.Label) (p : braneSpace V E X) :
      placedParam G φ g X p ∈ placedLabels G g X := by
    rw [← range_placedParam G φ g X]
    exact mem_range_self p
  intro X Y hXY p q hpq
  cases X <;> cases Y
  · exact (hXY rfl).elim
  · exact (hd ⟨placedParam G φ g .vertex p, hp .vertex p,
      hpq ▸ hp .edge q⟩).elim
  · exact htv p q hpq
  · exact (hd ⟨placedParam G φ g .edge p, hpq ▸ hp .vertex q,
      hp .edge p⟩).elim
  · exact (hXY rfl).elim
  · exact hte p q hpq
  · intro y
    obtain ⟨⟨a, b⟩, hab⟩ := htv q p hpq.symm y
    refine ⟨(b, a), ?_⟩
    exact (add_comm _ _).trans hab
  · intro y
    obtain ⟨⟨a, b⟩, hab⟩ := hte q p hpq.symm y
    refine ⟨(b, a), ?_⟩
    exact (add_comm _ _).trans hab
  · exact (hXY rfl).elim

end JainFirst.Floer.V5_1
