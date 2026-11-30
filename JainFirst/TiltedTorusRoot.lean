module

public import JainFirst.TiltedTorusEmbeddings
public import JainFirst.TiltedTorusCounts
public import JainFirst.Floer.V5.GeometricPremises
import all JainFirst.Floer.V5.Geometry
import all JainFirst.Floer.V5.BraneParameters
import all JainFirst.Floer.V5.Coefficients
import all JainFirst.Floer.V5.GeometricPremises
import all JainFirst.TiltedTorusTransport
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The tilted torus premises of the hybrid root

The geometric construction supplies the exact existing V5 predicate. The root's
contradiction hypothesis makes the vertex--edge case vacuous; all four ordered cases
involving the torus use the proved embedding transversality. Disc transport has no
disjointness hypothesis. The moved index is the root's existing transported Maslov pairing.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold

namespace JainFirst.TiltedTorus

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

omit [Fintype V] in
private theorem vertex_edge_no_equal (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (hdis : ¬ (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty)
    (p : V → TrineLevel) (q : E → UnitSphere) :
    vertexBraneParam G φ p ≠ edgeBraneParam q := by
  intro hpq
  apply hdis
  refine ⟨vertexBraneParam G φ p, ?_, ?_⟩
  · rw [← range_vertexBraneParam G φ]
    exact mem_range_self p
  · rw [hpq, ← range_edgeBraneParam]
    exact mem_range_self q

/-- The hybrid root's exact placement predicate is realized by arbitrarily small rotations.
Disjointness is used only for its vertex--edge clause; both torus clauses are unconditional. -/
theorem exists_tiltedTorusPremises (hc : G.Cubic) (hG : G.Loopless)
    (hdis : ¬ (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (φ : ∀ v, Fin 3 ≃ G.Incident v) (s : Dart E → ℝ),
      (∀ d, |s d| < ε) ∧
      V5.TiltedTorusPremises G φ (productRotation (fun d ↦ slopeRotation (s d))) := by
  obtain ⟨φ, s, hs, hfv, hfe, hcv, hce, htv, hte, hiso, hω, hJ⟩ :=
    exists_tiltedTorus_transverse G hc hG ε hε
  refine ⟨φ, s, hs, hiso, hJ, hω, hfv, hfe, hcv, hce, ?_⟩
  intro X Y hXY p q hpq
  cases X <;> cases Y
  · exact False.elim (hXY rfl)
  · exact False.elim (vertex_edge_no_equal G φ hdis p q hpq)
  · exact htv p q hpq
  · exact False.elim (vertex_edge_no_equal G φ hdis q p hpq.symm)
  · exact False.elim (hXY rfl)
  · exact hte p q hpq
  · intro c
    obtain ⟨⟨a, b⟩, hab⟩ := htv q p hpq.symm c
    refine ⟨(b, a), ?_⟩
    exact (add_comm _ _).trans hab
  · intro c
    obtain ⟨⟨a, b⟩, hab⟩ := hte q p hpq.symm c
    refine ⟨(b, a), ?_⟩
    exact (add_comm _ _).trans hab
  · exact False.elim (hXY rfl)

omit [Fintype V] in
/-- Every independent rotation discharges the root's actual fixed-`J₀` disc-transport guard. -/
theorem torusDiscTransport_productRotation
    (g : Dart E → Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    V5.TorusDiscTransport (G := G) (g := productRotation g) :=
  V5.torusDiscTransport_of_pullback_eq (pullback_productRotation_J₀ g)

omit [Fintype V] in
/-- The pairing agrees with the root's pairing under the supports' definitional identification. -/
theorem rotatedMaslov_heq_root_torusMaslov
    (g : Dart E → Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle)) (he : V3.TorusCoordinates e) :
    HEq (rotatedMaslov g (cliffordTorus (Dart E)) (V3.torusMaslov e he))
      (V5.torusMaslov G (productRotation g) e he) := by
  rfl

end JainFirst.TiltedTorus
