module

public import JainFirst.Floer.V4.PairExistence.SphereStripCertifiedTransport
import all JainFirst.Floer.V4.PairExistence.SphereStripCertifiedTransport
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-! The certified rotation frame is constant across a compactified chord end. -/

public noncomputable section

open Function Manifold Matrix Set TauCeti WithLp
open scoped Manifold

namespace JainFirst.Floer.V4

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {D : Type} [Fintype D]

local notation "P" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Q" => (ChordInterval × ChordInterval)
local notation "edge" d => (ite (d = true) chordFinish chordStart)

omit [Fintype D] in
/-- At a compactified strip end whose actual path is constant, the certified
transverse rotation has identity factors. The frame is the same across the end. -/
theorem stripProductTransport_rotations_const_end (v : C(Q, P)) (T : StripProductTransport v)
    (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate v d) (T.coords d).matrix)
    (positive : Bool) {a : P} (ha : ∀ t, v (edge positive, t) = a) (t t' : ChordInterval) :
    T.rotations (edge positive, t) = T.rotations (edge positive, t') := by
  funext d
  apply Subtype.ext
  obtain ⟨n, p, A, r, hr, hFormula⟩ := hCert d positive
  have hCut (τ : ChordInterval) :
      if positive then r ≤ ((edge positive, τ).1 : ℝ) else ((edge positive, τ).1 : ℝ) ≤ r := by
    cases positive
    · change 0 ≤ r
      exact hr.le
    · change r ≤ 1
      exact hr.le
  have hRead (τ : ChordInterval) :
      (T.coords d).matrix (edge positive, τ) =
        spherePairRotationMatrix (ofLp (p : Vec3)) (ofLp (a d : Vec3)) * A := by
    have h := (hFormula (edge positive, τ) (hCut τ)).1
    change _ = sphereTransportMatrix
        (fun j ↦ ofLp (v (edge positive, chordIntervalLerp stripTransportMidpoint
          (sphereTransportSubdivision n j) τ) d : Vec3)) (n + 1) *
      (spherePairRotationMatrix (ofLp (p : Vec3))
        (ofLp (v (edge positive, stripTransportMidpoint) d : Vec3)) * A) at h
    simp_rw [ha] at h
    rw [sphereTransportMatrix_eq_one_of_eq_const _ _ (unitSphere_dotProduct_self (a d))
      (fun _ _ ↦ rfl), one_mul] at h
    exact h
  exact (hRead t).trans (hRead t').symm

/-- The two edge frame evaluations at a constant end use literally one
physical tangent frame, before the time-one twist of the upper edge. -/
theorem stripProductTransport_tangentFromModel_const_end (v : C(Q, P)) (T : StripProductTransport v)
    (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate v d) (T.coords d).matrix)
    (positive : Bool) {a : P} (ha : ∀ t, v (edge positive, t) = a) (t t' : ChordInterval)
    (x : Fibre) : (show Fibre from T.tangentFromModel (edge positive, t) x) =
      (show Fibre from T.tangentFromModel (edge positive, t') x) := by
  rw [T.tangentFromModel_apply, T.tangentFromModel_apply,
    stripProductTransport_rotations_const_end v T hCert positive ha t t']
  rfl

end JainFirst.Floer.V4

