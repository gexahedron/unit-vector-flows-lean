module

public import JainFirst.Floer.V4.PairExistence.StripSphereTransport

/-! Construct the repository's actual certified transport from a rotation
field, with its exact Marked-point geometry and literal identity tails. -/

@[expose] public noncomputable section

open Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.TrineFace

open Floer Floer.V4

set_option autoImplicit false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
abbrev identityTailDiscRawVector (v : UnitSphere) : Fin 3 → ℝ := ofLp (v : Vec3)

/-- A continuous actual rotation field with identity on both genuine flat
tails gives the exact certified type. The field is unchanged, including
its physical centre, both compactified ends and the moving interior. -/
def sphereStripTransport_of_identity_tails
    (u : C(Square, UnitSphere)) (W : C(Square, M₃))
    (hSO : ∀ q, W q ∈ SO₃)
    (hAct : ∀ q, W q *ᵥ identityTailDiscRawVector (u (stripTransportMidpoint,stripTransportMidpoint)) = identityTailDiscRawVector (u q))
    (hSmooth : ContDiffOn ℝ ∞ (fun p : Point ↦ W (stripParameter p.1, chordParameter p.2)) closedStrip)
    (hTail : ∀ side : Bool, ∃ (p : UnitSphere) (r : ℝ),
      (if side then r < 1 else 0 < r) ∧ ∀ q,
        (if side then r ≤ (q.1 : ℝ) else (q.1 : ℝ) ≤ r) → W q = 1 ∧ u q = p) :
    SphereStripTransport u where
  matrix := W
  orthogonal := hSO
  transport := hAct
  smooth := hSmooth
  tailFormula side := by
    obtain ⟨p,r,hr,hFlat⟩ := hTail side
    refine ⟨0,p,1,r,hr,?_⟩
    intro q hq
    have hConst (t : ChordInterval) : u (q.1,t) = p := (hFlat (q.1,t) hq).2
    rw [(hFlat q hq).1]
    simp_rw [hConst]
    rw [sphereTransportMatrix_eq_one_of_eq_const _ _ (unitSphere_dotProduct_self p) (fun _ _ ↦ rfl),
      spherePairRotationMatrix_self (unitSphere_dotProduct_self p), one_mul, one_mul]

theorem sphereStripTransport_of_identity_tails_matrix
    (u : C(Square, UnitSphere)) (W : C(Square, M₃))
    (hSO : ∀ q, W q ∈ SO₃)
    (hAct : ∀ q, W q *ᵥ identityTailDiscRawVector (u (stripTransportMidpoint,stripTransportMidpoint)) = identityTailDiscRawVector (u q))
    (hSmooth : ContDiffOn ℝ ∞ (fun p : Point ↦ W (stripParameter p.1, chordParameter p.2)) closedStrip)
    (hTail : ∀ side : Bool, ∃ (p : UnitSphere) (r : ℝ),
      (if side then r < 1 else 0 < r) ∧ ∀ q,
        (if side then r ≤ (q.1 : ℝ) else (q.1 : ℝ) ≤ r) → W q = 1 ∧ u q = p) :
    (sphereStripTransport_of_identity_tails u W hSO hAct hSmooth hTail).matrix = W := rfl

end JainFirst.Unconditional.DiscNonlinear.TrineFace

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.sphereStripTransport_of_identity_tails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.sphereStripTransport_of_identity_tails
