module

public import JainFirst.Floer.V4.PairExistence.StripSphereTransport
public import JainFirst.Floer.V4.PairExistence.RoundGraphHeightPairs
public import TauCeti.Geometry.Manifold.Diffeomorph.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import all JainFirst.TiltedTorusRotations
import all JainFirst.Floer.Strip

/-!
# The actual rotation frame of a round graph strip

Transport each sphere coordinate of the actual straightened map. The
product rotation sends the fixed central point to the actual strip
point, including both compactified ends. Its differential gives the
corresponding exact frame of the tangent bundle.
-/

public noncomputable section

open Function Manifold Matrix Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

variable {D : Type} [Fintype D]

local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))

/-- A sphere coordinate of a continuous actual compactified product map. -/
def stripSphereCoordinate (u : C(Square, P)) (d : D) : C(Square, UnitSphere) :=
  ⟨fun q ↦ u q d, (continuous_apply d).comp u.continuous⟩

/-- A compactified rotation frame on the whole product strip. -/
structure StripProductTransport (u : C(Square, P)) where
  coords : ∀ d, SphereStripTransport (stripSphereCoordinate u d)

/-- Every smooth compactified round product strip carries exact finite
rotation transport. -/
theorem exists_stripProductTransport (u : C(Square, P))
    (hu : ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞ (stripMap u) closedStrip) :
    Nonempty (StripProductTransport u) := by
  classical
  refine ⟨⟨fun d ↦ (exists_sphereStripTransport (stripSphereCoordinate u d) ?_).some⟩⟩
  exact ((contMDiff_apply (i := d) : ContMDiff Iₛ (𝓡 2) ∞ (fun x : P ↦ x d)).comp_contMDiffOn hu)

namespace StripProductTransport

variable {u : C(ChordInterval × ChordInterval, D → UnitSphere)} (T : StripProductTransport u)

/-- The simultaneous special orthogonal matrices at the actual strip point. -/
def rotations (q : Square) (d : D) : SO₃ :=
  ⟨(T.coords d).matrix q, (T.coords d).orthogonal q⟩

/-- The rotation parameters, as actual ambient matrices on the compact square. -/
def matrixMap : C(Square, D → M₃) :=
  ⟨fun q d ↦ (T.coords d).matrix q, continuous_pi fun d ↦ (T.coords d).matrix.continuous⟩

theorem matrixMap_smooth :
    ContDiffOn ℝ ∞ (fun w : Point ↦ T.matrixMap (stripParameter w.1, chordParameter w.2)) closedStrip :=
  contDiffOn_pi.2 fun d ↦ (T.coords d).smooth

/-- The rotation acts exactly on the fixed base point prescribed by the
actual strip. -/
theorem rotation_base_eq (q : Square) :
    TiltedTorus.productRotation (T.rotations q)
        (u (stripTransportMidpoint, stripTransportMidpoint)) = u q := by
  funext d
  apply Subtype.ext
  apply ofLp_injective (p := 2)
  rw [show TiltedTorus.productRotation (T.rotations q)
      (u (stripTransportMidpoint, stripTransportMidpoint)) d =
      TiltedTorus.sphereRotation (T.rotations q d) (u (stripTransportMidpoint, stripTransportMidpoint) d)
      from rfl, TiltedTorus.sphereRotation_coordinates]
  exact (T.coords d).transport q

/-- The inverse of the spatial frame is the actual differential of the
simultaneous round rotation out of the fixed model tangent. -/
def tangentFromModel (q : Square) : Fibre ≃L[ℝ] TangentSpace Iₛ (u q) :=
  ((tangentSpaceCastModel Iₛ (u (stripTransportMidpoint, stripTransportMidpoint))).symm.trans
    ((TiltedTorus.productRotation (T.rotations q)).mfderivToContinuousLinearEquiv
      (by simp) (u (stripTransportMidpoint, stripTransportMidpoint)))).trans
    (tangentSpaceCast Iₛ _ (u q))

theorem tangentFromModel_apply (q : Square) (v : Fibre) :
    T.tangentFromModel q v = tangentSpaceCast Iₛ _ (u q)
      (mfderiv Iₛ Iₛ (TiltedTorus.productRotation (T.rotations q))
        (u (stripTransportMidpoint, stripTransportMidpoint))
        ((tangentSpaceCastModel Iₛ (u (stripTransportMidpoint, stripTransportMidpoint))).symm v)) := by
  rw [tangentFromModel, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.trans_apply]
  congr 1
  exact DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe _ _) _

end StripProductTransport

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Pₛ" => roundGraphHeightPairData G φ
local notation "L" X => V2.decoratedLabels G X


/-- The selected native height strip has this actual smooth orthogonal
frame after its verified Hamiltonian untwisting. -/
theorem exists_roundGraphHeight_stripProductTransport
    {X Y : Option V2.Label}
    {input output : HamiltonianChord (Pₛ X Y) (L X) (L Y)}
    (u : Strip (Pₛ X Y) input output) :
    Nonempty (StripProductTransport (chordFlowStraightenedMap (sphereProductForm_isSymplectic (Dart E)).isNondegenerate u)) :=
  exists_stripProductTransport _ (chordFlowStraightenedMap_smooth (sphereProductForm_isSymplectic (Dart E)).isNondegenerate u)

end JainFirst.Floer.V4
