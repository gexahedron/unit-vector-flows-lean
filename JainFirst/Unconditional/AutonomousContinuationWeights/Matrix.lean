module

public import JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.Retained
public import JainFirst.Unconditional.CylindricalEndBlocks.Characters

/-!
# The original continuation coefficients in the retained cylindrical matrices

The previously constructed autonomous coefficient view has the same literal
map and full chord paths as its native strip. Its signed class is carried by
the installed moving-to-common label map. This file attaches that identity
to the named `CylindricalEndBlocks.retainedMovingWeight` used by the actual
incoming and outgoing matrices.

The continuation weight is descended from its value on actual strip
representatives, using the original translation relation. The resulting
quotient equality applies to every point of the original native moduli,
including all isolated and index-one matrix carriers. No count or
finiteness is constructed here.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.AutonomousContinuationWeights

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2
open JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
open JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeCylindricalGraph
open JainFirst.Pairwise.NativeCylindricalOriginalEnds
open JainFirst.Pairwise.CylindricalGraphBraneAttachment
open JainFirst.Unconditional.ContinuationMovingCoefficientLabels
open JainFirst.Unconditional.CylindricalAutonomousContinuationWeights
open JainFirst.Unconditional.CylindricalEndBlocks
open JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

section OriginalProfile

variable {V E K : Type} [Fintype E] [DecidableEq E] [Field K]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
  (s : Finset E) (a : Dart E → Vec3) (prof : ℝ → ℝ) (f : E → Kˣ)

local notation "Form" => NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)
local notation "Low" => cobordismFixedBoundaryLower prof
  (compactSupport edge (originalMovedLower G hRef upper hUpper a))
local notation "High" => cobordismFixedBoundaryUpper hR (remainingStage edge s)
local notation "originalWeight" => retainedMovingWeight
  (G := G) (φ := φ) (edge := edge) (hRef := hRef)
  (upper := upper) (hUpper := hUpper) (hR := hR) (a := a) s prof f

/-- Every original strip, including stationary strips and arbitrary full
Hamiltonian chords, has exactly the named matrix weight in its continuation
coefficient view. The seed height datum, time-one homotopy, lower inclusion,
upper support, inverse-circulation sign and edge units are unchanged. -/
theorem native_continuation_weight_eq_retainedMovingWeight
    {B : StripData Form} {x y : HamiltonianChord B Low High} (u : Strip B x y) :
    installedContinuationWeight G φ edge hRef upper hUpper hR s a f
      (autonomousCoefficientView G edge hRef upper hUpper hR s a prof u) =
      originalWeight u.polygonClass :=
  autonomousContinuationWeight_eq_movingWeight G φ edge hRef upper hUpper hR s a prof f u

/-- Descend the actual continuation coefficient of each original native
representative through the original strip translation relation. -/
def nativeContinuationModuliWeight
    {B : StripData Form} {x y : HamiltonianChord B Low High} (q : StripModuli x y) : Kˣ :=
  Quotient.lift
    (fun u : {u : Strip B x y // u.Nonstationary} ↦
      installedContinuationWeight G φ edge hRef upper hUpper hR s a f
        (autonomousCoefficientView G edge hRef upper hUpper hR s a prof u.val))
    (fun u v h ↦ by
      rw [native_continuation_weight_eq_retainedMovingWeight,
        native_continuation_weight_eq_retainedMovingWeight,
        Strip.polygonClass_eq_of_stripTranslation u v h]) q

/-- Quotient descent reads the coefficient of the actual supplied map. -/
@[simp] theorem nativeContinuationModuliWeight_mk
    {B : StripData Form} {x y : HamiltonianChord B Low High}
    (u : {u : Strip B x y // u.Nonstationary}) :
    nativeContinuationModuliWeight G φ edge hRef upper hUpper hR s a prof f
      (Quotient.mk (stripTranslation x y) u : StripModuli x y) =
      installedContinuationWeight G φ edge hRef upper hUpper hR s a f
        (autonomousCoefficientView G edge hRef upper hUpper hR s a prof u.val) := rfl

/-- The descended continuation weight agrees with the exact native
quotient weight used by the original cylindrical matrices. -/
theorem nativeContinuationModuliWeight_eq_retainedMovingWeight
    {B : StripData Form} {x y : HamiltonianChord B Low High} (q : StripModuli x y) :
    nativeContinuationModuliWeight G φ edge hRef upper hUpper hR s a prof f q =
      originalWeight q.polygonClass := by
  induction q using Quotient.inductionOn with
  | h u =>
    exact native_continuation_weight_eq_retainedMovingWeight
      G φ edge hRef upper hUpper hR s a prof f u.val

end OriginalProfile

section RetainedProfiles

variable {V E K : Type} [Fintype V] [Fintype E] [DecidableEq E] [Field K]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
  (W : NativeCylindricalTestWindow hR) (p : HilbertParameters) (s : Finset E)
  (b : HilbertParameters) (f : E → Kˣ)

local notation "A" => retainedData hQ W p s b
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Moved" => compactSupport edge (originalMovedLower G hRef upper hUpper a)
local notation "Out" => cobordismFixedBoundaryLower (WB).outgoingProfile Moved
local notation "In" => cobordismFixedBoundaryLower (WB).incomingProfile Moved
local notation "High" => cobordismFixedBoundaryUpper hR (remainingStage edge s)
local notation "outWeight" => retainedMovingWeight
  (G := G) (φ := φ) (edge := edge) (hRef := hRef)
  (upper := upper) (hUpper := hUpper) (hR := hR) (a := a) s (WB).outgoingProfile f
local notation "inWeight" => retainedMovingWeight
  (G := G) (φ := φ) (edge := edge) (hRef := hRef)
  (upper := upper) (hUpper := hUpper) (hR := hR) (a := a) s (WB).incomingProfile f

/-- Direct outgoing application on the same retained member and all its
original full chord pairs. No rigidity or finiteness premise is needed. -/
theorem retained_outgoing_weight_eq
    {x y : HamiltonianChord A Out High} (u : Strip A x y) :
    installedContinuationWeight G φ edge hRef upper hUpper hR s a f
      (autonomousCoefficientView G edge hRef upper hUpper hR s a (WB).outgoingProfile u) =
      outWeight u.polygonClass :=
  native_continuation_weight_eq_retainedMovingWeight
    G φ edge hRef upper hUpper hR s a (WB).outgoingProfile f u

/-- Direct incoming application, with the same lower profile, full trace
and every remaining sphere factor in the original matrix. -/
theorem retained_incoming_weight_eq
    {x y : HamiltonianChord A In High} (u : Strip A x y) :
    installedContinuationWeight G φ edge hRef upper hUpper hR s a f
      (autonomousCoefficientView G edge hRef upper hUpper hR s a (WB).incomingProfile u) =
      inWeight u.polygonClass :=
  native_continuation_weight_eq_retainedMovingWeight
    G φ edge hRef upper hUpper hR s a (WB).incomingProfile f u

end RetainedProfiles

end JainFirst.Unconditional.AutonomousContinuationWeights
