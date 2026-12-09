module

public import JainFirst.Unconditional.ContinuationMovingCoefficientLabels.NativeView
public import JainFirst.Pairwise.NativeRelativeContinuationMovingSelected
public import JainFirst.Unconditional.ContinuationRemovable.RemovalOutcome

/-! Give the exact retained continuation and finite-neck homotopy
consumers of the fixed coefficient labels.  The same supplied family,
parameter member, compactified map and full endpoints are used. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationMovingCoefficientLabels

open JainFirst.Analysis Floer Floer.V4 _root_.JainFirst.Pairwise
open Pairwise.GraphTrace Pairwise.NativeCylindricalReindex
open Pairwise.CylindricalGraphBraneAttachment Pairwise.NativeCylindricalBroken.Characters
open Pairwise.NativeCylindricalSelectedComparison
open CylindricalEndData CylindricalAlignedMembers ContinuationRemovable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 135000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere)}
  {hUpper : ∀ j, (sphereProductForm (Dart E)).Compatible (upper j)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
  (W : NativeCylindricalTestWindow hR) {s : Finset E} {p b : HilbertParameters}

variable {forward : Bool}
  (Kfirst : Family G φ edge hRef upper hUpper hR (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward)
  (Ksecond : Family G φ edge hRef upper hUpper hR (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) (!forward))
  (bfirst bsecond : HilbertParameters)

/-- The original K-strip at the actual selected family member, viewed
only for coefficients with the same complete input and output. -/
def retainedK_coefficientView
    {i o : C(ChordInterval, CylindricalTarget edge)} (c : HilbertParameters)
    (_u : ContinuationStrip (Kfirst.family.data c) (movingLowerTrack G edge hRef upper hUpper (NativeCylindricalAdmissible.bufferedWindow W) a forward) (fun _ ↦ JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)) i o) :
    ContinuationStrip (Kfirst.family.data c) (fun _ ↦ movingCoefficientLower G edge hRef upper hUpper a) (fun _ ↦ JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)) i o :=
  movingStripCoefficientView (A := Kfirst.family.data c) G edge hRef upper hUpper hR (NativeCylindricalAdmissible.bufferedWindow W) s a forward _u

/-- The original H-strip at any finite neck and admitted relative member;
no other homotopy family or geometric parameter is involved. -/
def retainedH_coefficientView
    {i o : C(ChordInterval, CylindricalTarget edge)} (T : ℝ) (c : HilbertParameters)
    (_u : ContinuationStrip (Pairwise.NativeRelativeContinuationMoving.selectedData hQ W Kfirst Ksecond bfirst bsecond T c) (Pairwise.NativeRelativeContinuationMoving.lowerTrack
      G edge hRef upper hUpper (NativeCylindricalAdmissible.bufferedWindow W) a forward T) (fun _ ↦ JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)) i o) :
    ContinuationStrip (Pairwise.NativeRelativeContinuationMoving.selectedData hQ W Kfirst Ksecond bfirst bsecond T c) (fun _ ↦ movingCoefficientLower G edge hRef upper hUpper a) (fun _ ↦ JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)) i o :=
  relativeStripCoefficientView (A := Pairwise.NativeRelativeContinuationMoving.selectedData hQ W Kfirst Ksecond bfirst bsecond T c) G edge hRef upper hUpper hR (NativeCylindricalAdmissible.bufferedWindow W) s a forward T _u

@[simp] theorem retainedK_coefficientView_map
    {i o : C(ChordInterval, CylindricalTarget edge)} (c : HilbertParameters)
    (u : ContinuationStrip (Kfirst.family.data c) (Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack
      G edge hRef upper hUpper (NativeCylindricalAdmissible.bufferedWindow W) a forward) (fun _ ↦ JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)) i o) :
    (retainedK_coefficientView hQ W Kfirst c u).map = u.map := rfl

@[simp] theorem retainedH_coefficientView_map
    {i o : C(ChordInterval, CylindricalTarget edge)} (T : ℝ) (c : HilbertParameters)
    (u : ContinuationStrip (Pairwise.NativeRelativeContinuationMoving.selectedData hQ W Kfirst Ksecond bfirst bsecond T c) (Pairwise.NativeRelativeContinuationMoving.lowerTrack
      G edge hRef upper hUpper (NativeCylindricalAdmissible.bufferedWindow W) a forward T) (fun _ ↦ JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)) i o) :
    (retainedH_coefficientView hQ W Kfirst Ksecond bfirst bsecond T c u).map = u.map := rfl

/-- The actual selected K class in the already installed fixed label module. -/
def retainedK_coefficientClass
    {i o : C(ChordInterval, CylindricalTarget edge)} (c : HilbertParameters)
    (_u : ContinuationStrip (Kfirst.family.data c) (Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack
      G edge hRef upper hUpper (NativeCylindricalAdmissible.bufferedWindow W) a forward) (fun _ ↦ JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)) i o) :
    PolygonClass (TopCat.of (CylindricalTarget edge)) (commonLabels G edge (movingCoefficientHeightImage hRef upper hUpper a) hR s) :=
  installedMovingCoefficientClass (A := Kfirst.family.data c) G edge hRef upper hUpper hR s a
    (retainedK_coefficientView hQ W Kfirst c _u)

/-- The actual finite-neck H class in the same already installed label module. -/
def retainedH_coefficientClass
    {i o : C(ChordInterval, CylindricalTarget edge)} (T : ℝ) (c : HilbertParameters)
    (_u : ContinuationStrip (Pairwise.NativeRelativeContinuationMoving.selectedData hQ W Kfirst Ksecond bfirst bsecond T c) (Pairwise.NativeRelativeContinuationMoving.lowerTrack
      G edge hRef upper hUpper (NativeCylindricalAdmissible.bufferedWindow W) a forward T) (fun _ ↦ JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)) i o) :
    PolygonClass (TopCat.of (CylindricalTarget edge)) (commonLabels G edge (movingCoefficientHeightImage hRef upper hUpper a) hR s) :=
  installedMovingCoefficientClass (A := Pairwise.NativeRelativeContinuationMoving.selectedData hQ W Kfirst Ksecond bfirst bsecond T c) G edge hRef upper hUpper hR s a
    (retainedH_coefficientView hQ W Kfirst Ksecond bfirst bsecond T c _u)

/-- Lower and upper coefficient labels on the actual filled K-level.
The original analytic equation, trace and map remain recorded by h. -/
theorem retainedK_filled_coefficientTraces (c : HilbertParameters)
    {K : Set (CylindricalTarget edge)} {Z : Finset (ℝ × ℝ)} {v w : (ℝ × ℝ) → (CylindricalTarget edge)}
    (h : NativePunctureRemovalOutcome (Kfirst.family.data c)
      ((Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack
      G edge hRef upper hUpper (NativeCylindricalAdmissible.bufferedWindow W) a forward) ∘ stripParameter) (fun _ ↦ JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)) K Z v w) :
    (∀ q : ℝ, w (q,0) ∈ (movingCoefficientLower G edge hRef upper hUpper a)) ∧ (∀ q : ℝ, w (q,1) ∈ (JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s))) :=
  ⟨fun q ↦ selectedTrack_subset_movingCoefficientLower G edge hRef upper hUpper a
    (NativeCylindricalAdmissible.bufferedWindow W) forward (stripParameter q) (h.lower_trace q), h.upper_trace⟩

/-- Lower and upper coefficient labels on the actual filled finite-neck
H-level, still at its original clock and physical trace. -/
theorem retainedH_filled_coefficientTraces (T : ℝ) (c : HilbertParameters)
    {K : Set (CylindricalTarget edge)} {Z : Finset (ℝ × ℝ)} {v w : (ℝ × ℝ) → (CylindricalTarget edge)}
    (h : NativePunctureRemovalOutcome (Pairwise.NativeRelativeContinuationMoving.selectedData hQ W Kfirst Ksecond bfirst bsecond T c)
      ((Pairwise.NativeRelativeContinuationMoving.lowerTrack
      G edge hRef upper hUpper (NativeCylindricalAdmissible.bufferedWindow W) a forward T) ∘ stripParameter) (fun _ ↦ JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)) K Z v w) :
    (∀ q : ℝ, w (q,0) ∈ (movingCoefficientLower G edge hRef upper hUpper a)) ∧ (∀ q : ℝ, w (q,1) ∈ (JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s))) :=
  ⟨fun q ↦ relativeTrack_subset_movingCoefficientLower G edge hRef upper hUpper a
    (NativeCylindricalAdmissible.bufferedWindow W) forward T (stripParameter q) (h.lower_trace q), h.upper_trace⟩

end JainFirst.Unconditional.ContinuationMovingCoefficientLabels

/-- info: 'JainFirst.Unconditional.ContinuationMovingCoefficientLabels.retainedK_coefficientClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationMovingCoefficientLabels.retainedK_coefficientClass

/-- info: 'JainFirst.Unconditional.ContinuationMovingCoefficientLabels.retainedH_coefficientClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationMovingCoefficientLabels.retainedH_coefficientClass

/-- info: 'JainFirst.Unconditional.ContinuationMovingCoefficientLabels.retainedK_filled_coefficientTraces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationMovingCoefficientLabels.retainedK_filled_coefficientTraces

/-- info: 'JainFirst.Unconditional.ContinuationMovingCoefficientLabels.retainedH_filled_coefficientTraces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationMovingCoefficientLabels.retainedH_filled_coefficientTraces
