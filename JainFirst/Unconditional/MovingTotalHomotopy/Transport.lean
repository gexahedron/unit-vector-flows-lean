module
public import JainFirst.Unconditional.ContinuationLevelClass.CoefficientCollarClassTransport

/-! Cancel the three actual end corrections on a two-level physical sewing. -/

@[expose] public noncomputable section

open CategoryTheory Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer _root_.JainFirst.Pairwise
open Pairwise.GraphTrace Pairwise.NativeCylindricalReindex Pairwise.NativeCylindricalGraph
open Pairwise.NativeCylindricalBroken.Characters Pairwise.CylindricalGraphBraneAttachment
open Pairwise.NativeContinuationBoundaryCollar Pairwise.NativeCylindricalSelectedComparison
open ContinuationMovingCoefficientLabels

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2400000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

variable {V E : Type} [Fintype E] [DecidableEq E]
  (G : Graph V E) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  (a : Dart E → Vec3)
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  (W : NativeCylindricalTestWindow hR) (s : Finset E)

local notation "Target" => CylindricalTarget edge
local notation "Form" => NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)
local notation "Support" => compactSupport edge (originalMovedLower G hRef upper hUpper a)
local notation "Low" => movingCoefficientLower G edge hRef upper hUpper a
local notation "High" => JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)
local notation "Track" prof:max => cobordismFixedBoundaryLower prof Support
local notation "Labels" => stripLabels Low High
local notation "OriginalLabels" => stripLabels (Track W.outgoingProfile) High

variable {D : ContinuationData
    (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
  {lo : CI → Set (CylindricalTarget edge)}
  {input output : C(CI, CylindricalTarget edge)}
  {clock : CI → ℝ} (hclock : Continuous clock)
  (u : ContinuationStrip D lo
    (fun _ ↦ JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s))
    input output)
  (hLower : ∀ c, lo c = cobordismFixedBoundaryLower
    (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c))
    (compactSupport edge (originalMovedLower G hRef upper hUpper a)))


private theorem telescope_pair {P : Type*} [AddCommGroup P] {x y z i m o : P}
    (h : x + i - o = y + m - o + (z + i - m)) : x = y + z := by
  suffices x + i - o = y + z + i - o from add_right_cancel (sub_left_inj.mp this)
  rw [h]
  abel

theorem collared_of_coefficient_pair
    {D₀ D₁ : ContinuationData Form} {l₀ l₁ : CI → Set Target}
    {m : C(CI,Target)} {a₀ a₁ : CI → ℝ} (h₀ : Continuous a₀) (h₁ : Continuous a₁)
    (v : ContinuationStrip D₀ l₀ (fun _ ↦ High) m output)
    (w : ContinuationStrip D₁ l₁ (fun _ ↦ High) input m)
    (hv : ∀ t, l₀ t = Track
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (a₀ t)))
    (hw : ∀ t, l₁ t = Track
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (a₁ t)))
    (hu' : ∀ t, lo t ⊆ Low) (hv' : ∀ t, l₀ t ⊆ Low) (hw' : ∀ t, l₁ t ⊆ Low)
    (ho : clock chordStart = a₀ chordStart)
    (hm : a₀ chordFinish = a₁ chordStart)
    (hi : clock chordFinish = a₁ chordFinish)
    (hc : (coefficientView hu' u).polygonClass =
      (coefficientView hv' v).polygonClass + (coefficientView hw' w).polygonClass) :
    actualCollaredClass W hclock u Support High hLower (fun _ ↦ rfl) =
      actualCollaredClass W h₀ v Support High hv (fun _ ↦ rfl) +
        actualCollaredClass W h₁ w Support High hw (fun _ ↦ rfl) := by
  have he := actualCoefficientCollarEndCorrection_eq_of_slice_readback
    G edge hRef upper hUpper a W s hclock u hLower h₀ v hv 0 0
    (fun t ↦ (u.atOutput t).trans (v.atOutput t).symm) ho
  have hf := actualCoefficientCollarEndCorrection_eq_of_slice_readback
    G edge hRef upper hUpper a W s hclock u hLower h₁ w hw 1 1
    (fun t ↦ (u.atInput t).trans (w.atInput t).symm) hi
  have hg := actualCoefficientCollarEndCorrection_eq_of_slice_readback
    G edge hRef upper hUpper a W s h₀ v hv h₁ w hw 1 0
    (fun t ↦ (v.atInput t).trans (w.atOutput t).symm) hm
  rw [actual_coefficientClass_eq_collared_add_endCorrections G edge hRef upper hUpper a W s
      hclock u hLower,
    actual_coefficientClass_eq_collared_add_endCorrections G edge hRef upper hUpper a W s
      h₀ v hv,
    actual_coefficientClass_eq_collared_add_endCorrections G edge hRef upper hUpper a W s
      h₁ w hw,he,hf,hg] at hc
  apply physicalProfile_coefficientClass_injective G edge hRef upper hUpper a hR s
    W.outgoingProfile (contDiff_cylindricalTestProfile W.H (W.C + 1)).continuous
  rw [map_add]
  exact telescope_pair hc

end JainFirst.Unconditional.ContinuationLevelClass
