module

public import JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData
public import JainFirst.Pairwise.OutgoingEdgeHamiltonian
public import JainFirst.Pairwise.UpperHamiltonianAttachment
import JainFirst.Pairwise.MixedStageCobordismRelativeDiscMaslovSum
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData
import all JainFirst.Pairwise.OutgoingEdgeHamiltonian
import all JainFirst.Pairwise.NativeCylindricalEndCoefficients
import all JainFirst.Pairwise.UpperHamiltonianAttachment
import all JainFirst.Pairwise.UpperHamiltonianChord
import all JainFirst.Pairwise.HamiltonianImageStripWeights

/-!
# The outgoing ordered pair in the original dart coordinates

Transport the given ordinary datum on the inserted-edge stage, with the
lower vertex constraint fixed. The upper set and its integral lift are
exactly the end support and brane already used in the compact comparison.
-/

public noncomputable section

open Function Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.GraphCoefficients

open NativeCylindricalOriginalEnds Floer Floer.V4 Floer.V4.UpperTransport NativeInterface.V2 GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 120000

variable {E : Type} [Fintype E] [DecidableEq E]

local notation "D" => Dart E
local notation "M₀" => D → UnitSphere
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D

variable {V : Type} (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) (s : Finset E)
    (P : StripData (sphereProductForm (Dart E)))

/-- The selected edge flow is a single Hamiltonian isotopy. -/
def outgoingIsotopy : StripData σ :=
  upperFrameData (inverseShearLift e P hR hsmall) (rotationLift e P hR hsmall) hσ

local notation "A" => outgoingIsotopy hR hsmall e P

theorem outgoingIsotopy_flow (t : unitInterval) (x : M₀) :
    chordFlow A 0 t.val x = nativeTraceEdgeEndHomotopy hR hsmall e (t,x) := by
  unfold outgoingIsotopy
  rw [upper_flow]
  exact edgeLift_homotopy e P hR hsmall t x

theorem outgoingIsotopy_homeomorph :
    chordTimeOneHomeomorph A hσ = nativeTraceEdgeEndHomeomorph hR hsmall e := by
  ext x : 1
  exact (outgoingIsotopy_flow hR hsmall e P 1 x).trans
    ((nativeTraceEdgeEndHomotopy_one hR hsmall e x).trans
      (nativeTraceEdgeEndHomeomorph_apply hR hsmall e x).symm)

/-- In particular, the lower vertex constraint is unchanged. The upper
label is the actual outgoing support, including its pole fibres. -/
theorem outgoing_ordered_pair :
    (chordFlow A 0 0 '' G.vertexConstraint, chordFlow A 0 1 '' edgeStage (insert e s)) =
      (G.vertexConstraint, nativeTraceEndUpperSupport hR hsmall e (endIndex e s 0)) := by
  have h₀ : chordFlow A 0 0 = id := funext (chordFlow_self A 0)
  have h₁ : chordFlow A 0 1 = ⇑(nativeTraceEdgeEndHomeomorph hR hsmall e) :=
    congrArg (fun i : (D → UnitSphere) ≃ₜ (D → UnitSphere) ↦ ⇑i)
      (outgoingIsotopy_homeomorph hR hsmall e P)
  rw [h₀, h₁, Set.image_id]
  rfl

/-- On this ordered pair the deterministic transported ordinary datum
has the same full paths and weighted counts up to one endpoint gauge.
The initial ordinary Hamiltonian is unrestricted. -/
theorem outgoing_physical_pair :
    Attached A P hσ (L₀ := G.vertexConstraint) (L₁ := edgeStage (insert e s))
      (branes G φ none) (branes G φ (some (insert e s)))
      (nativeTraceEndUpperSupport hR hsmall e (endIndex e s 0))
      (nativeTraceEndUpperBrane G φ hR hsmall e (endIndex e s 0)) := by
  let : SimplyConnectedSpace (D → UnitSphere) :=
    mixedStageCobordismRelativeSphereProduct_simplyConnected D
  exact attach_image A P hσ (L₀ := G.vertexConstraint) (L₁ := edgeStage (insert e s))
    (branes G φ none) (branes G φ (some (insert e s)))
    (nativeTraceEdgeEndHomeomorph hR hsmall e) ⟨nativeTraceEdgeEndHomotopy hR hsmall e⟩
    (outgoingIsotopy_homeomorph hR hsmall e P)

end JainFirst.Pairwise.GraphCoefficients
