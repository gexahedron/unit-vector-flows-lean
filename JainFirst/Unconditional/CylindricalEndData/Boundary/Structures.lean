module

public import JainFirst.Unconditional.CylindricalEndData.Boundary.Diffeomorph
import all JainFirst.Floer.RoundDiscHamiltonianTransportBrane

/-!
# Item 2: the manuscript's boundary structures and their compatibility

`Jref = J₀ = potentialProductStructure (Dart E)`, compatible by `Native.Slice.Block.productStructure_compatible`.
The upper family `boundaryUpper Φ` (`Interfaces.lean`) is `J₀` at false indices and
`roundDiscHamiltonianPushACS Φ J₀ = (Φ⁻¹)^* J₀ = Φ_* J₀` at true indices. For the actual outgoing map `Φ`
(`nativeTraceEdgeEndDiffeomorph`), the proved form preservation `nativeTraceEdgeEndMap_mpullback` gives
`(Φ⁻¹)^* σ = σ` (`SmoothForm.mpullback_symm_eq_of_mpullback_eq`), and the pullback of a compatible pair is compatible
(`SmoothTwoForm.Compatible.pullback`). No structure is chosen.

`manuscriptUpper hR edge` is the family for the actual map at the retained `Fact (R < 1/8)` witness, in exactly the
type of the binder `upper` of `CylindricalEndData/Interfaces.lean`; `manuscriptUpper_compatible` is its `hUpper`.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalEndData.Boundary

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

variable {E : Type} [Fintype E] [DecidableEq E]

local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "σ" => sphereProductForm (Dart E)
local notation "J₀" => potentialProductStructure (Dart E)

/-- `Jref = J₀` is compatible with the product form (the binder `hRef`). -/
theorem manuscriptRef_compatible : (σ).Compatible J₀ :=
  Native.Slice.Block.productStructure_compatible (Dart E)

/-- A diffeomorphism preserving the product form pushes `J₀` to a compatible structure. -/
theorem compatible_roundDiscHamiltonianPushACS {Φ : Mₛ ≃ₘ⟮Iₛ, Iₛ⟯ Mₛ}
    (hΦ : SmoothForm.mpullback Φ Φ.contMDiff σ = σ) :
    (σ).Compatible (roundDiscHamiltonianPushACS Φ J₀) := by
  have h := (manuscriptRef_compatible (E := E)).pullback Φ.symm
  rw [SmoothForm.mpullback_symm_eq_of_mpullback_eq hΦ] at h
  unfold roundDiscHamiltonianPushACS
  exact h

/-- Every structure of the upper family of a form-preserving `Φ` is compatible. -/
theorem boundaryUpper_compatible {Φ : Mₛ ≃ₘ⟮Iₛ, Iₛ⟯ Mₛ}
    (hΦ : SmoothForm.mpullback Φ Φ.contMDiff σ = σ) (i : Finset E × Bool) :
    (σ).Compatible (boundaryUpper Φ i) := by
  rcases i with ⟨s, b⟩
  cases b
  · exact manuscriptRef_compatible
  · exact compatible_roundDiscHamiltonianPushACS hΦ

/-- The actual outgoing diffeomorphism preserves the product form (`nativeTraceEdgeEndMap_mpullback`). -/
theorem nativeTraceEdgeEndDiffeomorph_mpullback {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) :
    SmoothForm.mpullback (nativeTraceEdgeEndDiffeomorph hR hsmall e)
      (nativeTraceEdgeEndDiffeomorph hR hsmall e).contMDiff σ = σ :=
  nativeTraceEdgeEndMap_mpullback hR hsmall e

variable (E) in
/-- **Item 2.** For the actual outgoing map, `J₀` and every upper boundary structure are compatible. -/
theorem boundaryCompatible : BoundaryCompatible E := by
  intro R hR hsmall e Φ hΦ
  obtain rfl := eq_nativeTraceEdgeEndDiffeomorph hΦ
  exact ⟨manuscriptRef_compatible,
    boundaryUpper_compatible (nativeTraceEdgeEndDiffeomorph_mpullback hR hsmall e)⟩

/-! ## The concrete family at the retained `Fact (R < 1/8)` -/

variable {R : ℝ}

/-- **The manuscript's upper boundary structures for the actual outgoing map**: `J₀` at `(s, false)`,
`Φ_* J₀` at `(s, true)`, `Φ = nativeTraceEdgeEndDiffeomorph hR _ edge` (map `nativeTraceEdgeEndMap`). -/
def manuscriptUpper (hR : 0 < R) [Fact (R < 1 / 8)] (edge : E) :
    Finset E × Bool → SmoothAlmostComplexStructure Iₛ Mₛ :=
  boundaryUpper (nativeTraceEdgeEndDiffeomorph hR (Fact.out (p := R < 1 / 8)) edge)

theorem manuscriptUpper_false (hR : 0 < R) [Fact (R < 1 / 8)] (edge : E) (s : Finset E) :
    manuscriptUpper hR edge (s, false) = J₀ := rfl

theorem manuscriptUpper_true (hR : 0 < R) [Fact (R < 1 / 8)] (edge : E) (s : Finset E) :
    manuscriptUpper hR edge (s, true) =
      roundDiscHamiltonianPushACS (nativeTraceEdgeEndDiffeomorph hR (Fact.out (p := R < 1 / 8)) edge) J₀ :=
  rfl

/-- The true structure is the pushforward: pulled back by the actual map it is `J₀`. -/
theorem manuscriptUpper_true_pullback (hR : 0 < R) [Fact (R < 1 / 8)] (edge : E) (s : Finset E) :
    SmoothAlmostComplexStructure.pullback
        (nativeTraceEdgeEndDiffeomorph hR (Fact.out (p := R < 1 / 8)) edge)
        (manuscriptUpper hR edge (s, true)) = J₀ :=
  (roundDiscHamiltonianPushACS_pullback _ _).symm

/-- **`hUpper` for the manuscript's structures.** -/
theorem manuscriptUpper_compatible (hR : 0 < R) [Fact (R < 1 / 8)] (edge : E) (i : Finset E × Bool) :
    (σ).Compatible (manuscriptUpper hR edge i) :=
  boundaryUpper_compatible (nativeTraceEdgeEndDiffeomorph_mpullback hR _ edge) i

end JainFirst.Unconditional.CylindricalEndData.Boundary
