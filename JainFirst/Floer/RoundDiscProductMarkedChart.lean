module

public import JainFirst.Floer.RoundDiscProductMarkedQuotient
import all JainFirst.Floer.RoundDiscProductMarkedQuotient

/-! Open normalized charts transported through the actual constant-factor quotient. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 110000

variable {E F H H' M N X Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace X] [TopologicalSpace Y]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MetricSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {L : Set M} {K : Set N} [PathConnectedSpace K] [LocallyCompactSpace K]
  (A : SmoothAlmostComplexStructure I M) (B : SmoothAlmostComplexStructure J N)
  (a₀ : K) (β : DiscClass L)
  (hzero : ∀ v : HolomorphicDisc J K B, v.val.relClass = 0 → ¬ v.val.Nonconstant)

local notation "H₀" => roundDiscMarkedConstantHomeomorph A B a₀ β hzero
local notation "Β" => (roundDiscProductConstantClass a₀ β)

/-- The factor's actual local orbit chart and the open coordinate of the
constant brane compose to an open chart in the exact product quotient. -/
def roundDiscMarkedConstantOpenChart (e : OpenPartialHomeomorph X (DiscModuli A 1 β))
    (g : OpenPartialHomeomorph Y K) :
    OpenPartialHomeomorph (X × Y) (DiscModuli (discProductStructure A B) 1 Β) :=
  (e.prod g).trans (H₀).symm.toOpenPartialHomeomorph

@[simp] theorem roundDiscMarkedConstantOpenChart_source
    (e : OpenPartialHomeomorph X (DiscModuli A 1 β)) (g : OpenPartialHomeomorph Y K) :
    (roundDiscMarkedConstantOpenChart A B a₀ β hzero e g).source = e.source ×ˢ g.source := by
  simp [roundDiscMarkedConstantOpenChart]

/-- If the left chart writes an actual normalized representative, the product
chart writes that very representative paired with the literal constant disc.
In particular there is no second source action or independent mark choice. -/
theorem roundDiscMarkedConstantOpenChart_apply_rep
    (e : OpenPartialHomeomorph X (DiscModuli A 1 β)) (g : OpenPartialHomeomorph Y K)
    (x : X) (y : Y) (u : MarkedDisc A 1 β) (hu : e x = Quotient.mk _ u) :
    roundDiscMarkedConstantOpenChart A B a₀ β hzero e g (x, y) =
      Quotient.mk _ (roundDiscMarkedConstantProduct A B a₀ β u (g y)) := by
  change (H₀).symm (e x, g y) = _
  rw [hu, roundDiscMarkedConstantHomeomorph_symm_apply]

end JainFirst.NativeInterface.V2
