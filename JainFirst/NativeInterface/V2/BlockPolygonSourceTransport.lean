module

public import JainFirst.NativeInterface.V2.HarmonicNormalizedSourceTransport
public import JainFirst.Floer.ConsecutiveBlockMarkedReadback
import all JainFirst.NativeInterface.V2.HarmonicNormalizedSourceTransport
import all JainFirst.NativeInterface.V2.AffineDomainTransportPlane
import all JainFirst.Floer.Polygon

/-! Exact moving-source end coordinates for the selected block Floer geometry. -/

open Set TauCeti
open scoped ContDiff Manifold

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} {n : ℕ}

variable (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M)
  (hJ : form.Compatible J) (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2)
  (X : Fin (n+1) → O) (hn : 2 ≤ n) (d₀ : NormalizedDomain n)

local notation "A" => harmonicNormalizedSource hn d₀
local notation "F" => blockFloerGeometry P J hJ degree

/-- The source trivialization preserves the actual end coordinates on the
full chosen half-strips of the original and moving block polygons. -/
theorem blockFloerGeometry_harmonicSourceTransport_end (p : Fin (n-2) → ℝ) (i : Fin (n+1))
    {q : ℝ × ℝ} (hq : q ∈ endHalfStrip (decide (i = 0))) :
    (A).discTransport p ((((F).polygonData n X d₀.val).endChart i).toFun q) =
      (((F).polygonData n X ((A).domain p)).endChart i).toFun q := by
  rw [blockFloerGeometry_chart d₀.val hn P X J hJ degree i hq.2,
    blockFloerGeometry_chart ((A).domain p) hn P X J hJ degree i hq.2]
  exact (A).discTransport_chart p i hq

/-- The common tail threshold in the native polygon chart clause can be zero. -/
theorem blockFloerGeometry_harmonicSourceTransport_tail (p : Fin (n-2) → ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ i s (t : ChordInterval), (if i = 0 then s ≤ -R else R ≤ s) →
      (A).discTransport p ((((F).polygonData n X d₀.val).endChart i).toFun (s,t)) =
        (((F).polygonData n X ((A).domain p)).endChart i).toFun (s,t) := by
  refine ⟨0,le_rfl,?_⟩
  intro i s t h
  apply blockFloerGeometry_harmonicSourceTransport_end P J hJ degree X hn d₀ p i
  refine ⟨?_,t.property⟩
  by_cases hi : i = 0 <;> simpa [hi] using h

end JainFirst.NativeInterface.V2
