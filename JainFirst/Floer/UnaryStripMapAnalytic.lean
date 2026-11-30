module

public import JainFirst.Floer.UnaryStripPhysicalEquation
import all JainFirst.Floer.UnaryStripFullChart
import all JainFirst.Floer.Strip
import all JainFirst.Floer.Polygon
import all JainFirst.NativeInterface.PolygonEndResidual

/-! Smooth maps on the actual two unary sources use the same equation,
finite energy condition and energy under their physical identification. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.UnaryStrip

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (D : StripData form) (d : PolygonDomain 1)
  (u : ℂ → M) (v : C(ChordInterval × ChordInterval, M))

variable (hu : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u d.surface)
  (hMap : EqOn (stripMap v) (u ∘ unaryFullStripChart d) closedStrip)

local notation "e" => unaryFullStripChart d
local notation "Q" => polygonData D d
local notation "g" => stripMap v

include hMap in
private theorem stripMap_eq_at_open (p : ℝ × ℝ) (hp : p ∈ openStrip) :
    g =ᶠ[𝓝 p] u ∘ e :=
  mem_of_superset (openStrip_open.mem_nhds hp)
    (fun _ hq ↦ hMap (closedStrip_of_open hq))

include hu hMap in
/-- The native equation holds in one unary source exactly when it holds in the other. -/
theorem unaryMap_equation_iff :
    (∀ z ∈ openDisc,
      (Q).derivative u z Complex.I = (Q).complexStructure z (u z) ((Q).derivative u z 1)) ↔
    ∀ p ∈ openStrip, mfderiv 𝓘(ℝ, ℝ × ℝ) I g p (1, 0) +
      D.complexStructure.tangentEndomorphism (p.2, g p) (stripTimeDerivative D v p) = 0 := by
  rw [polygonData_equation_fullStrip_iff D d u hu]
  constructor <;> intro h p hp <;> have he := stripMap_eq_at_open d u v hMap p hp
  · rw [stripTimeDerivative, he.eq_of_nhds,
      he.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := I)]
    exact h p hp
  · have hh := h p hp
    rw [stripTimeDerivative, he.eq_of_nhds,
      he.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := I)] at hh
    exact hh

include hu hMap in
/-- The literal compactified-strip map has the conformally transformed
native polygon density. -/
theorem unaryMap_density {p : ℝ × ℝ} (hp : p ∈ openStrip) :
    stripDensity D v p = Complex.normSq (fderiv ℝ e p (1, 0)) * (Q).energyDensity u (e p) := by
  have he := stripMap_eq_at_open d u v hMap p hp
  rw [stripDensity, stripTimeDerivative, he.eq_of_nhds,
    he.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := I)]
  exact polygonData_density_fullStrip D d u hu hp

include hu hMap in
/-- The two actual source integrability requirements agree. -/
theorem unaryMap_finiteEnergy_iff :
    IntegrableOn ((Q).energyDensity u) openDisc ↔ IntegrableOn (stripDensity D v) openStrip := by
  rw [integrableOn_fullStrip_iff d]
  constructor <;> intro h
  · exact h.congr_fun (fun _ hp ↦ (unaryMap_density D d u v hu hMap hp).symm)
      openStrip_open.measurableSet
  · exact h.congr_fun (fun _ hp ↦ unaryMap_density D d u v hu hMap hp)
      openStrip_open.measurableSet

include hu hMap in
/-- The actual unweighted geometric energies agree without an extra source factor. -/
theorem unaryMap_energy :
    (∫ z in openDisc, (Q).energyDensity u z) = ∫ p in openStrip, stripDensity D v p := by
  rw [integral_fullStrip d]
  exact setIntegral_congr_fun openStrip_open.measurableSet
    (fun _ hp ↦ (unaryMap_density D d u v hu hMap hp).symm)

end JainFirst.Floer.UnaryStrip
