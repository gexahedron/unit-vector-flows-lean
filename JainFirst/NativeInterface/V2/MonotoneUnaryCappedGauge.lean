module

public import JainFirst.NativeInterface.V2.MonotoneUnaryCappedCount
public import JainFirst.CochainGauge
import all JainFirst.CurvedAInfinity
import all JainFirst.Floer.SplitProductCounts

/-! The original self differential and the physical capped-strip count
differential are intertwined by the actual reference-cap units. -/

public noncomputable section

open CategoryTheory TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer SplitProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

set_option allowUnsafeReducibility true in
attribute [local reducible] FloerCountData.cochainQuiver ParityLinearQuiver.ofHom

private theorem rescale_countDifferential {G k : Type} [Fintype G] [Field k]
    (d : (G →₀ k) →ₗ[k] (G →₀ k)) (c : G → G → k) (u : G → kˣ)
    (hc : ∀ x y, d (Finsupp.single x 1) y = c x y * ((u x : k) * (u y : k)⁻¹)) :
    (FloerCountData.rescale u).toLinearMap.comp d =
      (countDifferential c).comp (FloerCountData.rescale u).toLinearMap := by
  classical
  apply Finsupp.lhom_ext'
  intro x
  apply LinearMap.ext_ring
  apply Finsupp.ext
  intro y
  change FloerCountData.rescale u (d (Finsupp.single x 1)) y =
    countDifferential c (FloerCountData.rescale u (Finsupp.single x 1)) y
  have hsingle : FloerCountData.rescale u (Finsupp.single x (1 : k)) =
      (u x : k) • Finsupp.single x 1 := by
    ext z
    simp only [FloerCountData.rescale_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases hz : x = z
    · subst z
      simp
    · simp [hz]
  rw [FloerCountData.rescale_apply, hc, hsingle, map_smul]
  simp only [Finsupp.smul_apply, smul_eq_mul, countDifferential_single]
  have hy : (u y : k) ≠ 0 := Units.ne_zero _
  calc (u y : k) * (c x y * ((u x : k) * (u y : k)⁻¹)) =
      ((u y : k) * (u y : k)⁻¹) * ((u x : k) * c x y) := by ring
    _ = (u x : k) * c x y := by rw [mul_inv_cancel₀ hy, one_mul]

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : Geometry (form := form) L)
  (fR : Floer.V3.PositiveRigidFiniteness D)
  {k : Type} [Field k] [CharP k 2] [∀ a b, Fintype (D.Generators a b)]
  (w : PolygonClass (TopCat.of M) L →+ Additive kˣ)
  (hdegree : Floer.V3.CountParity D fR) (hboundary : Floer.V3.WeightedBoundary D fR w)
  (a : O)
  (caps : ∀ g : D.Generators a a,
    SelfChordReferenceCap (L a) g.val g.property.1 g.property.2.1)
  (h : UnaryStripRealization D a a)

/-- Multiplication by the original cap unit maps the native self differential
to the actual capped-strip differential. The diagonal map is a linear equivalence. -/
theorem monotoneCategory_cappedStrip_rescale :
    let : ∀ x y : D.Generators a a, Finite (IsolatedStrip x y) :=
      fun x y ↦ positiveRigidFiniteness_selfStrip D fR a x y h
    let dCap := countDifferential (fun x y : D.Generators a a ↦
      weightedCount (selfIsolatedStripCappedClass (D.pairData a a) (L a) caps x y)
        (fun B ↦ characterValue w (PolygonClass.disc (X := TopCat.of M) L a B)))
    let gauge := FloerCountData.rescale (fun g : D.Generators a a ↦
      Additive.toMul (α := kˣ) (w ((caps g).polygonClass L a)))
    gauge.toLinearMap.comp
        ((Floer.V3.monotoneCategory D fR w hdegree hboundary).m.differential a a) =
      dCap.comp gauge.toLinearMap := by
  dsimp only
  apply rescale_countDifferential
  intro x y
  exact monotoneCategory_unary_entry_cappedStripCount D fR w hdegree hboundary a caps x y h

end JainFirst.NativeInterface.V2
