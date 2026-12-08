module

public import JainFirst.Unconditional.BrokenEndAcceptance.Core

/-!
# Broken-end acceptance: the named class-fibre collar

Blueprint action `strip-gluing--broken-end-acceptance`.

`ClassFibreCollar D a b input output hData d hLa hLb B` is the named structure of a punctured collar of the
one-dimensional stratum `D.OneDimensionalPolygons ![a, b] (unaryInputs D a b input) output B` of the class
fibre of `B`, realized by strips: its parameter interval `Ioo 0 radius`, its strip at each parameter, its open
image, the homeomorphism `chart` from the interval onto the image, the native configuration at each parameter
together with

* `native_strip`: the native strip read back from the configuration (`unaryConfigurationStrip`) IS the strip
  of the collar at that parameter;
* `native_moduliPoint`: the configuration represents the collar point;
* `chart_transport`: the collar point is the strip point transported through the inverse of the published
  homeomorphism `unaryConfigurationModuliHomeomorph`.

`ClassFibreCollar.ofStrip` constructs it from a strip curve `w` whose translation-quotient curve is an open
embedding and whose strips all have labelled class `B`: the native configuration is the strip filled at the
fixed mark `d`, and no other choice is made. `ClassFibreCollar.passage`: passage back to `StripModuli` gives
exactly the strip point. `ClassFibreCollar.acceptancePrefix`: a projection of the second conjunct of
`NativeInterface.V2.NativeEndGluingAcceptance` (interval, open image, homeomorphism, native configurations
representing the collar points); its first conjunct and the Sobolev and frame data are not part of it.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology JainFirst.Floer
open JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction
open JainFirst.Unconditional.NativeStripConvergence
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.BrokenEndAcceptance

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- **A punctured strip collar realized in its native class fibre.** The parameter interval is
`Ioo 0 radius`; `chart` is a homeomorphism onto the open subset `image` of the one-dimensional stratum of the
class fibre of `B`; at every parameter the native configuration `native t` has read-back strip `strip t` and
represents the collar point, which is the transport of the strip point of `strip t` through the inverse of
the published homeomorphism `unaryConfigurationModuliHomeomorph D a b input output hData d hLa hLb`. -/
structure ClassFibreCollar (D : NativeInterface.Geometry (form := form) L) (a b : O)
    (input output : D.Generators a b)
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a, b] d =
      ⟨UnaryStrip.polygonData (D.pairData a b) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
    (d : PolygonDomain 1) (hLa : IsClosed (L a)) (hLb : IsClosed (L b))
    (B : NativeInterface.RelativeClass L) where
  /-- The length of the parameter interval. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- The nonstationary strip at each parameter. -/
  strip : Ioo (0 : ℝ) radius → {v : Strip (D.pairData a b) input output // v.Nonstationary}
  /-- The image of the collar in the one-dimensional stratum of the class fibre of `B`. -/
  image : Set (D.OneDimensionalPolygons ![a, b] (unaryInputs D a b input) output B)
  isOpen_image : IsOpen image
  /-- The collar homeomorphism from the parameter interval onto the image. -/
  chart : Ioo (0 : ℝ) radius ≃ₜ image
  /-- The native unary configuration at each parameter. -/
  native : Ioo (0 : ℝ) radius → D.Configurations ![a, b] (unaryInputs D a b input) output
  native_strip : ∀ t, unaryConfigurationStrip D a b input output hData (native t) = strip t
  native_moduliPoint : ∀ t,
    moduliPoint D ![a, b] (unaryInputs D a b input) output (native t) = (chart t).val.val.val
  chart_transport : ∀ t, (chart t).val.val.val =
    (unaryConfigurationModuliHomeomorph D a b input output hData d hLa hLb).symm
      (stripPoint (D.pairData a b) input output (strip t))

variable {D : NativeInterface.Geometry (form := form) L} {a b : O}
  (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![a, b] d =
    ⟨UnaryStrip.polygonData (D.pairData a b) d,
      explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a b) d)⟩)
  (d : PolygonDomain 1) (hLa : IsClosed (L a)) (hLb : IsClosed (L b))
  {input output : D.Generators a b} {B : NativeInterface.RelativeClass L}

/-- The curve in the one-dimensional stratum of the class fibre of `B` of a strip curve whose quotient curve
is an open embedding and whose strips have labelled class `B`: the moduli points of the strips filled at the
mark `d`. -/
def stripPolygonCurve {ε : ℝ}
    (w : Ioo (0 : ℝ) ε → {v : Strip (D.pairData a b) input output // v.Nonstationary})
    (hw : IsOpenEmbedding (fun t ↦ stripPoint (D.pairData a b) input output (w t)))
    (hB : ∀ t, stripClassWithLabels D a b (w t).val = B) :
    Ioo (0 : ℝ) ε → D.OneDimensionalPolygons ![a, b] (unaryInputs D a b input) output B :=
  polygonCurve (moduliCurve hData d hLa hLb w) (isOpenEmbedding_moduliCurve hData d hLa hLb w hw)
    (fun t ↦ (moduliClass_moduliCurve hData d hLa hLb w t).trans (hB t))

/-- The polygon curve of a strip curve is an open embedding into the one-dimensional stratum. -/
theorem isOpenEmbedding_stripPolygonCurve {ε : ℝ}
    (w : Ioo (0 : ℝ) ε → {v : Strip (D.pairData a b) input output // v.Nonstationary})
    (hw : IsOpenEmbedding (fun t ↦ stripPoint (D.pairData a b) input output (w t)))
    (hB : ∀ t, stripClassWithLabels D a b (w t).val = B) :
    IsOpenEmbedding (stripPolygonCurve hData d hLa hLb w hw hB) :=
  isOpenEmbedding_polygonCurve _ _

/-- The moduli point of the polygon curve at `t` is that of the strip `w t` filled at the mark `d`. -/
theorem stripPolygonCurve_val {ε : ℝ}
    (w : Ioo (0 : ℝ) ε → {v : Strip (D.pairData a b) input output // v.Nonstationary})
    (hw : IsOpenEmbedding (fun t ↦ stripPoint (D.pairData a b) input output (w t)))
    (hB : ∀ t, stripClassWithLabels D a b (w t).val = B) (t : Ioo (0 : ℝ) ε) :
    (stripPolygonCurve hData d hLa hLb w hw hB t).val.val =
      moduliPoint D ![a, b] (unaryInputs D a b input) output
        (unaryConfigurationOfStrip D a b input output hData d hLa hLb (w t)) := rfl

/-- **The construction.** A strip curve `w` on `Ioo 0 ε` whose translation-quotient curve is an open embedding
and whose strips all have labelled class `B` is realized in the class fibre of `B`: the image is the range of
`stripPolygonCurve`, the chart is its embedding homeomorphism, and the native configuration at `t` is the strip
`w t` filled at the mark `d`. -/
def ClassFibreCollar.ofStrip (ε : ℝ) (hε : 0 < ε)
    (w : Ioo (0 : ℝ) ε → {v : Strip (D.pairData a b) input output // v.Nonstationary})
    (hw : IsOpenEmbedding (fun t ↦ stripPoint (D.pairData a b) input output (w t)))
    (hB : ∀ t, stripClassWithLabels D a b (w t).val = B) :
    ClassFibreCollar D a b input output hData d hLa hLb B where
  radius := ε
  radius_pos := hε
  strip := w
  image := range (stripPolygonCurve hData d hLa hLb w hw hB)
  isOpen_image := (isOpenEmbedding_stripPolygonCurve hData d hLa hLb w hw hB).isOpen_range
  chart := (isOpenEmbedding_stripPolygonCurve hData d hLa hLb w hw hB).isEmbedding.toHomeomorph
  native t := unaryConfigurationOfStrip D a b input output hData d hLa hLb (w t)
  native_strip t := unaryConfigurationStrip_ofStrip hData d hLa hLb (w t)
  native_moduliPoint t := by
    rw [IsEmbedding.toHomeomorph_apply_coe]
    rfl
  chart_transport t := by
    rw [IsEmbedding.toHomeomorph_apply_coe]
    exact (symm_stripPoint hData d hLa hLb (w t)).symm

namespace ClassFibreCollar

section OfStrip

variable {ε : ℝ} (hε : 0 < ε)
  (w : Ioo (0 : ℝ) ε → {v : Strip (D.pairData a b) input output // v.Nonstationary})
  (hw : IsOpenEmbedding (fun t ↦ stripPoint (D.pairData a b) input output (w t)))
  (hB : ∀ t, stripClassWithLabels D a b (w t).val = B)

/-- The parameter interval of the construction is `Ioo 0 ε`. -/
theorem ofStrip_radius : (ofStrip hData d hLa hLb ε hε w hw hB).radius = ε := rfl

/-- The strip of the construction at `t` is `w t`. -/
theorem ofStrip_strip (t : Ioo (0 : ℝ) ε) : (ofStrip hData d hLa hLb ε hε w hw hB).strip t = w t := rfl

/-- The native configuration of the constructed collar is the strip filled at the mark `d`. -/
theorem ofStrip_native (t : Ioo (0 : ℝ) ε) :
    (ofStrip hData d hLa hLb ε hε w hw hB).native t =
      unaryConfigurationOfStrip D a b input output hData d hLa hLb (w t) := rfl

/-- The chart of the construction is the polygon curve. -/
theorem ofStrip_chart_apply (t : Ioo (0 : ℝ) ε) :
    ((ofStrip hData d hLa hLb ε hε w hw hB).chart t).val = stripPolygonCurve hData d hLa hLb w hw hB t :=
  (isOpenEmbedding_stripPolygonCurve hData d hLa hLb w hw hB).isEmbedding.toHomeomorph_apply_coe t

end OfStrip

variable {hData d hLa hLb} (c : ClassFibreCollar D a b input output hData d hLa hLb B)

/-- **Passage back to `StripModuli`** gives exactly the strip point of the collar strip. -/
theorem passage (t : Ioo (0 : ℝ) c.radius) :
    unaryConfigurationModuliHomeomorph D a b input output hData d hLa hLb (c.chart t).val.val.val =
      stripPoint (D.pairData a b) input output (c.strip t) := by
  rw [c.chart_transport t, Homeomorph.apply_symm_apply]

/-- The same in the form of the transport `unaryPolygonStripPoint` used by the strip-gluing consumer
`Gluing.gluingAtFace_of_stripGluing`. -/
theorem unaryPolygonStripPoint_chart (t : Ioo (0 : ℝ) c.radius) :
    unaryPolygonStripPoint hData d hLa hLb input output B (c.chart t).val =
      stripPoint (D.pairData a b) input output (c.strip t) :=
  c.passage t

/-- Every collar point lies in the class fibre of `B`. -/
theorem moduliClass_chart (t : Ioo (0 : ℝ) c.radius) :
    D.moduliClass ![a, b] (unaryInputs D a b input) output (c.chart t).val.val.val = B :=
  (c.chart t).val.val.property

/-- The native moduli point of the configuration at `t` is the strip point transported through the inverse of
the published homeomorphism. -/
theorem moduliPoint_native (t : Ioo (0 : ℝ) c.radius) :
    moduliPoint D ![a, b] (unaryInputs D a b input) output (c.native t) =
      (unaryConfigurationModuliHomeomorph D a b input output hData d hLa hLb).symm
        (stripPoint (D.pairData a b) input output (c.strip t)) :=
  (c.native_moduliPoint t).trans (c.chart_transport t)

/-- The native strip of the configuration at `t` has literally the map of the collar strip. -/
theorem native_map (t : Ioo (0 : ℝ) c.radius) :
    (unaryConfigurationStrip D a b input output hData (c.native t)).val.map = (c.strip t).val.map := by
  rw [c.native_strip t]

/-- The collar is an open embedding of the parameter interval into the one-dimensional stratum. -/
theorem isOpenEmbedding_chart :
    IsOpenEmbedding (fun t : Ioo (0 : ℝ) c.radius ↦ ((c.chart t : c.image) :
      D.OneDimensionalPolygons ![a, b] (unaryInputs D a b input) output B)) :=
  c.isOpen_image.isOpenEmbedding_subtypeVal.comp c.chart.isOpenEmbedding

include c in
/-- **Consumer fit.** A projection of the second conjunct of
`NativeInterface.V2.NativeEndGluingAcceptance`: a positive interval, an open subset of the one-dimensional
stratum, a homeomorphism onto it and native configurations representing its points. The first conjunct of
that acceptance and its Sobolev and frame data are not part of this statement. -/
theorem acceptancePrefix :
    ∃ (ε : ℝ) (U : Set (D.OneDimensionalPolygons ![a, b] (unaryInputs D a b input) output B)),
      0 < ε ∧ IsOpen U ∧
      ∃ (e : Ioo (0 : ℝ) ε ≃ₜ U)
        (native : Ioo (0 : ℝ) ε → D.Configurations ![a, b] (unaryInputs D a b input) output),
        ∀ t, moduliPoint D ![a, b] (unaryInputs D a b input) output (native t) = (e t).val.val.val :=
  ⟨c.radius, c.image, c.radius_pos, c.isOpen_image, c.chart, c.native, c.native_moduliPoint⟩

end ClassFibreCollar

end JainFirst.Unconditional.BrokenEndAcceptance
