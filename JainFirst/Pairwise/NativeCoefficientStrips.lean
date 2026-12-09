module

public import JainFirst.Pairwise.NativeCoefficientAssembly
public import JainFirst.StripPrismNativeCore
public import JainFirst.TrineAmbientForm
public import JainFirst.Floer.HamiltonianStationaryClassCore
public import JainFirst.Pairwise.NativeCoefficientGauge
public import JainFirst.StripCompactnessStripClassesCore

/-! Native weights on actual compactified Floer strips and their geometric cuts.
All coefficient data are constructed from the preceding native characters. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open scoped Manifold BigOperators

namespace JainFirst.Pairwise.NativeTorusWeights

open NativeTrineWeights JainFirst.Floer

variable {K : Type} [Field K]

/-- The two original native subsets are exactly the boundary labels of the strip API. -/
theorem nativeLabels_eq_stripLabels :
    nativeLabels = stripLabels (nativeLabels false) (nativeLabels true) := by
  funext b
  cases b <;> rfl

/-- The constructed coefficient weight of an actual Floer strip in the native sphere product. -/
def nativeStripWeight (lambda : Fin 3 → Kˣ) {D : StripData trineProductForm}
    {input output : HamiltonianChord D (nativeLabels false) (nativeLabels true)}
    (u : Strip D input output) : Kˣ :=
  nativePolygonWeight lambda u.polygonClass

/-- Every actual stationary native strip has coefficient one, even for a nonconstant chord. -/
theorem nativeStripWeight_stationary (lambda : Fin 3 → Kˣ) {D : StripData trineProductForm}
    {input output : HamiltonianChord D (nativeLabels false) (nativeLabels true)}
    (u : Strip D input output) (hu : SplitProduct.StationaryStrip D u) :
    nativeStripWeight lambda u = 1 := by
  unfold nativeStripWeight nativePolygonWeight
  erw [stationaryStrip_polygonClass_zero u hu, map_zero]
  rfl

/-- The actual constructed constant-in-length chord strip has coefficient one. -/
theorem nativeStripWeight_chordStationary (lambda : Fin 3 → Kˣ) (D : StripData trineProductForm)
    (x : HamiltonianChord D (nativeLabels false) (nativeLabels true)) :
    nativeStripWeight lambda (chordStationaryStrip D x) = 1 :=
  nativeStripWeight_stationary lambda _ (chordStationaryStrip_stationary D x)

/-- A geometric strip rectangle is evaluated using its actual two labelled boundary curves. -/
def nativeRectangleWeight (lambda : Fin 3 → Kˣ) (f : C(ℝ × ℝ, TrineProduct))
    (g : ∀ b, C(ℝ, nativeLabels b)) (a b : ℝ) : Kˣ :=
  nativePolygonWeight lambda (StripPrism.rectangleClass nativeLabels f g a b)

/-- Weights multiply under every actual vertical rectangle cut; its prism is already constructed. -/
theorem nativeRectangleWeight_cut (lambda : Fin 3 → Kˣ) (f : C(ℝ × ℝ, TrineProduct))
    (g : ∀ b, C(ℝ, nativeLabels b))
    (hbot : ∀ s, f (s, 0) = (g false s : TrineProduct))
    (htop : ∀ s, f (s, 1) = (g true s : TrineProduct)) (a b c : ℝ) :
    nativeRectangleWeight lambda f g a c =
      nativeRectangleWeight lambda f g a b * nativeRectangleWeight lambda f g b c := by
  unfold nativeRectangleWeight
  rw [StripPrism.rectangleClass_cut nativeLabels f g hbot htop a b c, nativePolygonWeight_add]

/-- The native strip weight is the weight of the actual geometric rectangle representative. -/
theorem nativeStripWeight_eq_rectangle (lambda : Fin 3 → Kˣ) {D : StripData trineProductForm}
    {input output : HamiltonianChord D (nativeLabels false) (nativeLabels true)}
    (u : Strip D input output) :
    nativeStripWeight lambda u = nativeRectangleWeight lambda u.prismMap u.prismSides 0 1 := by
  unfold nativeStripWeight nativeRectangleWeight
  rw [u.polygonClass_eq_rectangleClass]
  rfl

/-- The coefficient of an actual native Floer strip factors over its two actual cut rectangles. -/
theorem nativeStripWeight_cut (lambda : Fin 3 → Kˣ) {D : StripData trineProductForm}
    {input output : HamiltonianChord D (nativeLabels false) (nativeLabels true)}
    (u : Strip D input output) (b : ℝ) :
    nativeStripWeight lambda u =
      nativeRectangleWeight lambda u.prismMap u.prismSides 0 b *
        nativeRectangleWeight lambda u.prismMap u.prismSides b 1 := by
  rw [nativeStripWeight_eq_rectangle]
  exact nativeRectangleWeight_cut lambda u.prismMap u.prismSides
    u.prismMap_bottom u.prismMap_top 0 b 1

/-- An iterated actual rectangle decomposition has the product of the constructed weights. -/
theorem nativeRectangleWeight_partition (lambda : Fin 3 → Kˣ) (f : C(ℝ × ℝ, TrineProduct))
    (g : ∀ b, C(ℝ, nativeLabels b))
    (hbot : ∀ s, f (s, 0) = (g false s : TrineProduct))
    (htop : ∀ s, f (s, 1) = (g true s : TrineProduct)) (x : ℕ → ℝ) (n : ℕ) :
    nativeRectangleWeight lambda f g (x 0) (x (n + 1)) =
      ∏ i ∈ Finset.range (n + 1), nativeRectangleWeight lambda f g (x i) (x (i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [nativeRectangleWeight_cut lambda f g hbot htop (x 0) (x (n + 1)) (x (n + 2)), ih]
    exact (Finset.prod_range_succ _ (n + 1)).symm

/-- For actual strips with the same chords, changing the common evaluation has the same gauge ratio. -/
theorem nativeStripEvaluation_ratio_same_chords (lambda : Fin 3 → Kˣ)
    (E : PolygonClass (TopCat.of TrineProduct) nativeLabels →ₗ[ℤ] Additive Kˣ)
    (hdisc : ∀ (b : Bool)
      (B : ↥((nativeLabelPair b).singularHomology (ModuleCat.of ℤ ℤ) 2)),
      E (PolygonClass.disc (X := TopCat.of TrineProduct) nativeLabels b B) =
        nativeLabelCharacter lambda b B)
    {D : StripData trineProductForm}
    {input output : HamiltonianChord D (nativeLabels false) (nativeLabels true)}
    (u v : Strip D input output) :
    (E u.polygonClass).toMul / nativeStripWeight lambda u =
      (E v.polygonClass).toMul / nativeStripWeight lambda v := by
  have h := nativeEvaluation_difference_same_boundary lambda E hdisc u.polygonClass v.polygonClass
    (u.boundary_polygonClass_eq v)
  exact congrArg Additive.toMul h

end JainFirst.Pairwise.NativeTorusWeights
