module

public import JainFirst.Floer.NormalizedPolygonClass
public import JainFirst.PaperFaithful.Pearl.NativeSelfChordCaps
public import JainFirst.PaperFaithful.Pearl.SplitSelfStripCappedClasses
import all JainFirst.NativeInterface.V2.Milestones
import all JainFirst.Floer.GeometricCounts
import all JainFirst.PaperFaithful.Pearl.SplitSelfStripCappedClasses
import all JainFirst.PaperFaithful.Pearl.SelfBraneSquareCanonicalCap

/-! When the actual unary polygon and strip agree in the signed convention,
the same physical reference caps give the same ordinary class and chord gauge. -/

public noncomputable section

open AlgebraicTopology CategoryTheory Convexity Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer Floer.SplitProduct

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2000000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : Geometry (form := form) L) (a : O)
  (caps : ∀ g : D.Generators a a,
    SelfChordReferenceCap (L a) g.val g.property.1 g.property.2.1)
  {input output : D.Generators a a}
  (v : Strip input output)

local notation "Ambient" => TopCat.of M

/-- The ordinary class of the physical capped strip maps to its literal
labelled cone class, using the same projected ambient chain in both label sets. -/
theorem disc_nativeSelfStripCappedClass :
    PolygonClass.disc (X := Ambient) L a
      (selfStripCappedClass (D.pairData a a) (L a) caps v) =
    closeSelfChordClass L a (caps output) (caps input) (stripClassWithLabels D a a v) := by
  let R := (TopPair.ofSubset (X := Ambient) (L a)).singularChainComplex Zₘ
  obtain ⟨z, hz, hzClass⟩ := selfBraneSquareCappedRelativeClass_rep (fun _ : Unit ↦ L a) ()
    v.map v.atLower v.atUpper (caps output) (caps input) v.atOutput v.atInput
  obtain ⟨z', hz', hzClass'⟩ := selfBraneSquareCappedRelativeClass_rep L a
    v.map v.atLower v.atUpper (caps output) (caps input) v.atOutput v.atInput
  have hCycles : z = z' := R.moduleCat_iCycles_injective 2 (hz.trans hz'.symm)
  have hClass : selfStripCappedClass (D.pairData a a) (L a) caps v =
      selfBraneSquareCappedRelativeClass L a v.map v.atLower v.atUpper
        (caps output) (caps input) v.atOutput v.atInput := by
    rw [selfStripCappedClass, ← hzClass, ← hzClass']
    change R.homologyπ 2 z = R.homologyπ 2 z'
    rw [hCycles]
  rw [hClass, stripClassWithLabels_self_eq_selfBraneSquareClass]
  exact disc_selfBraneSquareCappedRelativeClass L a v.map v.atLower v.atUpper
    (caps output) (caps input) v.atOutput v.atInput

variable (u : D.Configurations ![a, a] (unaryInputs D a a input) output)

local notation "labels" => FloerGeometry.sideLabels ![a, a]
local notation "signedClass" =>
  FilledPolygon.normalizedPolygonClassWithLabels L labels (Sigma.snd (Subtype.val u))

/-- Keep the raw coned polygon on the right and explicitly remove its
output reversal before closing with the canonical strip caps. -/
theorem disc_nativeSelfStripCappedClass_of_normalized_polygon
    (h : signedClass = stripClassWithLabels D a a v) :
    PolygonClass.disc (X := Ambient) L a
      (selfStripCappedClass (D.pairData a a) (L a) caps v) =
    closeSelfChordClass L a (caps output) (caps input)
      (u.val.2.polygonClassWithLabels L labels - outputReversalClass L output.val) := by
  change _ = closeSelfChordClass L a (caps output) (caps input) signedClass
  rw [h, disc_nativeSelfStripCappedClass]

variable {k : Type} [Field k] (w : PolygonClass (TopCat.of M) L →+ Additive kˣ)

local notation "capped" => selfStripCappedClass (D.pairData a a) (L a) caps v

/-- The signed polygon weight uses the original character and the existing
input and output units of the canonical cap gauge. -/
theorem normalized_unarySelfPolygon_weight_of_strip
    (hClass : signedClass = stripClassWithLabels D a a v) :
    (w signedClass).toMul =
      (w (PolygonClass.disc (X := Ambient) L a capped)).toMul *
        (w ((caps input).polygonClass L a)).toMul *
        (w ((caps output).polygonClass L a)).toMul⁻¹ := by
  rw [hClass, disc_nativeSelfStripCappedClass D a caps v]
  exact selfChord_openWeight_eq L a (caps output) (caps input) w (stripClassWithLabels D a a v)

/-- Using the raw coned class adds exactly its output reversal weight to
the signed cap formula. This factor is computed by the same evaluation. -/
theorem raw_unarySelfPolygon_weight_of_strip
    (hClass : signedClass = stripClassWithLabels D a a v) :
    (w (u.val.2.polygonClassWithLabels L labels)).toMul =
      ((w (PolygonClass.disc (X := Ambient) L a capped)).toMul *
        (w ((caps input).polygonClass L a)).toMul *
        (w ((caps output).polygonClass L a)).toMul⁻¹) *
        (w (outputReversalClass L output.val)).toMul := by
  rw [u.val.2.polygonClassWithLabels_eq_normalized_add L labels]
  change (w (signedClass + outputReversalClass L output.val)).toMul = _
  rw [map_add, toMul_add, normalized_unarySelfPolygon_weight_of_strip D a caps v u w hClass]

end JainFirst.NativeInterface.V2
