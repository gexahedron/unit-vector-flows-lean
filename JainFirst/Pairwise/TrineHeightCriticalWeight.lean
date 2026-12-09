module

public import JainFirst.Pairwise.TrineHeightCriticalClass
public import JainFirst.Pairwise.NativeCoefficientStrips
public import JainFirst.Pairwise.TrineLowEnergyWeights
public import JainFirst.Native.BlockC2ClassNaturality
import all JainFirst.Pairwise.TrineLowEnergyWeights
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Pairwise.NativeCoefficientAssembly

/-!
# The original coefficient of a critical boundary degeneration

Actual class excision, after the physical neck image estimate, identifies
the original unshifted strip coefficient with the constructed character of
its actual disc class. The stationary Hamiltonian principal contributes
the unit coefficient; no separate weight-conservation hypothesis is used.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 StripCompactness NativeTorusWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

local notation "A" => TopCat.of TrineProduct
local notation "L" => stripLabels globalTrine globalEquators
local notation "Zₘ" => ModuleCat.of ℤ ℤ

theorem criticalGlobalLabelToNative_mapsTo (b : Bool) :
    MapsTo (𝟙 A) (L b) (nativeLabels b) := by
  cases b
  · exact fun _ hp ↦ hp
  · intro p hp
    change p ∈ nativeLabels true
    rw [← globalEquators_eq_nativeLabels]
    exact hp

/-- Identity on the actual ambient maps, retaining the two boundary names
while changing their equal set descriptions. -/
def trineGlobalClassToNative : PolygonClass A L ⟶ PolygonClass A nativeLabels :=
  PolygonClass.map (X := A) (Y := A) L nativeLabels (𝟙 A) id
    criticalGlobalLabelToNative_mapsTo

/-- The same original physical disc class in the existing native label group. -/
def trinePhysicalDiscClassToNative (upper : Bool)
    (B : DiscClass (if upper then globalEquators else globalTrine)) :
    ↥((nativeLabelPair upper).singularHomology Zₘ 2) := by
  cases upper with
  | false =>
      exact TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (𝟙 A) (criticalGlobalLabelToNative_mapsTo false)) Zₘ 2 B
  | true =>
      exact TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (𝟙 A) (criticalGlobalLabelToNative_mapsTo true)) Zₘ 2 B

/-- The actual label change commutes with the original relative disc inclusion. -/
theorem trineGlobalClassToNative_disc (upper : Bool)
    (B : DiscClass (if upper then globalEquators else globalTrine)) :
    trineGlobalClassToNative (trineNativeBoundaryClosedClass upper B).val =
      PolygonClass.disc (X := A) nativeLabels upper (trinePhysicalDiscClassToNative upper B) := by
  cases upper with
  | false =>
      exact Native.Slice.Block.polygonClass_map_disc (X := A) (Y := A)
        L nativeLabels (𝟙 A) id criticalGlobalLabelToNative_mapsTo false B
  | true =>
      exact Native.Slice.Block.polygonClass_map_disc (X := A) (Y := A)
        L nativeLabels (𝟙 A) id criticalGlobalLabelToNative_mapsTo true B

/-- The actual strip label adapter is the same map on integral polygon classes. -/
theorem trineGlobalClassToNative_strip {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D input output) :
    trineGlobalClassToNative u.polygonClass = (nativeLabelStrip u).polygonClass := by
  rw [u.polygonClass_eq_signedSquareClass,
    (nativeLabelStrip u).polygonClass_eq_signedSquareClass]
  change PolygonClass.map L nativeLabels (𝟙 A) id criticalGlobalLabelToNative_mapsTo
    (signedSquareClass L false true u.map u.atLower u.atUpper) = _
  rw [signedSquareClass_map]
  rfl

/-- The existing native coefficient character on a physical boundary disc,
with its literal lower or upper label. -/
def trineNativeBoundaryWeight {K : Type} [Field K] (lambda : Fin 3 → Kˣ)
    (upper : Bool) (B : DiscClass (if upper then globalEquators else globalTrine)) : Kˣ :=
  nativePolygonWeight lambda (trineGlobalClassToNative (trineNativeBoundaryClosedClass upper B).val)

/-- This is precisely the previously constructed character of the actual
native relative class; no new coefficient evaluation is chosen. -/
theorem trineNativeBoundaryWeight_eq_character {K : Type} [Field K]
    (lambda : Fin 3 → Kˣ) (upper : Bool)
    (B : DiscClass (if upper then globalEquators else globalTrine)) :
    trineNativeBoundaryWeight lambda upper B =
      (nativeLabelCharacter lambda upper (trinePhysicalDiscClassToNative upper B)).toMul := by
  rw [trineNativeBoundaryWeight, trineGlobalClassToNative_disc]
  exact congrArg Additive.toMul (nativePolygonEvaluation_disc lambda upper _)

namespace TrineHeightCriticalBoundaryProfile

/-- The native coefficient on the original unshifted sequence is eventually
the character of the actual retained disc. Its geometric neck estimate is
the sole additional input; class and coefficient conservation are conclusions. -/
theorem physicalFirstDisc_source_nativeWeight_of_neck
    {K : Type} [Field K] (lambda : Fin 3 → Kˣ)
    {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    {u : ℕ → Strip D input output} (P : TrineHeightCriticalBoundaryProfile u)
    (ε : ℝ)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi) {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource trineSpatialInclusion
      upper P.point (2 * Real.pi))
    (d : HolomorphicDisc I₃ (if upper then globalEquators else globalTrine)
      (D.complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = Sum.inr d) (hNeck : P.PhysicalDiscNeckControl w d) :
    ∀ᶠ n in atTop, nativeStripWeight lambda (nativeLabelStrip (u (P.subsequence (w.sub n)))) =
      trineNativeBoundaryWeight lambda upper d.val.relClass := by
  filter_upwards [P.physicalFirstDisc_source_class_of_neck ε hH hε hπ w d hd hNeck]
    with n hn
  change nativePolygonWeight lambda (nativeLabelStrip (u (P.subsequence (w.sub n)))).polygonClass = _
  rw [← trineGlobalClassToNative_strip]
  exact congrArg (fun B ↦ nativePolygonWeight lambda (trineGlobalClassToNative B)) hn

end TrineHeightCriticalBoundaryProfile

end JainFirst.Pairwise.TrineAmbient
