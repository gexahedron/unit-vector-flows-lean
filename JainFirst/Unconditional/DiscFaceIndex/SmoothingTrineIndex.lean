module

public import JainFirst.Native.NativeDiscFacePreglueTrineFibre
public import JainFirst.Pairwise.NativeBaseStageRelativeStationaryIndex
public import JainFirst.Pairwise.NativeBaseStagePacketLocalFredholm
public import JainFirst.Pairwise.NativeBaseStageOriginalPacket
public import JainFirst.Pairwise.TrineHeightCriticalDiscIndex
public import JainFirst.Pairwise.TrineHeightChords
public import JainFirst.Pairwise.TrineNativeClassArea
public import JainFirst.Floer.HamiltonianStationaryClassCore
public import JainFirst.Floer.V4.PairExistence.SphereStripCertifiedTransport

/-!
# Disc-face index two at the local trine datum `S = F.data a` (class ⇒ index)

Part (I3) of the lane `disc_face_index/smoothing` (action `local-index-gluing--disc-face-index`).

**The index.** For a strip `g` of the local trine datum `S = F.data a` the retained full strip
Fredholm index at the weight `δ` is the integer of `TrineSpatialSectionHasIndex g T δ n`
(`Pairwise/TrineSpatialSectionHeightFredholm.lean:68`), for a certified product transport `T`
of `g`: the actual weighted spatial-chart derivative on the full native boundary carrier is
Fredholm of index `n`. This is the object of every trine index theorem
(`LocalRelativeChainEnergyIndexAt`, `TrineSpatialFiniteChainIndexAdditivity`,
`TrineSpatialGluingNativeIndexData`) and of the Open action
`local-index-gluing--trine-coherent-recovered-index-two` ("admits an actual full native section
realization of Fredholm index two at δ"). `TrineNativeIndexTwo g δ` below records "index two"
in the strongest form: a certified realization of index two exists, and every certified
realization has index two.

**The inputs** (both retained fields of the one original local selection at the SAME `F, a, δ`):
* `hAcc : PairRegularityAcceptance (F.data a) … 4 δ …` (a field of `OriginalLocalPacket`): a
  certified realization exists at `δ` (`trineHeight_actualIndex_of_pairAcceptance`,
  `Pairwise/NativeBaseStagePacketLocalFredholm.lean:168`);
* `hRel : LocalRelativeChainEnergyIndexAt (F.data a) δ` (`Pairwise/NativeBaseStageRelativeEnergyMaslov.lean:36`),
  retained together with `OriginalLocalPacket` by `originalLocalPacket_selector_with_relativeChainEnergyIndex`
  and by the ordinary selection `selectedWeightOrder_with_originalPacket_and_registeredBaseRelativeIndices`.

**The route.** For `g : Strip S x x` the relative law on the matched two-component chain `[g, g]`
gives `E(g) = π n` (the stationary main is not needed; its index zero is the same law,
`LocalRelativeChainEnergyIndexAt.stationary_nativeIndex_eq_zero`). With the constant ends of the
first-height datum the native class area of `g` is its energy. With the class of a disc face
(the class of the stationary strip, which is zero, plus the closed class of the attached
Maslov-two boundary disc) the area is `π · 2`. Hence `n = 2`.

No index, no class identity and no energy value is assumed: the class identity is the explicit
hypothesis `hg` on the single strip (it is supplied for genuine smoothings by Agent C's class
surgery, consumed in `Smoothing.lean`).
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscFaceIndex

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient
  JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov
  JainFirst.NativeDiscFacePreglue JainFirst.NativeInterface.V2 JainFirst.Pairwise.TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000

local notation "Iπ" => sphereProductModel (Fin 3)

local instance smoothingTrineIndexFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Retained full native index two of a strip of the local trine datum at the weight `δ`.**
A certified product transport with a native full section realization of Fredholm index two
exists, and every certified native realization at `δ` has index two. -/
def TrineNativeIndexTwo {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    (g : Strip D input output) (δ : ℝ) : Prop :=
  (∃ T : StripProductTransport (trineSpatialIndexedMap g.map),
      (∀ j, SphereStripCertifiedTails
        (stripSphereCoordinate (trineSpatialIndexedMap g.map) j) (T.coords j).matrix) ∧
      TrineSpatialSectionHasIndex g T δ 2) ∧
    ∀ (T : StripProductTransport (trineSpatialIndexedMap g.map)),
      (∀ j, SphereStripCertifiedTails
        (stripSphereCoordinate (trineSpatialIndexedMap g.map) j) (T.coords j).matrix) →
      ∀ n : ℤ, TrineSpatialSectionHasIndex g T δ n → n = 2

/-- Under the relative energy–index law at `δ`, the matched chain `[g, g]` of a same-ended strip
gives: the energy of `g` is `π` times the index of every certified realization of `g`. -/
theorem sameEnd_energy_eq_pi_mul_index_of_relativeChain
    {D : StripData trineProductForm} {δ : ℝ} (hRel : LocalRelativeChainEnergyIndexAt D δ)
    {x : HamiltonianChord D globalTrine globalEquators} (g : Strip D x x)
    (T : StripProductTransport (trineSpatialIndexedMap g.map))
    (hCert : ∀ j, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap g.map) j) (T.coords j).matrix)
    {n : ℤ} (hn : TrineSpatialSectionHasIndex g T δ n) :
    g.energy = Real.pi * (n : ℝ) := by
  have h := hRel x x g T n hCert hn 1 (fun _ ↦ x) (fun _ ↦ x) (fun _ ↦ g) (fun _ ↦ T)
    (fun _ ↦ n) (fun _ ↦ hCert) (fun _ ↦ hn) rfl (fun _ ↦ rfl) rfl
  change g.energy - (∑ _i : Fin 2, g.energy) = Real.pi * ((n - (∑ _i : Fin 2, n) : ℤ) : ℝ) at h
  simp only [Fin.sum_univ_two] at h
  push_cast at h
  linarith

/-- For the first-height datum `F.data a` (`0 < εL < π`) every chord is constant, so the native
class area of a same-ended strip is its energy. -/
theorem trineSameEnd_classArea_eq_energy {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi)
    (F : TrineKleinHilbertHeightFamily εL) (aL : JainFirst.Analysis.HilbertParameters)
    {x : HamiltonianChord (F.data aL) globalTrine globalEquators} (g : Strip (F.data aL) x x) :
    trineNativeClassArea g.polygonClass = g.energy := by
  obtain ⟨other, input, hx⟩ :=
    firstSphereHeight_fourChord_classification (F.data aL) εL (F.height aL) hε hπ x
  rw [trineNativeClassArea_eq_energy_sub_hamiltonian g hx hx, sub_self, sub_zero]

/-- The native class area of a disc face: the class of the stationary strip (zero) plus the
closed class of the attached Maslov-two boundary disc of the face fibre has area `2π`. -/
theorem trineFace_classArea {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    {x : HamiltonianChord (F.data aL) globalTrine globalEquators} {side : Bool}
    (b : TrineFaceFibre F aL x side) :
    trineNativeClassArea ((chordStationaryStrip (F.data aL) x).polygonClass +
      (trineNativeBoundaryClosedClass side b.1.val).val) = 2 * Real.pi := by
  rw [chordStationaryStrip_polygonClass_zero, zero_add,
    trineNativeClassArea_eq_pi_mul_closedDeterminantMaslov]
  have h2 : trineNativeClosedDeterminantMaslov (trineNativeBoundaryClosedClass side b.1.val) = 2 :=
    b.1.property
  rw [h2]
  push_cast
  ring

/-- **(I3), uniqueness.** At a disc face of the local trine datum `S = F.data a`, every certified
native realization at `δ` of a same-ended strip whose original class is the stationary class plus
the closed class of the attached Maslov-two disc has index two. Only the relative energy–index law
at `δ` is used. -/
theorem trineFace_nativeIndex_eq_two_of_class {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi)
    {F : TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters} {δ : ℝ}
    (hRel : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    {x : HamiltonianChord (F.data aL) globalTrine globalEquators} {side : Bool}
    (b : TrineFaceFibre F aL x side) (g : Strip (F.data aL) x x)
    (hg : g.polygonClass = (chordStationaryStrip (F.data aL) x).polygonClass +
      (trineNativeBoundaryClosedClass side b.1.val).val)
    (T : StripProductTransport (trineSpatialIndexedMap g.map))
    (hCert : ∀ j, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap g.map) j) (T.coords j).matrix)
    {n : ℤ} (hn : TrineSpatialSectionHasIndex g T δ n) : n = 2 := by
  have hE := sameEnd_energy_eq_pi_mul_index_of_relativeChain hRel g T hCert hn
  have hA := trineSameEnd_classArea_eq_energy hε hπ F aL g
  rw [hg, trineFace_classArea b] at hA
  have hR : (n : ℝ) = 2 := by
    have : Real.pi * (n : ℝ) = Real.pi * 2 := by linarith
    exact mul_left_cancel₀ Real.pi_ne_zero this
  exact_mod_cast hR

/-- **(I3), retained index two.** With the retained original pair acceptance at `δ` (a certified
native realization exists) and the relative energy–index law at `δ`, every same-ended strip of the
local trine datum with the class of a disc face has retained full native index two. -/
theorem trineFace_nativeIndexTwo_of_class {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi)
    {F : TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters} {δ : ℝ}
    {gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ}
    (hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap)
    (hRel : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    {x : HamiltonianChord (F.data aL) globalTrine globalEquators} {side : Bool}
    (b : TrineFaceFibre F aL x side) (g : Strip (F.data aL) x x)
    (hg : g.polygonClass = (chordStationaryStrip (F.data aL) x).polygonClass +
      (trineNativeBoundaryClosedClass side b.1.val).val) :
    TrineNativeIndexTwo g δ := by
  have hSmooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) Iπ ∞
      (stripMap (trineSpatialIndexedMap g.map)) Floer.closedStrip :=
    contMDiff_toPi.comp_contMDiffOn g.smooth
  obtain ⟨T, hCert⟩ :=
    exists_stripProductTransport_certified (trineSpatialIndexedMap g.map) hSmooth
  obtain ⟨n, hn⟩ := trineHeight_actualIndex_of_pairAcceptance hε hπ F aL hAcc g T hCert
  have h2 := trineFace_nativeIndex_eq_two_of_class hε hπ hRel b g hg T hCert hn
  subst h2
  exact ⟨⟨T, hCert, hn⟩, fun T' hCert' m hm ↦
    trineFace_nativeIndex_eq_two_of_class hε hπ hRel b g hg T' hCert' hm⟩

/-- **(I3), from the retained packet.** The same, with the pair acceptance read from the whole
original local packet `OriginalLocalPacket` of the same `F, a, δ`. -/
theorem trineFace_nativeIndexTwo_of_originalPacket {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi)
    {F : TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    {rate δ : ℝ} (hPacket : OriginalLocalPacket εL hε hπ rate δ F aL)
    (hRel : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    {x : HamiltonianChord (F.data aL) globalTrine globalEquators} {side : Bool}
    (b : TrineFaceFibre F aL x side) (g : Strip (F.data aL) x x)
    (hg : g.polygonClass = (chordStationaryStrip (F.data aL) x).polygonClass +
      (trineNativeBoundaryClosedClass side b.1.val).val) :
    TrineNativeIndexTwo g δ := by
  obtain ⟨gap, hAcc, _⟩ := originalLocalPacket_nativeFields εL hε hπ rate δ F aL hPacket
  exact trineFace_nativeIndexTwo_of_class hε hπ hAcc hRel b g hg

/-- The class of a trine disc face with the (zero) stationary class dropped. -/
theorem trineFace_class_add_stationary {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    {x : HamiltonianChord (F.data aL) globalTrine globalEquators} {side : Bool}
    (b : TrineFaceFibre F aL x side) (g : Strip (F.data aL) x x)
    (hg : g.polygonClass = (trineNativeBoundaryClosedClass side b.1.val).val) :
    g.polygonClass = (chordStationaryStrip (F.data aL) x).polygonClass +
      (trineNativeBoundaryClosedClass side b.1.val).val := by
  rw [chordStationaryStrip_polygonClass_zero, zero_add, hg]

/-- **(I3), closed-class shape.** The same as `trineFace_nativeIndexTwo_of_class` when the class of
the strip is stated as the closed class of the attached disc alone. -/
theorem trineFace_nativeIndexTwo_of_closedClass {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi)
    {F : TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters} {δ : ℝ}
    {gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ}
    (hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap)
    (hRel : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    {x : HamiltonianChord (F.data aL) globalTrine globalEquators} {side : Bool}
    (b : TrineFaceFibre F aL x side) (g : Strip (F.data aL) x x)
    (hg : g.polygonClass = (trineNativeBoundaryClosedClass side b.1.val).val) :
    TrineNativeIndexTwo g δ :=
  trineFace_nativeIndexTwo_of_class hε hπ hAcc hRel b g (trineFace_class_add_stationary b g hg)

end JainFirst.Unconditional.DiscFaceIndex
