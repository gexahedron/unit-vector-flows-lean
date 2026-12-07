module

public import JainFirst.Unconditional.DiscClassSurgery.General
public import JainFirst.Native.NativeDiscFacePreglueTrineFibre
public import JainFirst.Pairwise.TrineHeightSelectedConservation
public import JainFirst.Pairwise.TrineHeightStationaryPlanes
public import JainFirst.Pairwise.TrineHeightCriticalDiscIndex
public import JainFirst.Floer.HamiltonianStationaryClassCore

/-!
# The class of native strips close to a trine disc-face preglue

**(C4)** For the local trine datum `F.data a` of a trine Klein–Hilbert height family, a chord `x`
of `F.data a` from the trine to the equators, an element `b` of the complete original Maslov-two
evaluation fibre on either side (`TrineFaceFibre F a x upper`), a node, and native strips
`g n : Strip (F.data a) x x` whose sup-distance on the compact square to the published preglue
`trineFibrePreglue b node (hε n)` tends to zero along scales `ε n → 0⁺`: eventually

    (g n).polygonClass = (chordStationaryStrip (F.data a) x).polygonClass +
      (trineNativeBoundaryClosedClass upper b.1.val).val,

and, since the stationary strip has zero class (`stationaryStrip_polygonClass_zero`), eventually
`(g n).polygonClass = (trineNativeBoundaryClosedClass upper b.1.val).val`, the class shape of the
trine lanes (`Pairwise/TrineHeightCriticalClass.lean`). Also both neighbourhood forms.

No hypothesis beyond the sequence data: the structural inputs of the excision theorems are
`exists_trineSquareNeighborhoodRetracts`, `trineArcBrane_lagrangian`, `trineArcBrane_support`,
`isSymplectic_trineProductForm` (as in `Pairwise/TrineHeightCriticalClass.lean`), and the
holomorphicity for the frozen structure is `trineFibreDisc_physicalHolomorphic`.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscClassSurgery

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeDiscFacePreglue
open JainFirst.Pairwise.TrineAmbient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "B" => trineArcBrane

local instance : IsManifold (B false).model ∞ (B false).carrier :=
  trineArcBrane_isManifold false
local instance : IsManifold (B true).model ∞ (B true).carrier :=
  trineArcBrane_isManifold true
local instance : (B false).model.Boundaryless := trineArcBrane_boundaryless false
local instance : (B true).model.Boundaryless := trineArcBrane_boundaryless true
local instance : CompactSpace (B false).carrier := trineArcBrane_compactSpace false
local instance : CompactSpace (B true).carrier := trineArcBrane_compactSpace true

variable {εL : ℝ} (F : TrineKleinHilbertHeightFamily εL) (a : JainFirst.Analysis.HilbertParameters)

/-- **(C4), sequence form.** Native strips of the local trine datum uniformly close to the trine
fibre preglue of `b` at scales tending to zero eventually have the class of the stationary strip
plus the closed class of the attached trine/equator disc, on either side. -/
theorem eventually_trineSmoothing_class
    (x : HamiltonianChord (F.data a) globalTrine globalEquators) (upper : Bool)
    (b : TrineFaceFibre F a x upper) (node : ℝ)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (g : ℕ → Strip (F.data a) x x)
    (hclose : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ p : ChordInterval × ChordInterval,
      dist ((g n).map p) (trineFibrePreglue b node (hε n) p) < η) :
    ∀ᶠ n in atTop, (g n).polygonClass = (chordStationaryStrip (F.data a) x).polygonClass +
      (trineNativeBoundaryClosedClass upper b.1.val).val := by
  obtain ⟨_, ⟨ret⟩⟩ := exists_trineSquareNeighborhoodRetracts
  have hL₀ : range (B false).embedding = globalTrine := trineArcBrane_support false
  have hL₁ : range (B true).embedding = globalEquators := trineArcBrane_support true
  have hC₀ : IsCompact globalTrine := hL₀ ▸
    isCompact_range (trineArcBrane_lagrangian false).isEmbedding.continuous
  have hC₁ : IsCompact globalEquators := hL₁ ▸
    isCompact_range (trineArcBrane_lagrangian true).isEmbedding.continuous
  cases upper with
  | false =>
      have h := eventually_lowerDisc_class_of_close ret hC₀ hC₁ isSymplectic_trineProductForm
        (trineArcBrane_lagrangian false) hL₀.symm (fibreDisc b)
        (trineFibreDisc_physicalHolomorphic b) node ε hε hε₀ g hclose
      filter_upwards [h] with n hn
      rw [fibreDisc_class b] at hn
      exact hn
  | true =>
      have h := eventually_upperDisc_class_of_close ret hC₀ hC₁ isSymplectic_trineProductForm
        (trineArcBrane_lagrangian true) hL₁.symm (fibreDisc b)
        (trineFibreDisc_physicalHolomorphic b) node ε hε hε₀ g hclose
      filter_upwards [h] with n hn
      rw [fibreDisc_class b] at hn
      exact hn

/-- **(C4), sequence form, closed-class shape of the trine lanes.** The stationary strip has zero
class, so eventually the class is exactly the closed class of the attached disc. -/
theorem eventually_trineSmoothing_closedClass
    (x : HamiltonianChord (F.data a) globalTrine globalEquators) (upper : Bool)
    (b : TrineFaceFibre F a x upper) (node : ℝ)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (g : ℕ → Strip (F.data a) x x)
    (hclose : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ p : ChordInterval × ChordInterval,
      dist ((g n).map p) (trineFibrePreglue b node (hε n) p) < η) :
    ∀ᶠ n in atTop, (g n).polygonClass = (trineNativeBoundaryClosedClass upper b.1.val).val := by
  filter_upwards [eventually_trineSmoothing_class F a x upper b node ε hε hε₀ g hclose] with n hn
  rw [hn, stationaryStrip_polygonClass_zero (chordStationaryStrip (F.data a) x)
    (chordStationaryStrip_stationary (F.data a) x), zero_add]

/-- **(C4), neighbourhood form.** There are `ε₁, r > 0` such that every native strip of the local
trine datum within `r` (sup-distance on the compact square) of the trine fibre preglue at a scale
`ε < ε₁` has the class of the stationary strip plus the closed disc class. -/
theorem exists_trineSmoothing_class_nhd
    (x : HamiltonianChord (F.data a) globalTrine globalEquators) (upper : Bool)
    (b : TrineFaceFibre F a x upper) (node : ℝ) :
    ∃ ε₁ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ (ε : ℝ) (hε : 0 < ε), ε < ε₁ →
      ∀ g : Strip (F.data a) x x,
      (∀ p : ChordInterval × ChordInterval, dist (g.map p) (trineFibrePreglue b node hε p) < r) →
      g.polygonClass = (chordStationaryStrip (F.data a) x).polygonClass +
        (trineNativeBoundaryClosedClass upper b.1.val).val :=
  exists_uniform_of_sequential (fun g : Strip (F.data a) x x ↦ ⇑g.map)
    (fun _ hε ↦ ⇑(trineFibrePreglue b node hε))
    (fun g ↦ g.polygonClass = (chordStationaryStrip (F.data a) x).polygonClass +
      (trineNativeBoundaryClosedClass upper b.1.val).val)
    (fun ε hε hε₀ g hclose ↦ eventually_trineSmoothing_class F a x upper b node ε hε hε₀ g hclose)

/-- **(C4), neighbourhood form, closed-class shape.** -/
theorem exists_trineSmoothing_closedClass_nhd
    (x : HamiltonianChord (F.data a) globalTrine globalEquators) (upper : Bool)
    (b : TrineFaceFibre F a x upper) (node : ℝ) :
    ∃ ε₁ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ (ε : ℝ) (hε : 0 < ε), ε < ε₁ →
      ∀ g : Strip (F.data a) x x,
      (∀ p : ChordInterval × ChordInterval, dist (g.map p) (trineFibrePreglue b node hε p) < r) →
      g.polygonClass = (trineNativeBoundaryClosedClass upper b.1.val).val :=
  exists_uniform_of_sequential (fun g : Strip (F.data a) x x ↦ ⇑g.map)
    (fun _ hε ↦ ⇑(trineFibrePreglue b node hε))
    (fun g ↦ g.polygonClass = (trineNativeBoundaryClosedClass upper b.1.val).val)
    (fun ε hε hε₀ g hclose ↦
      eventually_trineSmoothing_closedClass F a x upper b node ε hε hε₀ g hclose)

end JainFirst.Unconditional.DiscClassSurgery
