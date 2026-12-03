module

public import JainFirst.Pairwise.TrineHeightCriticalClassRectangle
public import JainFirst.Pairwise.TrineHeightCriticalNodeHomogeneous
public import JainFirst.Pairwise.TrineHeightCriticalWeight
import all JainFirst.Floer.StripCore

/-!
# Integral class and coefficient conservation at the critical first disc

The actual half-annulus estimates produce the physical neck. Its original
affine convergence identifies the marked node, and the finite strip
coordinate converts it to the rectangular neck used by excision. Thus
the original unshifted source class and the existing native coefficient
are eventually exactly those of the retained first disc. All conclusions
use one and the same physical first-bubble witness and source subsequence.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient.TrineHeightCriticalBoundaryProfile

open Floer Floer.V4 StripCompactness NativeTorusWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Square" => ChordInterval × ChordInterval

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  {u : ℕ → Strip D input output} (P : TrineHeightCriticalBoundaryProfile u)

/-- The original physical radial neck converges to the retained principal
chord at the actual lower or upper boundary. -/
theorem physicalFirstDisc_radial_neck {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource trineSpatialInclusion
      upper P.point (2 * Real.pi))
    (d : HolomorphicDisc I₃ (if upper then globalEquators else globalTrine)
      (D.complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = Sum.inr d) :
    P.PhysicalRadialNeckControl w (input.val (if upper then chordFinish else chordStart)) := by
  apply P.physicalRadialNeckControl_of_homogeneous w
  intro η hη
  obtain ⟨b, hb, _hb1, R, hR, hN⟩ := P.homogeneousSource_neck_small w d hd hη
  exact ⟨b, hb, R, hR, hN⟩

/-- The actual disc's marked value equals the original principal chord
at its physical boundary label. No node identity is assumed. -/
theorem physicalFirstDisc_marked_node {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource trineSpatialInclusion
      upper P.point (2 * Real.pi))
    (d : HolomorphicDisc I₃ (if upper then globalEquators else globalTrine)
      (D.complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = Sum.inr d) :
    input.val (if upper then chordFinish else chordStart) = d.val 1 :=
  P.physicalFirstDisc_marked_node_of_radial w d hd (P.physicalFirstDisc_radial_neck w d hd)

/-- The genuine rectangular neck estimate for the original shifted source,
produced from its physical first disc and exact critical energy. -/
theorem physicalFirstDisc_neckControl {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource trineSpatialInclusion
      upper P.point (2 * Real.pi))
    (d : HolomorphicDisc I₃ (if upper then globalEquators else globalTrine)
      (D.complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = Sum.inr d) : P.PhysicalDiscNeckControl w d := by
  apply P.physicalFirstDisc_neckControl_of_radial w d hd
  rw [← P.physicalFirstDisc_marked_node w d hd]
  exact P.physicalFirstDisc_radial_neck w d hd

/-- Attachment to the literal principal map at the retained compact-square
boundary point, without changing either map or choosing a new marked value. -/
theorem physicalFirstDisc_attachment {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource trineSpatialInclusion
      upper P.point (2 * Real.pi))
    (d : HolomorphicDisc I₃ (if upper then globalEquators else globalTrine)
      (D.complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = Sum.inr d) :
    P.principalStrip.map (stripParameter P.point.re, chordParameter P.point.im) = d.val 1 := by
  rw [P.principalStrip_stationary]
  change input.val (chordParameter P.point.im) = d.val 1
  have htime : chordParameter P.point.im = (if upper then chordFinish else chordStart) := by
    rw [w.disc_point_im d hd]
    cases upper <;> norm_num [chordParameter, chordStart, chordFinish]
  rw [htime]
  exact P.physicalFirstDisc_marked_node w d hd

/-- Eventual equality of the original unshifted integral source class and
the actual labelled first-disc class, with all neck premises discharged. -/
theorem physicalFirstDisc_source_class
    (ε : ℝ)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi) {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource trineSpatialInclusion
      upper P.point (2 * Real.pi))
    (d : HolomorphicDisc I₃ (if upper then globalEquators else globalTrine)
      (D.complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = Sum.inr d) :
    ∀ᶠ n in atTop, (u (P.subsequence (w.sub n))).polygonClass =
      (trineNativeBoundaryClosedClass upper d.val.relClass).val :=
  P.physicalFirstDisc_source_class_of_neck ε hH hε hπ w d hd
    (P.physicalFirstDisc_neckControl w d hd)

/-- Eventual equality of the original unshifted native coefficient and
the existing character of the actual physical first-disc class. -/
theorem physicalFirstDisc_source_nativeWeight
    {K : Type} [Field K] (lambda : Fin 3 → Kˣ)
    (ε : ℝ)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi) {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource trineSpatialInclusion
      upper P.point (2 * Real.pi))
    (d : HolomorphicDisc I₃ (if upper then globalEquators else globalTrine)
      (D.complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = Sum.inr d) :
    ∀ᶠ n in atTop,
      nativeStripWeight lambda (nativeLabelStrip (u (P.subsequence (w.sub n)))) =
        trineNativeBoundaryWeight lambda upper d.val.relClass :=
  P.physicalFirstDisc_source_nativeWeight_of_neck lambda ε hH hε hπ w d hd
    (P.physicalFirstDisc_neckControl w d hd)

/-- One coherent conservation statement for the same actual critical
first-disc witness: marked-node attachment, the whole rectangular neck,
the full punctured compact-square body including both ends, and eventual
original unshifted integral class and native coefficient equalities. -/
theorem physicalFirstDisc_full_conservation
    {K : Type} [Field K] (lambda : Fin 3 → Kˣ)
    (ε : ℝ)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi) {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource trineSpatialInclusion
      upper P.point (2 * Real.pi))
    (d : HolomorphicDisc I₃ (if upper then globalEquators else globalTrine)
      (D.complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = Sum.inr d) :
    input.val (if upper then chordFinish else chordStart) = d.val 1 ∧
    P.principalStrip.map (stripParameter P.point.re, chordParameter P.point.im) = d.val 1 ∧
    P.PhysicalDiscNeckControl w d ∧
    (∀ ρ > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ z : Square,
      ρ ≤ dist z (stripParameter P.point.re, chordParameter P.point.im) →
        dist ((P.shiftedSource (w.sub n)).map z) (P.principalStrip.map z) < η) ∧
    ∀ᶠ n in atTop,
      (u (P.subsequence (w.sub n))).polygonClass =
        (trineNativeBoundaryClosedClass upper d.val.relClass).val ∧
      nativeStripWeight lambda (nativeLabelStrip (u (P.subsequence (w.sub n)))) =
        trineNativeBoundaryWeight lambda upper d.val.relClass := by
  refine ⟨P.physicalFirstDisc_marked_node w d hd, P.physicalFirstDisc_attachment w d hd,
    P.physicalFirstDisc_neckControl w d hd,
    P.physicalFirstBubble_compact_body ε hH hε hπ w, ?_⟩
  exact (P.physicalFirstDisc_source_class ε hH hε hπ w d hd).and
    (P.physicalFirstDisc_source_nativeWeight lambda ε hH hε hπ w d hd)

end JainFirst.Pairwise.TrineAmbient.TrineHeightCriticalBoundaryProfile
