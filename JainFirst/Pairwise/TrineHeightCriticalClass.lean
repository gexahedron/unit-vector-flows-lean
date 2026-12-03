module

public import JainFirst.Pairwise.TrineHeightCriticalClassAttachment
public import JainFirst.Pairwise.TrineHeightSelectedConservation
public import JainFirst.Pairwise.TrineHeightCriticalDiscIndex
import all JainFirst.Floer.NativeStripBoundaryScaleGlobalDiscClass
import all JainFirst.Floer.NativeStripUpperBoundaryScaleGlobalDiscClass

/-!
# The original critical source class from the physical disc neck

The geometric rectangular neck estimate is the sole remaining analytic
input. The selected profile and the actual first-bubble witness supply
the complete punctured body, the marked node, the original affine disc
profile, and both full end chords. Actual excision then identifies the
unshifted source class with the disc class on its physical boundary label.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "B" => trineArcBrane
local notation "hω" => isSymplectic_trineProductForm

local instance : IsManifold (B false).model ∞ (B false).carrier :=
  trineArcBrane_isManifold false
local instance : IsManifold (B true).model ∞ (B true).carrier :=
  trineArcBrane_isManifold true
local instance : (B false).model.Boundaryless := trineArcBrane_boundaryless false
local instance : (B true).model.Boundaryless := trineArcBrane_boundaryless true
local instance : CompactSpace (B false).carrier := trineArcBrane_compactSpace false
local instance : CompactSpace (B true).carrier := trineArcBrane_compactSpace true

namespace TrineHeightCriticalBoundaryProfile

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  {u : ℕ → Strip D input output} (P : TrineHeightCriticalBoundaryProfile u)

/-- The precise physical rectangular image estimate still required for
the critical first-disc neck. It contains no node or class identity. -/
def PhysicalDiscNeckControl {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource trineSpatialInclusion
      upper P.point (2 * Real.pi))
    (d : HolomorphicDisc I₃ (if upper then globalEquators else globalTrine)
      (D.complexStructure.freezeSmooth (if upper then 1 else 0))) : Prop :=
  ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop,
    ∀ z ∈ trineCriticalDiscExterior upper (w.center n).re (w.scale n) R,
      dist z (stripParameter P.point.re, chordParameter P.point.im) < ρ →
        dist ((P.shiftedSource (w.sub n)).map z) (d.val 1) < η

/-- The original unshifted integral source class is eventually precisely
the class of the actual retained boundary disc. The complete stationary
principal class vanishes; no class or node comparison is assumed. The
only extra geometric premise is the explicitly stated image neck control. -/
theorem physicalFirstDisc_source_class_of_neck
    (ε : ℝ)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi) {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource trineSpatialInclusion
      upper P.point (2 * Real.pi))
    (d : HolomorphicDisc I₃ (if upper then globalEquators else globalTrine)
      (D.complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = Sum.inr d) (hNeck : P.PhysicalDiscNeckControl w d) :
    ∀ᶠ n in atTop, (u (P.subsequence (w.sub n))).polygonClass =
      (trineNativeBoundaryClosedClass upper d.val.relClass).val := by
  obtain ⟨dimension, ⟨ret⟩⟩ := exists_trineSquareNeighborhoodRetracts
  have hL₀ : range (B false).embedding = globalTrine := trineArcBrane_support false
  have hL₁ : range (B true).embedding = globalEquators := trineArcBrane_support true
  have hC₀ : IsCompact globalTrine := hL₀ ▸
    isCompact_range (trineArcBrane_lagrangian false).isEmbedding.continuous
  have hC₁ : IsCompact globalEquators := hL₁ ▸
    isCompact_range (trineArcBrane_lagrangian true).isEmbedding.continuous
  have hNode := P.physicalFirstDisc_node_of_neck ε hH hε hπ w d hNeck
  have hBody := P.physicalFirstBubble_compact_body ε hH hε hπ w
  have hCentre := Complex.continuous_re.tendsto P.point |>.comp w.center_tendsto
  have hConv := w.disc_rescaling_convergence trineSpatialInclusion_isometry d hd
  cases upper with
  | false =>
      have hIm : P.point.im = 0 := w.disc_point_im d hd
      have hClock : chordParameter P.point.im = (0 : CI) := by
        rw [hIm]
        exact projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one)
      have h := eventually_actualStrip_lowerDisc_class_eq_main_add_disc ret hC₀ hC₁ hω
        (trineArcBrane_lagrangian false) hL₀.symm
        (fun n ↦ P.shiftedSource (w.sub n)) P.principalStrip d
        (fun n ↦ (w.center n).re) w.scale hCentre w.scale_pos w.scale_tendsto_zero
        hConv (by simpa only [hClock] using hNode) (by simpa only [hClock] using hBody)
        (by simpa only [PhysicalDiscNeckControl, trineCriticalDiscExterior,
          Bool.false_eq_true, ite_false, hClock] using hNeck)
      filter_upwards [h] with n hn
      rw [P.principalStrip_polygonClass_zero, zero_add] at hn
      exact (P.shiftedSource_polygonClass (w.sub n)).symm.trans hn
  | true =>
      have hIm : P.point.im = 1 := w.disc_point_im d hd
      have hClock : chordParameter P.point.im = (1 : CI) := by
        rw [hIm]
        exact projIcc_of_mem zero_le_one (right_mem_Icc.2 zero_le_one)
      have h := eventually_actualStrip_upperDisc_class_eq_main_add_disc ret hC₀ hC₁ hω
        (trineArcBrane_lagrangian true) hL₁.symm
        (fun n ↦ P.shiftedSource (w.sub n)) P.principalStrip d
        (fun n ↦ (w.center n).re) w.scale hCentre w.scale_pos w.scale_tendsto_zero
        hConv (by simpa only [hClock] using hNode) (by simpa only [hClock] using hBody)
        (by simpa only [PhysicalDiscNeckControl, trineCriticalDiscExterior,
          ite_true, hClock] using hNeck)
      filter_upwards [h] with n hn
      rw [P.principalStrip_polygonClass_zero, zero_add] at hn
      exact (P.shiftedSource_polygonClass (w.sub n)).symm.trans hn

end TrineHeightCriticalBoundaryProfile

end JainFirst.Pairwise.TrineAmbient
