module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceSectionOfSuppliedTube
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceNativeGeometricFamily
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceUniformCoefficientDomain

/-! The literal retained local-S family on a common physical fibre radius.
The datum, original full chord, insertion class, scales and transport are
not reselected to obtain a new completed section. This is a fixed-radius
chart construction, not a uniform inverse theorem. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.TrineFace

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue Pairwise.TrineAmbient
open Pairwise.NativeBaseStage JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "E₃" => TrineArcFibre

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {a : HilbertParameters}
  {x : HamiltonianChord (F.data a) globalTrine globalEquators}

/-- A common compact carrier, coefficient neighbourhood and positive
radius cap before side, original marked face, node, scale and supplied
T. Every smaller prescribed positive radius is realized by the literal
completed section on the same native S. -/
theorem exists_retained_trine_face_family_native_radius_below_cap
    {hεL : 0 < εL} {hπ : εL < Real.pi} {rate δ : ℝ}
    (hPacket : OriginalLocalPacket εL hεL hπ rate δ F a) :
    ∃ (K U : Set TrineSpatialFeatures) (cap C : ℝ),
      IsCompact K ∧ IsOpen U ∧ K ⊆ U ∧ 0 < cap ∧ 0 < C ∧
      ∀ (r : ℝ), 0 < r → r ≤ cap → ∀ (top : Bool) (maslov : DiscClass (sideBrane globalTrine globalEquators top) → ℤ)
        (b : Fibre F a x top maslov) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
        (T : StripProductTransport (trineSpatialIndexedMap (preglue b node hε))),
        let f := preglue b node hε
        let P := trineSpatialPlanes f T (preglue_edges b node hε)
        range (trineSpatialFeatures f T) ⊆ K ∧
        U ×ˢ ball (0:E₃) r ⊆ trineSpatialResidualDomain f ∧
        ∃ Q : RetainedNativeDiscSection (F.data a) x (trineArcBrane false) (trineArcBrane true) f δ,
          Q.chart.planes = P ∧
          Q.tube.radius = r ∧ Q.tube.compactTube = trineSpatialCompactTube f T ∧
          ∃ S : SpatialStripTube I₃ (M := TrineProduct) δ P,
            HEq Q.tube S ∧ ∀ d ∈ S.region, ∀ z ∈ closedStrip,
              ∀ v : TangentSpace I₃ (stripMap (S.map d) z),
                ‖S.frame d z v‖ ≤ C * ‖tangentSpaceCastModel I₃ (stripMap (S.map d) z) v‖ ∧
                ‖tangentSpaceCastModel I₃ (stripMap (S.map d) z) v‖ ≤ C * ‖S.frame d z v‖ := by
  have hδ : 0 < δ := (originalEnd (x := x) hPacket).1
  obtain ⟨K,U,rD,hK,hU,hKU,hrD,hDomains⟩ :=
    exists_trineSpatialResidualDomain_uniform_of_midpoint (x.val chordStart)
  obtain ⟨rG,C,hrG,hC,hGeom⟩ :=
    exists_original_trine_geometric_tube_family_below_cap (x := x) hεL hπ
  refine ⟨K,U,min rG rD,C,hK,hU,hKU,lt_min hrG hrD,hC,?_⟩
  intro r hr hrc top maslov b node ε hε T
  have hm := preglue_spatial_midpoint_eq_original_chord hεL hπ b node hε
  obtain ⟨hRange,hDomainCap⟩ := hDomains (preglue b node hε) hm T
  have hDomain : U ×ˢ ball (0:E₃) r ⊆ trineSpatialResidualDomain (preglue b node hε) :=
    fun _ h ↦ hDomainCap ⟨h.1,ball_subset_ball (hrc.trans (min_le_right _ _)) h.2⟩
  obtain ⟨S,hSR,hTube,hMap,hEnds,hTrace,hFrame⟩ :=
    hGeom r hr (hrc.trans (min_le_left _ _)) top maslov b node hε δ hδ.le T
  have hProduct : U ×ˢ ball (0:E₃) S.radius ⊆ trineSpatialResidualDomain (preglue b node hε) := by
    rw [hSR]
    exact hDomain
  obtain ⟨Q,hPlanes,hSame,hRadius,hCompact⟩ :=
    exists_retained_native_trine_disc_section_of_supplied_tube b node hε hPacket T S
      hTube hMap hEnds hTrace ⟨C,hC,hFrame⟩ U hU (hRange.trans hKU) hProduct
  exact ⟨hRange,hDomain,Q,hPlanes,hRadius.trans hSR,hCompact.trans hTube,S,hSame,hFrame⟩

end JainFirst.Unconditional.DiscNonlinear.TrineFace

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.exists_retained_trine_face_family_native_radius_below_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.exists_retained_trine_face_family_native_radius_below_cap
