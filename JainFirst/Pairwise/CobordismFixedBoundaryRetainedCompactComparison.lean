module

public import JainFirst.Pairwise.CobordismFixedBoundaryRetainedProductFrame
import all JainFirst.Pairwise.CobordismFixedBoundaryRetainedProductFrame
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeEndResidualTransport
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! Construct a genuine compact comparison tube in the frame that is
already retained by the cylindrical section. Its edge-first ambient
readout has both the same centre and the same vertical first jet. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold
open JainFirst.Floer JainFirst.Floer.V4

namespace JainFirst.Pairwise

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable (D : Type) [Fintype D]
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Pair" => (UnitSphere × UnitSphere)
local notation "Compact" => (Pair × (D → UnitSphere))
local notation "Edge" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IK" => (ModelWithCorners.prod (ModelWithCorners.prod (𝓡 2) (𝓡 2)) (sphereProductModel D))
local notation "IE" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "V₂" => EuclideanSpace ℝ (Fin 2)
local notation "Vₖ" => ((V₂ × V₂) × (D → V₂))
local notation "Vₑ" => ((ℂ × (V₂ × V₂)) × (D → V₂))
local notation "Wₖ" => ((Vec3 × Vec3) × (D → Vec3))
local notation "Wₑ" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "iₖ" => cobordismFixedBoundary_compactProductInclusion D
local notation "iₑ" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "projC" => cobordismFixedBoundary_compactCentre D

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {j₀ : SmoothEmbedding I₀ ((ModelWithCorners.prod (𝓡 2) (𝓡 2)).prod (sphereProductModel D))
    ∞ N₀ ((UnitSphere × UnitSphere) × (D → UnitSphere))}
  {j₁ : SmoothEmbedding I₁ ((ModelWithCorners.prod (𝓡 2) (𝓡 2)).prod (sphereProductModel D))
    ∞ N₁ ((UnitSphere × UnitSphere) × (D → UnitSphere))}

variable {u : C(Square, CobordismFixedBoundaryAmbient (D → UnitSphere))}
variable {K : CobordismFixedBoundaryAmbientFrame
  (cobordismFixedBoundary_compactProductInclusion D) (cobordismFixedBoundary_compactCentre D u)}
variable {F : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) u}
variable (T : CobordismFixedBoundaryCompactTube
  (I₀ := I₀) (I₁ := I₁) (N₀ := N₀) (N₁ := N₁)
  (cobordismFixedBoundary_compactProductInclusion D) j₀ j₁
  (cobordismFixedBoundary_compactCentre D u) K.matrix)

/-- The compact tube can be constructed in the exact compact frame
of the original product certificate, for the supplied literal ends. -/
theorem exists_retainedCompactComparisonTube
    (hF : CobordismFixedBoundaryProductFrameCertificate D F)
    (h₀ : ∀ s, projC u (s,chordStart) ∈ range j₀)
    (h₁ : ∀ s, projC u (s,chordFinish) ∈ range j₁) :
    ∃ K : CobordismFixedBoundaryAmbientFrame iₖ (projC u),
      ∃ _U : CobordismFixedBoundaryCompactTube (I := IK) (I₀ := I₀) (I₁ := I₁) (M := Compact) (N₀ := N₀) (N₁ := N₁) iₖ j₀ j₁ (projC u) K.matrix,
        (∀ q : Square, ∀ x : Vₑ,
          let v := K.frame q (show Vₖ from (x.1.2,x.2))
          F.frame q x = ((x.1.1,v.1),v.2)) ∧
        ∀ q : Square, ∀ x : Vₑ,
          let v := K.matrix q (show Vₖ from (x.1.2,x.2))
          F.matrix q x = ((x.1.1,v.1),v.2) := by
  obtain ⟨K,hK,hA⟩ := hF
  obtain ⟨U⟩ := exists_cobordismFixedBoundary_compactNativeTube (I := IK) (I₀ := I₀) (I₁ := I₁) (M := Compact) (N₀ := N₀) (N₁ := N₁) iₖ j₀ j₁ (projC u)
    K.matrix K.frame K.matrix_eq h₀ h₁
  exact ⟨K,U,hK,hA⟩

omit [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
  [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁]

/-- The actual closed-strip compact projection is smooth in its
original compact product manifold. -/
theorem contMDiffOn_retainedCompactCentre
    (hu : ContMDiffOn 𝓘(ℝ, Point) IE ∞ (stripMap u) closedStrip) :
    ContMDiffOn 𝓘(ℝ, Point) IK ∞ (stripMap (projC u)) closedStrip :=
  fun z hz ↦ (hu z hz).fst.snd.prodMk (hu z hz).snd

local notation "X" => cobordismFixedBoundary_physicalFeatures iₖ (projC u) K.matrix
set_option quotPrecheck false in
local notation "readout" => fixedBoundaryPhysicalTube (CobordismFixedBoundaryCompactTube.smoothReadout T) X

/-- The actual compact native tube evaluated in physical strip coordinates. -/
def retainedCompactPhysicalTube (p : Point × Vₖ) : Compact :=
  T.tube ((stripParameter p.1.1, chordParameter p.1.2),p.2)

theorem retainedCompactPhysicalTube_smooth
    (hu : ContMDiffOn 𝓘(ℝ, Point) IE ∞ (stripMap u) closedStrip)
    (z : Point) (hz : z ∈ openStrip) (v : Vₖ) (hv : v ∈ ball 0 T.radius) :
    ContMDiffAt 𝓘(ℝ, Point × Vₖ) IK ∞ (retainedCompactPhysicalTube D T) (z,v) := by
  have hc : z ∈ closedStrip := Ioo_subset_Icc_self hz
  have hopen : IsOpen (openStrip ×ˢ ball (0 : Vₖ) T.radius) :=
    (isOpen_Ioo.preimage continuous_snd).prod isOpen_ball
  have hN : closedStrip ×ˢ ball (0 : Vₖ) T.radius ∈ 𝓝 (z,v) :=
    mem_of_superset (hopen.mem_nhds ⟨hz,hv⟩)
      (fun x hx ↦ ⟨Ioo_subset_Icc_self hx.1,hx.2⟩)
  exact ((T.physical_smooth K.matrix_smooth (contMDiffOn_retainedCompactCentre D hu))
    (z,v) ⟨hc,hv⟩).contMDiffAt hN

theorem retainedCompactPhysicalTube_readout (z : Point) (v : Vₖ) (hv : v ∈ ball 0 T.radius) :
    iₖ (retainedCompactPhysicalTube D T (z,v)) = readout (z,v) :=
  T.exact_readout (stripParameter z.1,chordParameter z.2) v hv

/-- The compact tube readout and the planar identity read out in the
original edge-first ambient order. This map is used only for the
first-order comparison, not as a substitute weighted chart. -/
def retainedCompactComparisonReadout (c : ℂ) (p : Point × Vₑ) : Wₑ :=
  let w := readout (p.1,(p.2.1.2,p.2.2))
  ((c+p.2.1.1,w.1),w.2)

theorem retainedCompactComparisonReadout_embedded
    (c : ℂ) (z : Point) (v : Vₑ)
    (hv : (show Vₖ from (v.1.2,v.2)) ∈ ball 0 T.radius) :
    retainedCompactComparisonReadout D T c (z,v) =
      let w := T.tube ((stripParameter z.1,chordParameter z.2),(v.1.2,v.2))
      iₑ ((c+v.1.1,w.1),w.2) := by
  have he := T.exact_readout (stripParameter z.1,chordParameter z.2) (v.1.2,v.2) hv
  change iₖ (T.tube ((stripParameter z.1,chordParameter z.2),(v.1.2,v.2))) =
    readout (z,(v.1.2,v.2)) at he
  unfold retainedCompactComparisonReadout
  rw [← he]
  simp only [cobordismFixedBoundary_fullAmbientInclusion,
    cobordismFixedBoundary_compactProductInclusion, cobordismFixedBoundary_prodAmbient_apply,
    SmoothEmbedding.coe_id, id_eq]

theorem retainedCompactComparisonReadout_centre
    (c : ℂ) (hc : ∀ q, (u q).1.1 = c) (z : Point) :
    retainedCompactComparisonReadout D T c (z,0) = iₑ (stripMap u z) := by
  have hv : (show Vₖ from ((0 : Vₑ).1.2,(0 : Vₑ).2)) ∈ ball 0 T.radius :=
    mem_ball_self T.radius_pos
  rw [retainedCompactComparisonReadout_embedded D T c z 0 hv]
  change iₑ ((c+0,(T.tube ((stripParameter z.1,chordParameter z.2),0)).1),
    (T.tube ((stripParameter z.1,chordParameter z.2),0)).2) = _
  rw [T.center_eq, add_zero]
  let q := (stripParameter z.1,chordParameter z.2)
  change iₑ ((c,(u q).1.2),(u q).2) = iₑ (u q)
  rw [← hc q]

/-- At every physical open-strip point the comparison readout is smooth
and its vertical derivative is exactly the original ambient frame. -/
theorem retainedCompactComparisonReadout_firstJet
    (c : ℂ) (hu : ContMDiffOn 𝓘(ℝ, Point) IE ∞ (stripMap u) closedStrip)
    (hA : ∀ q : Square, ∀ x : Vₑ,
      let w := K.matrix q (show Vₖ from (x.1.2,x.2))
      F.matrix q x = ((x.1.1,w.1),w.2))
    (z : Point) (hz : z ∈ openStrip) :
    ContDiffAt ℝ ∞ (retainedCompactComparisonReadout D T c) (z,0) ∧
    ∀ x : Vₑ, fderiv ℝ (retainedCompactComparisonReadout D T c) (z,0) (0,x) =
      F.matrix (stripParameter z.1,chordParameter z.2) x := by
  have hc : z ∈ closedStrip := Ioo_subset_Icc_self hz
  have hn : closedStrip ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
      (fun _ hw ↦ Ioo_subset_Icc_self hw)
  have hX : ContDiffAt ℝ ∞ X z :=
    ((contDiffOn_cobordismFixedBoundary_physicalFeatures iₖ (projC u) K
      (contMDiffOn_retainedCompactCentre D hu)) z hc).contDiffAt hn
  let q : Point × Vₑ := (z,0)
  let coord (a : Point × Vₑ) : Point × Vₖ := (a.1,(a.2.1.2,a.2.2))
  have hC : ContDiff ℝ ∞ coord :=
    contDiff_fst.prodMk (((contDiff_snd.comp contDiff_fst).comp contDiff_snd).prodMk
      (contDiff_snd.comp contDiff_snd))
  have hP : ContDiff ℝ ∞ (fun a : Point × Vₑ ↦ c + a.2.1.1) :=
    contDiff_const.add ((contDiff_fst.comp contDiff_fst).comp contDiff_snd)
  have hR₀ : ContDiffAt ℝ ∞ readout (z,(0 : Vₖ)) :=
    T.readout_smooth.contDiffAt.comp (z,(0 : Vₖ))
      ((hX.comp (z,(0 : Vₖ)) contDiff_fst.contDiffAt).prodMk contDiff_snd.contDiffAt)
  have hR : ContDiffAt ℝ ∞ (readout ∘ coord) q := hR₀.comp q hC.contDiffAt
  refine ⟨(hP.contDiffAt.prodMk hR.fst).prodMk hR.snd,?_⟩
  intro x
  let v : Vₖ := (x.1.2,x.2)
  have hdC : fderiv ℝ coord q (0,x) = (0,v) := by
    have hh := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk
      (((hasFDerivAt_snd (𝕜 := ℝ) (p := q.2.1)).comp q.2
        (hasFDerivAt_fst (𝕜 := ℝ) (p := q.2))).comp q (hasFDerivAt_snd (p := q))
      |>.prodMk ((hasFDerivAt_snd (𝕜 := ℝ) (p := q.2)).comp q (hasFDerivAt_snd (p := q))))
    change HasFDerivAt coord _ q at hh
    rw [hh.fderiv]
    rfl
  have hRd : fderiv ℝ (readout ∘ coord) q (0,x) =
      K.matrix (stripParameter z.1,chordParameter z.2) v := by
    have hr : DifferentiableAt ℝ readout (z,(0 : Vₖ)) := hR₀.differentiableAt (by simp)
    rw [fderiv_comp q hr (hC.differentiable (by simp) q)]
    change fderiv ℝ readout (z,0) (fderiv ℝ coord q (0,x)) = _
    rw [hdC, fixedBoundaryPhysicalTube_fderiv_apply
      (T.readout_smooth.differentiable (by simp) _) (hX.differentiableAt (by simp)), map_zero]
    change fiberDerivative T.smoothReadout
      (cobordismFixedBoundaryFeature iₖ (projC u) K.matrix (stripParameter z.1,chordParameter z.2),0) v = _
    rw [T.center_deriv]
  have hp := (((hasFDerivAt_fst (𝕜 := ℝ) (p := q.2.1)).comp q.2
    (hasFDerivAt_fst (𝕜 := ℝ) (p := q.2))).comp q (hasFDerivAt_snd (p := q))).const_add c
  have H := ((hp.prodMk (hR.differentiableAt (by simp)).hasFDerivAt.fst).prodMk
    (hR.differentiableAt (by simp)).hasFDerivAt.snd)
  change HasFDerivAt (retainedCompactComparisonReadout D T c) _ q at H
  change fderiv ℝ (retainedCompactComparisonReadout D T c) q (0,x) = _
  rw [H.fderiv, hA]
  change ((x.1.1,(fderiv ℝ (readout ∘ coord) q (0,x)).1),
    (fderiv ℝ (readout ∘ coord) q (0,x)).2) = _
  rw [hRd]

end JainFirst.Pairwise

/-- info: 'JainFirst.Pairwise.exists_retainedCompactComparisonTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_retainedCompactComparisonTube

/-- info: 'JainFirst.Pairwise.contMDiffOn_retainedCompactCentre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.contMDiffOn_retainedCompactCentre

/-- info: 'JainFirst.Pairwise.retainedCompactPhysicalTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.retainedCompactPhysicalTube

/-- info: 'JainFirst.Pairwise.retainedCompactPhysicalTube_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.retainedCompactPhysicalTube_smooth

/-- info: 'JainFirst.Pairwise.retainedCompactPhysicalTube_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.retainedCompactPhysicalTube_readout

/-- info: 'JainFirst.Pairwise.retainedCompactComparisonReadout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.retainedCompactComparisonReadout

/-- info: 'JainFirst.Pairwise.retainedCompactComparisonReadout_embedded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.retainedCompactComparisonReadout_embedded

/-- info: 'JainFirst.Pairwise.retainedCompactComparisonReadout_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.retainedCompactComparisonReadout_centre

/-- info: 'JainFirst.Pairwise.retainedCompactComparisonReadout_firstJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.retainedCompactComparisonReadout_firstJet
