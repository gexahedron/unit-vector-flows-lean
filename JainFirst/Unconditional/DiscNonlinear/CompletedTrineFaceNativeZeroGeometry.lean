module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceIdentification
public import JainFirst.Pairwise.NativeRestoredTrineGeometry
public import JainFirst.Pairwise.TrineSpatialSectionBoundaryAxes
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialBoundaryWeakChart
import all JainFirst.Pairwise.TrineSpatialResidualDomain
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! All finite coordinate data for weak-to-smooth recovery in the
literal off-shell local-S tube. The centre map need not solve the PDE. -/

@[expose] public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.TrineFace

open Floer Floer.V4 NativeInterface.V2 Pairwise.TrineAmbient JainFirst.NativePairedCompletedZero

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "E₃" => TrineArcFibre
local notation "Pt" => (ℝ × ℝ)

variable (f : C(ChordInterval × ChordInterval,TrineProduct))
  (T : StripProductTransport (trineSpatialIndexedMap f))
  {δ : ℝ} {edge : ∀ side s, f (trineSpatialEdge side s) ∈ (trineArcBrane side).support}
  (S : SpatialStripTube I₃ (M := TrineProduct) δ (trineSpatialPlanes f T edge))
  (hTube : S.compactTube = trineSpatialCompactTube f T)

local notation "χ" => trineSpatialResidualFeatureMap f T
local notation "β" => trineSpatialResidualJetAt f T

include hTube in
/-- The *full actual* S ball is in the finite Gram domain because its
true vertical inverse and the inclusion differential are injective. -/
theorem trine_face_residualDomain_of_native_tube (q : Pt) (v : E₃)
    (hv : v ∈ ball 0 S.radius) :
    (χ q,v) ∈ trineSpatialResidualDomain f := by
  have hi := (trineSpatialInclusion_derivative_injective (S.tube (q,v))).comp
    (S.tube_frame q v hv).symm.injective
  refine ⟨?_,?_⟩
  · intro a b hab
    apply hi
    exact (completedTrineFaceResidualVertical_eq_tube f T S hTube q v hv a).symm.trans
      (hab.trans (completedTrineFaceResidualVertical_eq_tube f T S hTube q v hv b))
  · rw [completedTrineFaceResidualAmbient_eq_tube f T S hTube]
    exact trineSpatialInclusion_mem_ambientOpen _

/-- The finite background includes the true two within-strip first jets
of the off-shell centre map, including both edges. -/
theorem trine_face_offShell_jet_smooth
    (hf : ContMDiffOn 𝓘(ℝ,Pt) I₃ ∞ (stripMap f) Floer.closedStrip) :
    ContDiffOn ℝ ∞ β Floer.closedStrip := by
  have hU : UniqueDiffOn ℝ Floer.closedStrip := by
    have he : Floer.closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := Set.ext fun z ↦ by simp
    rw [he]
    exact uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one)
  have hχ := contDiffOn_trineSpatialResidualFeatureMap f T hf
  have hD : ContDiffOn ℝ ∞ (fderivWithin ℝ χ Floer.closedStrip) Floer.closedStrip :=
    ((contDiffOn_infty_iff_fderivWithin hU).1 hχ).2
  exact hχ.prodMk ((hD.clm_apply (contDiffOn_const (c := (1,0)))).prodMk
    (hD.clm_apply (contDiffOn_const (c := (0,1)))))

variable {D : StripData trineProductForm}

local notation "G" => trineSpatialResidualPrincipal f D
local notation "Z" => trineSpatialResidualZeroth f D

include hTube in
/-- Both true unscaled coefficients are smooth in all held-fixed native
fibre points of the closed strip, and agree with the exact original
paired-frame equation on the interior. -/
theorem trine_face_native_pair_geometry
    (hf : ContMDiffOn 𝓘(ℝ,Pt) I₃ ∞ (stripMap f) Floer.closedStrip) :
    ContDiffOn ℝ ∞ (fun p : Pt × E₃ ↦ G (β p.1,p.2))
        (Floer.closedStrip ×ˢ ball (0:E₃) S.radius) ∧
    ContDiffOn ℝ ∞ (fun p : Pt × E₃ ↦ Z (β p.1,p.2))
        (Floer.closedStrip ×ˢ ball (0:E₃) S.radius) ∧
    ∀ q ∈ Floer.openStrip, ∀ v ∈ ball (0:E₃) S.radius,
      G (β q,v) = S.pairPrincipalInFrame D q v ∧
        Z (β q,v) = S.pairZerothResidualInFrame D q v := by
  have hJet := trine_face_offShell_jet_smooth f T hf
  let K : Set (Pt × E₃) := Floer.closedStrip ×ˢ ball (0:E₃) S.radius
  have hfst : ContDiffOn ℝ ∞ (Prod.fst : Pt × E₃ → Pt) K := contDiff_fst.contDiffOn
  have hsnd : ContDiffOn ℝ ∞ (Prod.snd : Pt × E₃ → E₃) K := contDiff_snd.contDiffOn
  have hFeatures : ContDiffOn ℝ ∞ (fun p : Pt × E₃ ↦ (β p.1,p.2)) K :=
    (hJet.comp hfst (fun _ hp ↦ hp.1)).prodMk hsnd
  have hDom (p : Pt × E₃) (hp : p ∈ Floer.closedStrip ×ˢ ball (0:E₃) S.radius) :
      (β p.1,p.2) ∈
        (fun a : TrineSpatialJetFeatures × E₃ ↦ (a.1.1,a.2)) ⁻¹' trineSpatialResidualDomain f :=
    trine_face_residualDomain_of_native_tube f T S hTube p.1 p.2 hp.2
  refine ⟨(contDiffOn_trineSpatialResidualPrincipal f D).comp hFeatures hDom,
    (contDiffOn_trineSpatialResidualZeroth f D).comp hFeatures hDom,?_⟩
  intro q hq v hv
  have hd := trine_face_residualDomain_of_native_tube f T S hTube q v hv
  exact ⟨completedTrineFaceResidualPrincipal_eq_pair f T S hTube q
    (Ioo_subset_Icc_self hq) v hv hd,
    completedTrineFaceResidualZeroth_eq_pair f T S hTube hf q hq v hv hd⟩

include hTube in
/-- The same completed physical value has an actual finite coordinate
readout. Its Gram left inverse follows from the actual S frame. -/
def trine_face_native_physicalReadout
    (hf : ContMDiffOn 𝓘(ℝ,Pt) I₃ ∞ (stripMap f) Floer.closedStrip)
    (u : StripW1p δ (trineSpatialPlanes f T edge) 4) (hu : u ∈ S.region) :
    PhysicalReadout (JainFirst.Pairwise.NativeRestoredGluing.ambientGeometry D)
      S u TrineSpatialFeatures := by
  refine
    { feature := χ
      feature_smooth := contDiffOn_trineSpatialResidualFeatureMap f T hf
      formula := trineSpatialResidualAmbient f
      formula_smooth := contDiff_trineSpatialResidualAmbient f
      readback := ?_
      inverse := ?_ }
  · intro q hq
    change trineSpatialInclusion (stripMap (S.map u) q) =
      trineSpatialResidualAmbient f (χ q,S.fullBoundedValue u q)
    rw [completedTrineFaceResidualAmbient_eq_tube f T S hTube,
      S.stripMap_eq_tube_fullBoundedValue hu hq]
  · intro q hq
    let v := S.fullBoundedValue u q
    have hv : v ∈ ball 0 S.radius := by
      dsimp only [v]
      rw [S.fullBoundedValue_apply]
      exact S.value_ball hu _
    refine ⟨trineSpatialResidualRead f (χ q,v),?_⟩
    intro w
    let A := trineSpatialResidualAmbient f
    let J := ContinuousLinearMap.inr ℝ TrineSpatialFeatures E₃
    have hJ : HasFDerivAt (fun y : E₃ ↦ (χ q,y)) J v := by
      convert J.hasFDerivAt.const_add (χ q,(0:E₃)) using 1
      funext y
      simp [J]
    have hA := ((contDiff_trineSpatialResidualAmbient f).differentiable (by simp) (χ q,v)).hasFDerivAt
    have hFibre : fiberDerivative A (χ q,v) = (fderiv ℝ A (χ q,v)).comp J :=
      (hasFDerivAt_fiberDerivative A ((contDiff_trineSpatialResidualAmbient f).differentiable
        (by simp) (χ q,v))).unique (hA.comp v hJ)
    have hRead := trineSpatialResidualRead_apply f (χ q,v)
      (trine_face_residualDomain_of_native_tube f T S hTube q v hv) w
    change trineSpatialResidualRead f (χ q,v) (fiberDerivative A (χ q,v) w) = w at hRead
    rw [hFibre, ContinuousLinearMap.comp_apply] at hRead
    simpa only [J, ContinuousLinearMap.inr_apply] using hRead

end JainFirst.Unconditional.DiscNonlinear.TrineFace

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.trine_face_native_pair_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.trine_face_native_pair_geometry

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.trine_face_native_physicalReadout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.trine_face_native_physicalReadout
