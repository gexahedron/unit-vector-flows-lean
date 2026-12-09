module

public import JainFirst.Pairwise.TrineHeightGluingIsolatedPair
public import JainFirst.Pairwise.TrineSpatialReverseTrace
public import JainFirst.Pairwise.TrineSpatialNativeRecovery
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReverseReadbackMembership
import all JainFirst.Pairwise.TrineSpatialResidualDomain
import all JainFirst.Pairwise.TrineArcLabels
import all JainFirst.Native.BlockF2TraceBound

/-!
The actual compactified component tube provides reverse coordinates on
the entire appropriate exterior, retaining its original moving curved
brane trace. Composing with the inverse of the inherited alignment
gives the original splice coordinate rather than a replacement frame.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2
open JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 180000

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => (ℝ × ℝ)
local notation "Sq" => (ChordInterval × ChordInterval)
local notation "ι" => trineSpatialInclusion
local notation "time" j => (ite (j = true) (1 : ℝ) 0)

variable {D : StripData trineProductForm}
  {i o : HamiltonianChord D globalTrine globalEquators}
  {q : IsolatedStrip i o} {δ : ℝ}

/-- The retained exterior inverse reads a genuinely nearby strip into
the original component fibre, with its exact shifted boundary traces. -/
theorem exists_trine_component_physical_readback
    (C : TrineHeightIsolatedGluingData q δ) (align : Fibre ≃L[ℝ] Fibre)
    {r : ℝ} (hr : 0 < r) :
    ∃ η > 0, ∀ {i' o' : HamiltonianChord D globalTrine globalEquators}
      (w : Strip D i' o') (a : ℝ) (Ω : Set Point), IsOpen Ω →
      (∀ z ∈ Floer.closedStrip ∩ Ω,
        dist (stripMap w.map z) (stripMap C.representative.map (z + (a,0))) < η) →
      ∃ ξ : Point → Fibre, ContDiffOn ℝ ∞ ξ (Floer.closedStrip ∩ Ω) ∧
        (∀ z ∈ Floer.closedStrip ∩ Ω,
          ξ z ∈ ball 0 r ∧ C.component.tube.tube (z+(a,0),align (ξ z)) = stripMap w.map z) ∧
        (∀ j s, (s,time j) ∈ Ω →
          align (ξ (s,time j)) ∈
            trineSpatialPlanes C.representative.map C.transport (trineSpatialStripEdges C.representative) j (s+a)) ∧
        ∃ K > (0:ℝ), ∀ z ∈ Floer.closedStrip ∩ Ω,
          let d : Point → (Fin 3 → Vec3) := fun y ↦
            ι (stripMap w.map y) - ι (stripMap C.representative.map (y+(a,0)))
          ‖reverseReadbackJet ξ z‖ ≤ K * (‖d z‖ + ‖fderivWithin ℝ d Floer.closedStrip z‖) := by
  let r₀ := min C.component.tube.radius (r / (1 + ‖align.symm.toContinuousLinearMap‖))
  have hr₀ : 0 < r₀ := lt_min C.component.tube.radius_pos (div_pos hr (by positivity))
  obtain ⟨ρ,U,Q,hρ,hU,hRange,hQ,hQ₀,hRead⟩ :=
    exists_trineSpatialInverseCoordinates C.representative.map C.transport hr₀
  have hRead' (p : Sq) (y : P) (hy : ‖ι y - ι (C.representative.map p)‖ < ρ) :
      let x := Q (trineSpatialFeatures C.representative.map C.transport p,
        ι y - ι (C.representative.map p))
      x ∈ ball 0 C.component.tube.radius ∧ trineSpatialCompactTube C.representative.map C.transport (p,x) = y := by
    obtain ⟨hx,he⟩ := hRead p y hy
    exact ⟨ball_subset_ball (min_le_left _ _) hx,he⟩
  obtain ⟨η,hη,hηρ,hTrace⟩ := exists_trineSpatialRecovery_boundary_radius C.representative.map
    C.transport (trineSpatialStripEdges C.representative) C.component.tube C.component.tube_literal
    hρ Q hRange hQ.continuousOn hQ₀ hRead'
  refine ⟨min η (ρ/2),lt_min hη (half_pos hρ),?_⟩
  intro i' o' w a Ω hΩ hClose
  let g (z : Point) := z + (a,0)
  let p (z : Point) : Sq := (stripParameter (g z).1,chordParameter (g z).2)
  let d (z : Point) := ι (stripMap w.map z) - ι (C.representative.map (p z))
  let χ (z : Point) := trineSpatialResidualFeatureMap C.representative.map C.transport (g z)
  let ξ (z : Point) := align.symm (Q (χ z,d z))
  have hNear (z : Point) (hz : z ∈ Floer.closedStrip ∩ Ω) : ‖d z‖ < η := by
    rw [← dist_eq_norm,trineSpatialInclusion_dist]
    exact (hClose z hz).trans_le (min_le_left _ _)
  have hg (z : Point) (hz : z ∈ Floer.closedStrip) : g z ∈ Floer.closedStrip := by
    change (g z).2 ∈ Icc (0:ℝ) 1
    simpa only [g,Prod.snd_add,add_zero] using (show z.2 ∈ Icc (0:ℝ) 1 from hz)
  have hχ : ContDiffOn ℝ ∞ χ Floer.closedStrip :=
    (contDiffOn_trineSpatialResidualFeatureMap _ _ C.representative.smooth).comp
      (contDiff_id.add contDiff_const).contDiffOn hg
  have hd : ContDiffOn ℝ ∞ d Floer.closedStrip := by
    have h₀ : ContDiffOn ℝ ∞ (fun z : Point ↦ ι (stripMap w.map z)) Floer.closedStrip := contMDiffOn_iff_contDiffOn.1
      (contMDiff_trineSpatialInclusion.comp_contMDiffOn w.smooth)
    have h₁ : ContDiffOn ℝ ∞ (fun z : Point ↦ ι (stripMap C.representative.map (g z))) Floer.closedStrip := contMDiffOn_iff_contDiffOn.1 (contMDiff_trineSpatialInclusion.comp_contMDiffOn
      (C.representative.smooth.comp
        (contDiff_id.add contDiff_const).contMDiff.contMDiffOn hg))
    exact h₀.sub h₁
  refine ⟨ξ, align.symm.contDiff.comp_contDiffOn (hQ.comp ((hχ.mono inter_subset_left).prodMk (hd.mono inter_subset_left)) ?_), ?_, ?_, ?_⟩
  · intro z hz
    exact ⟨hRange (mem_range_self (p z)),mem_ball_zero_iff.mpr ((hNear z hz).trans_le hηρ)⟩
  · intro z hz
    obtain ⟨hx,hEq⟩ := hRead (p z) (stripMap w.map z) ((hNear z hz).trans_le hηρ)
    have hBall : Q (χ z,d z) ∈ ball 0 r₀ := hx
    refine ⟨?_,?_⟩
    · have hnx := mem_ball_zero_iff.mp hBall
      have hcap : ‖Q (χ z,d z)‖ < r / (1 + ‖align.symm.toContinuousLinearMap‖) :=
        hnx.trans_le (min_le_right _ _)
      rw [mem_ball_zero_iff]
      calc ‖ξ z‖ ≤ ‖align.symm.toContinuousLinearMap‖ * ‖Q (χ z,d z)‖ :=
          align.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ (1 + ‖align.symm.toContinuousLinearMap‖) * ‖Q (χ z,d z)‖ := by gcongr; linarith
        _ < r := by
          have hh := (lt_div_iff₀ (show 0 < 1 + ‖align.symm.toContinuousLinearMap‖ by positivity)).mp hcap
          rwa [mul_comm] at hh
    · change C.component.tube.tube (g z,align (ξ z)) = stripMap w.map z
      rw [← C.component.tube.compactTube_pullback,C.component.tube_literal]
      simpa only [ξ,χ,d,p,trineSpatialResidualFeatureMap,ContinuousLinearEquiv.apply_symm_apply] using hEq
  · intro j s hs
    let z : Point := (s,time j)
    have hz : z ∈ Floer.closedStrip ∩ Ω := ⟨by cases j <;> norm_num [z,Floer.closedStrip],hs⟩
    have hpar : p z = trineSpatialEdge j (s+a) := by
      cases j <;> simp [p,g,z,trineSpatialEdge]
    have hLabel : stripMap w.map z ∈ (trineArcBrane j).support := by
      cases j
      · simpa [z,trineArcBrane_support,stripMap,stripLabels,projIcc_of_mem] using w.atLower (stripParameter s)
      · simpa [z,trineArcBrane_support,stripMap,stripLabels,projIcc_of_mem] using w.atUpper (stripParameter s)
    have hD : ‖ι (stripMap w.map z) - ι (C.representative.map (trineSpatialEdge j (s+a)))‖ < η := by
      simpa only [d,hpar] using hNear z hz
    have hh := hTrace j (s+a) (stripMap w.map z) hLabel hD
    change align (ξ z) ∈ _
    simpa only [ξ,ContinuousLinearEquiv.apply_symm_apply,χ,d,
      trineSpatialResidualFeatureMap,g,p,hpar] using hh

  · let Q' (v : TrineSpatialFeatures × (Fin 3 → Vec3)) := align.symm (Q v)
    let K₀ := range (trineSpatialFeatures C.representative.map C.transport)
    have hK₀ : IsCompact K₀ := isCompact_range (trineSpatialFeatures C.representative.map C.transport).continuous
    have hQ' : ContDiffOn ℝ ∞ Q' (U ×ˢ ball 0 ρ) := align.symm.contDiff.comp_contDiffOn hQ
    have hJet (z : Point) (hz : z ∈ Floer.closedStrip) :
        ‖fderivWithin ℝ χ Floer.closedStrip z‖ ≤ 2 * ‖C.component.background‖ := by
      let F := trineSpatialResidualFeatureMap C.representative.map C.transport
      have hfC : ContDiffOn ℝ ∞ F Floer.closedStrip :=
        contDiffOn_trineSpatialResidualFeatureMap _ _ C.representative.smooth
      have hgD : HasFDerivWithinAt g (ContinuousLinearMap.id ℝ Point) Floer.closedStrip z :=
        ((hasFDerivAt_id z).add_const (a,0)).hasFDerivWithinAt
      have he := ((hfC.differentiableOn (by simp) _ (hg z hz)).hasFDerivWithinAt.comp z hgD hg).fderivWithin
        (uniqueDiffOn_closedStrip z hz)
      change fderivWithin ℝ χ Floer.closedStrip z =
        (fderivWithin ℝ F Floer.closedStrip (g z)).comp (ContinuousLinearMap.id ℝ Point) at he
      rw [he,ContinuousLinearMap.comp_id]
      exact norm_fderivWithin_trineSpatialResidualFeatureMap_le _ _ _
        C.component.background_jet (hg z hz)
    obtain ⟨_,K,hK,hJetBound⟩ := exists_reverseExterior_readout_firstJetBound hU hK₀ hRange
      hρ (by positivity : 0 ≤ 2 * ‖C.component.background‖) Q' hQ' χ d hχ hd
      (fun z _ ↦ mem_range_self (p z)) hJet
      (fun z _ ↦ by change align.symm (Q (trineSpatialFeatures _ _ (p z),0)) = 0; rw [hQ₀,map_zero])
      hΩ (fun z hz ↦ by
        rw [← dist_eq_norm,trineSpatialInclusion_dist]
        exact ((hClose z hz).trans_le (min_le_right _ _)).le)
    exact ⟨K,hK,fun z hz ↦ hJetBound z hz⟩

end JainFirst.Pairwise.TrineAmbient

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trine_component_physical_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trine_component_physical_readback
