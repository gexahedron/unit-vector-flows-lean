module

public import JainFirst.Pairwise.TrineSpatialGluingSplicedCentral
public import JainFirst.Pairwise.TrineSpatialGluingSmoothParameterBackground
public import JainFirst.Pairwise.TrineHeightGluingInverse
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-!
# Central projection profiles of the retained height-gluing family

The central frame is read from the same finite splice and the same native
component features as the original nonlinear tube. Its actual moving
planes therefore admit compact projection profiles with continuous first
jets in the neck parameter.
-/

public noncomputable section

open Filter Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 GluingSplicedProjection

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "Endo" => Fibre →L[ℝ] Fibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => ℝ × ℝ
local notation "PairFeatures" => TrineSpatialFeatures × TrineSpatialFeatures × ℝ
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local notation "time" b => (if b = true then (1 : ℝ) else 0)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  (I : TrineHeightGluingInverseFamily L R ψ B)

local notation "Planes" => chordSplicedPlanes D hσ ψ L.component.tube R.component.tube
  I.left_alignment I.right_alignment B

local notation "Φ" => compactChordSplice
  (trineGluingChordReadout L.representative.map D ψ)
  (trineGluingChordReadout R.representative.map D ψ) I.left_alignment I.right_alignment

local notation "q" => spatialSpliceMiddleFeature
  (trineSpatialResidualFeatureMap L.representative.map L.transport)
  (trineSpatialResidualFeatureMap R.representative.map R.transport)

/-- Joint smoothness of the literal middle feature along either original
boundary line, including the neck parameter. -/
theorem TrineHeightGluingInverseFamily.contDiff_boundaryMiddleFeature (j : Bool) :
    ContDiff ℝ ∞ (fun z : Point ↦ q z.1 (z.2,time j)) := by
  have h := (contDiffOn_spatialGluingSmoothParameterMiddleJet
    (trineSpatialResidualFeatureMap L.representative.map L.transport)
    (trineSpatialResidualFeatureMap R.representative.map R.transport)
    (contDiffOn_trineSpatialResidualFeatureMap L.representative.map L.transport L.representative.smooth)
    (contDiffOn_trineSpatialResidualFeatureMap R.representative.map R.transport R.representative.smooth)).fst
  have hmap : ContDiff ℝ ∞ (fun z : Point ↦ (z.1,(z.2,time j))) :=
    contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  apply contDiffOn_univ.mp
  exact h.comp hmap.contDiffOn (fun z _ ↦ ⟨mem_univ _,by
    cases j <;> norm_num [Floer.closedStrip]⟩)

/-- The finite central Jacobian is smooth throughout the original
admissible finite-feature neighborhood. -/
theorem TrineHeightGluingInverseFamily.contDiffOn_centralJacobian :
    ContDiffOn ℝ ∞ (fun a : PairFeatures ↦ fiberDerivative Φ (a,0)) I.neighbourhood := by
  have h : ContDiffOn ℝ ∞ (fiberDerivative Φ)
      (I.neighbourhood ×ˢ ball (0 : Fibre) I.radius) :=
    (I.splice_smooth.fderiv_of_isOpen
    (I.neighbourhood_open.prod isOpen_ball) (by simp)).clm_comp
      (contDiffOn_const (c := ContinuousLinearMap.inr ℝ PairFeatures Fibre))
  exact h.comp (contDiffOn_id.prodMk contDiffOn_const)
    (fun a ha ↦ ⟨ha,mem_ball_self I.radius_pos⟩)

/-- The actual full spliced planes have central projection profiles on
one produced neck ray. Both their value and their genuine longitudinal
derivative vary continuously in the supremum norm. -/
theorem TrineHeightGluingInverseFamily.exists_splicedCentralProfiles :
    ∃ ℓ₀ : ℝ, 6 ≤ ℓ₀ ∧
      ∃ c dc : Ici ℓ₀ → Bool → C(Window,Endo),
        (∀ j, Continuous (fun a ↦ c a j)) ∧
        (∀ j, Continuous (fun a ↦ dc a j)) ∧
        (∀ a j, ContDiff ℝ ∞ (extend (c a j))) ∧
        (∀ a j s, HasDerivAt (extend (c a j))
          (retractDeriv s • extend (dc a j) s) s) ∧
        ∀ (a : Ici ℓ₀) j (s : Window),
          (∀ v, c a j s v ∈ Planes a j s) ∧
          (∀ v ∈ Planes a j s, c a j s v = v) := by
  classical
  let Packet (ℓ : ℝ) := TrineGluingNonlinearTubeData L.component R.component ψ B
    I.left_alignment I.right_alignment I.middle_data I.whole_data
    I.radius I.neighbourhood I.chart_radius ℓ
  have hEvent : ∀ᶠ ℓ : ℝ in atTop, Nonempty (Packet ℓ) ∧ 6 ≤ ℓ := by
    filter_upwards [I.eventual_inverse,eventually_ge_atTop (6 : ℝ)] with ℓ hℓ hLong
    exact ⟨hℓ.1,hLong⟩
  obtain ⟨ℓ₀,hℓ₀⟩ := eventually_atTop.1 hEvent
  have hBase : 6 ≤ ℓ₀ := (hℓ₀ ℓ₀ le_rfl).2
  let packet (a : Ici ℓ₀) : Packet a := Classical.choice (hℓ₀ a a.property).1
  have hLong (a : Ici ℓ₀) (s : Window) : |(s : ℝ)| ≤ (a : ℝ)/2 := by
    have hs := abs_le.mpr s.property
    have ha : ℓ₀ ≤ (a : ℝ) := a.property
    linarith
  have hStrip (j : Bool) (s : ℝ) : (s,time j) ∈ Floer.closedStrip := by
    cases j <;> norm_num [Floer.closedStrip]
  let feature (j : Bool) (z : Point) := q z.1 (z.2,time j)
  let O (j : Bool) : Set Point := feature j ⁻¹' I.neighbourhood
  let J (j : Bool) (z : Point) := fiberDerivative Φ (feature j z,0)
  have hf (j : Bool) : ContDiff ℝ ∞ (feature j) := TrineHeightGluingInverseFamily.contDiff_boundaryMiddleFeature (L := L) (R := R) j
  have hO (j : Bool) : IsOpen (O j) := I.neighbourhood_open.preimage (hf j).continuous
  have hJ (j : Bool) : ContDiffOn ℝ ∞ (J j) (O j) :=
    I.contDiffOn_centralJacobian.comp (hf j).contDiffOn (fun _ hz ↦ hz)
  have hInv (j : Bool) (z : Point) (hz : z ∈ O j) : (J j z).IsInvertible :=
    (I.finite_regular (feature j z) hz 0 (mem_ball_self I.radius_pos)).2
  have hU (j : Bool) : Ici ℓ₀ ×ˢ Icc (-3 : ℝ) 3 ⊆ O j := by
    intro z hz
    exact ((packet ⟨z.1,hz.1⟩).middle (z.2,time j) (hStrip j z.2)
      (hLong ⟨z.1,hz.1⟩ ⟨z.2,hz.2⟩) 0 (mem_ball_self I.radius_pos)).1
  choose p hp hfix using fun j : Bool ↦ exists_fixedProjection (B j)
  have hProfiles (j : Bool) := exists_centralProfiles (Ici ℓ₀) (O j) (hO j)
    (fun z ↦ conjugate (p j) (J j z))
    (contDiffOn_conjugate (p j) (J j) (hJ j) (hInv j)) (hU j)
  choose c dc hc hd hread hsmooth hder using hProfiles
  refine ⟨ℓ₀,hBase,(fun a j ↦ c j a),(fun a j ↦ dc j a),hc,hd,
    (fun a j ↦ hsmooth j a),(fun a j s ↦ hder j a s),?_⟩
  intro a j s
  have hP := (packet a).middle_planes j s (hLong a s)
  have hFrame := ((packet a).frame_literal (s,time j) (hStrip j s) (hLong a s)).1
  have hJliteral : chordSplicedFibreJacobian D hσ ψ L.component.tube R.component.tube
      I.left_alignment I.right_alignment (a : ℝ) (s,time j) = J j (a,s) := hFrame
  rw [hP,hJliteral,hread j a s]
  exact conjugate_projection (B j) (p j) (J j (a,s)) (hp j) (hfix j)
    (hInv j (a,s) (hU j ⟨a.property,s.property⟩))

end JainFirst.Pairwise.TrineAmbient
