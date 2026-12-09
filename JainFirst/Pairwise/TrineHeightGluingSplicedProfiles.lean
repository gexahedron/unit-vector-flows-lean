module

public import JainFirst.Pairwise.TrineHeightGluingSplicedCentral
public import JainFirst.Pairwise.TrineSpatialGluingSplicedAlignment
public import JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyActualProfiles
public import JainFirst.Pairwise.TrineHeightDecay

/-!
# Continuous projector jets for the entire original splice domain

The original translated component projections and the actual central
frame are joined with a fixed partition. The resulting projections have
exactly the complete piecewise spliced planes as their ranges. Their
values and true longitudinal derivatives vary continuously in the
supremum norm on a produced ray of neck lengths.
-/

public noncomputable section

open Filter Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 GluingSplicedProjection

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "Endo" => Fibre →L[ℝ] Fibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  (I : TrineHeightGluingInverseFamily L R ψ B)

local notation "Planes" => chordSplicedPlanes D hσ ψ L.component.tube R.component.tube
  I.left_alignment I.right_alignment B

/-- Actual native tails and the retained central tube produce all
projector hypotheses for the full weighted splice source. -/
theorem TrineHeightGluingInverseFamily.exists_splicedProjectionProfiles
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t,p) w = triangleProductStructure p w) :
    ∃ ℓ₀ : ℝ, 6 ≤ ℓ₀ ∧
      ∃ p dp : Ici ℓ₀ → Bool → ℝ →ᵇ Endo,
        (∀ j, Continuous (fun a ↦ p a j)) ∧
        (∀ j, Continuous (fun a ↦ dp a j)) ∧
        (∀ a j, ContDiff ℝ ∞ (p a j)) ∧
        (∀ a j s, dp a j s = deriv (p a j) s) ∧
        (∀ a j s, p a j s * p a j s = p a j s) ∧
        ∀ a j s v, p a j s v = v ↔ v ∈ Planes a j s := by
  classical
  obtain ⟨γ,hγ,hDecay⟩ := exists_trineHeight_uniform_nativeAsymptotics_of_locallyRound ε hε hπ
  obtain ⟨oi,ni,hi⟩ := firstSphereHeight_fourChord_classification D ε hH hε hπ input
  obtain ⟨om,nm,hm⟩ := firstSphereHeight_fourChord_classification D ε hH hε hπ middle
  obtain ⟨oo,no,ho⟩ := firstSphereHeight_fourChord_classification D ε hH hε hπ output
  let aL (out : Bool) := if out then globalArcEndPoint oo no else globalArcEndPoint om nm
  let aR (out : Bool) := if out then globalArcEndPoint om nm else globalArcEndPoint oi ni
  have hL (out : Bool) (t : ChordInterval) : (if out then output else middle).val t = aL out := by
    cases out
    · exact hm t
    · exact ho t
  have hR (out : Bool) (t : ChordInterval) : (if out then middle else input).val t = aR out := by
    cases out
    · exact hi t
    · exact hm t
  obtain ⟨dL,hdL,hDL⟩ := exists_trineSpatialGluingProjectionLineDerivative
    L.representative L.transport L.certified (half_pos hγ)
    (hDecay D hH hRound middle output L.representative (γ/2) (half_pos hγ) (half_lt_self hγ)) aL hL
  obtain ⟨dR,hdR,hDR⟩ := exists_trineSpatialGluingProjectionLineDerivative
    R.representative R.transport R.certified (half_pos hγ)
    (hDecay D hH hRound input middle R.representative (γ/2) (half_pos hγ) (half_lt_self hγ)) aR hR
  obtain ⟨ℓ₀,hℓ₀,c,dc,hc,hdc,hcs,hcd,hcp⟩ := I.exists_splicedCentralProfiles
  let l (a : Ici ℓ₀) (j : Bool) := align I.left_alignment
    (trineSpatialGluingProjectionLine L.representative L.transport a j)
  let r (a : Ici ℓ₀) (j : Bool) := align I.right_alignment
    (trineSpatialGluingProjectionLine R.representative R.transport (-(a : ℝ)) j)
  let dl (a : Ici ℓ₀) (j : Bool) := align I.left_alignment (dL a j)
  let dr (a : Ici ℓ₀) (j : Bool) := align I.right_alignment (dR (-(a : ℝ)) j)
  have hl (j : Bool) : Continuous (fun a ↦ l a j) :=
    (align I.left_alignment).continuous.comp
      ((continuous_trineSpatialGluingProjectionLine L.representative L.transport j).comp
        continuous_subtype_val)
  have hr (j : Bool) : Continuous (fun a ↦ r a j) :=
    (align I.right_alignment).continuous.comp
      ((continuous_trineSpatialGluingProjectionLine R.representative R.transport j).comp
        continuous_subtype_val.neg)
  have hdl (j : Bool) : Continuous (fun a ↦ dl a j) :=
    (align I.left_alignment).continuous.comp ((hdL j).comp continuous_subtype_val)
  have hdr (j : Bool) : Continuous (fun a ↦ dr a j) :=
    (align I.right_alignment).continuous.comp ((hdR j).comp continuous_subtype_val.neg)
  have hls (a : Ici ℓ₀) (j : Bool) : ContDiff ℝ ∞ (l a j) :=
    contDiff_align I.left_alignment _
      (contDiff_trineSpatialGluingProjectionLine L.representative L.transport a j)
  have hrs (a : Ici ℓ₀) (j : Bool) : ContDiff ℝ ∞ (r a j) :=
    contDiff_align I.right_alignment _
      (contDiff_trineSpatialGluingProjectionLine R.representative R.transport (-(a : ℝ)) j)
  have hlD (a : Ici ℓ₀) (j : Bool) (s : ℝ) : HasDerivAt (l a j) (dl a j s) s := by
    apply hasDerivAt_align
    rw [hDL]
    exact ((contDiff_trineSpatialGluingProjectionLine L.representative L.transport a j).differentiable
      (by simp) s).hasDerivAt
  have hrD (a : Ici ℓ₀) (j : Bool) (s : ℝ) : HasDerivAt (r a j) (dr a j s) s := by
    apply hasDerivAt_align
    rw [hDR]
    exact ((contDiff_trineSpatialGluingProjectionLine R.representative R.transport (-(a : ℝ)) j).differentiable
      (by simp) s).hasDerivAt
  let p (a : Ici ℓ₀) (j : Bool) := splice (l a j) (r a j) (c a j)
  let dp (a : Ici ℓ₀) (j : Bool) := spliceDeriv (l a j) (dl a j) (r a j) (dr a j) (c a j) (dc a j)
  have hProjection (a : Ici ℓ₀) (j : Bool) (s : ℝ) :
      (∀ v, p a j s v = v ↔ v ∈ Planes a j s) ∧ p a j s * p a j s = p a j s := by
    apply splice_projection (l a j) (r a j) (c a j) (Planes a j)
    · intro s hs
      have h := alignmentMap_projection I.left_alignment
        (trineSpatialPlanes L.representative.map L.transport (trineSpatialStripEdges L.representative) j (s+a))
        (trineSpatialGluingProjectionLine L.representative L.transport a j s)
        (trineSpatialGluingTraceProjectionTranslated_idempotent L.representative L.transport j a (s,0))
        (trineSpatialGluingTraceProjectionTranslated_eq_self_iff L.representative L.transport j a (s,0))
      change (∀ v, l a j s v ∈ _) ∧ (∀ v ∈ _, l a j s v = v) at h
      simpa only [chordSplicedPlanes,ite_eq_left hs] using h
    · intro s hs
      have h := alignmentMap_projection I.right_alignment
        (trineSpatialPlanes R.representative.map R.transport (trineSpatialStripEdges R.representative) j
          (s+(-(a : ℝ))))
        (trineSpatialGluingProjectionLine R.representative R.transport (-(a : ℝ)) j s)
        (trineSpatialGluingTraceProjectionTranslated_idempotent R.representative R.transport j (-(a : ℝ)) (s,0))
        (trineSpatialGluingTraceProjectionTranslated_eq_self_iff R.representative R.transport j (-(a : ℝ)) (s,0))
      change (∀ v, r a j s v ∈ _) ∧ (∀ v ∈ _, r a j s v = v) at h
      simpa only [chordSplicedPlanes,ite_eq_right (by linarith : ¬s ≤ -1),ite_eq_left hs,
        sub_eq_add_neg] using h
    · intro s _
      exact hcp a j s
  refine ⟨ℓ₀,hℓ₀,p,dp,?_,?_,?_,?_,?_,?_⟩
  · intro j
    exact continuous_splice (fun a ↦ l a j) (fun a ↦ r a j) (fun a ↦ c a j) (hl j) (hr j) (hc j)
  · intro j
    exact continuous_spliceDeriv (fun a ↦ l a j) (fun a ↦ dl a j)
      (fun a ↦ r a j) (fun a ↦ dr a j) (fun a ↦ c a j) (fun a ↦ dc a j)
      (hl j) (hdl j) (hr j) (hdr j) (hc j) (hdc j)
  · intro a j
    exact contDiff_splice _ _ _ (hls a j) (hrs a j) (hcs a j)
  · intro a j s
    exact (hasDerivAt_splice _ _ _ _ _ _ (hlD a j) (hrD a j) (hcd a j) s).deriv.symm
  · intro a j s
    exact (hProjection a j s).2
  · intro a j s
    exact (hProjection a j s).1

end JainFirst.Pairwise.TrineAmbient
