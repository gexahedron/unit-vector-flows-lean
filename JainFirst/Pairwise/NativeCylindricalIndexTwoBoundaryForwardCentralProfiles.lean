module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryNeckBall
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryTraceSplice
public import JainFirst.Pairwise.TrineSpatialGluingSplicedCentral

import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Local strong continuity in the neck length: the compact central
projector and its true longitudinal derivative are built from the
exact finite Darboux feature frame. This is the central input to the
existing norm-continuous weighted source-gauge construction. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Pairwise.TrineAmbient.GluingSplicedProjection
open TauCeti.Floer (pregluingCutoff contDiff_pregluingCutoff)

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "sideTime" b => (if b then (1 : ℝ) else 0)

variable {X Y E H M : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {δ : ℝ} {PL PR : Bool → ℝ → Submodule ℝ E}


/-- At every sufficiently long real length, the SAME finite feature
Jacobian supplies continuous compact central projector and derivative
profiles. Their range is the literal source trace plane over the whole
buffer. The only overlap interface is the already-produced exact
equality of that source trace to the common Darboux comap, not any
assumption about continuity of its projector. -/
theorem exists_cylindrical_forward_centralProjectionProfiles
    (S : SpatialStripTube I (M := M) δ PL) (T : SpatialStripTube I (M := M) δ PR)
    (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (a : C(Square,X)) (b : C(Square,Y))
    {F₀ : X × E → E} {F₁ : Y × E → E} {U₀ : Set (X × E)} {U₁ : Set (Y × E)}
    {eL eR : E ≃L[ℝ] E} {r₀ r₁ rChart : ℝ}
    (N : CompactNeckBall a b F₀ F₁ U₀ U₁ eL eR r₀ r₁ rChart)
    (B : Bool → Submodule ℝ E) (j : Bool)
    (hA : ContDiff ℝ ∞ (fun s : ℝ ↦ a (stripParameter s,chordParameter (sideTime j))))
    (hB : ContDiff ℝ ∞ (fun s : ℝ ↦ b (stripParameter s,chordParameter (sideTime j))))
    (hPhysical : ∀ᶠ ℓ : ℝ in atTop, ∀ s : ℝ, |s| ≤ 3 →
      DirectSplice.movingFrame ψ S T eL eR ℓ (s,sideTime j) =
        fiberDerivative (compactChordSplice F₀ F₁ eL eR)
          ((a (stripParameter (s+ℓ),chordParameter (sideTime j)),
            b (stripParameter (s-ℓ),chordParameter (sideTime j)),pregluingCutoff s),(0 : E)) ∧
      DirectSplice.tracePlanes ψ S T eL eR B ℓ j s =
        (B j).comap (DirectSplice.movingFrame ψ S T eL eR ℓ (s,sideTime j)).toLinearMap) :
    ∃ L : ℝ, ∃ c dc : Ioi L → C(Window,(E →L[ℝ] E)), Continuous c ∧ Continuous dc ∧
      (∀ (ℓ : Ioi L) (s : Window),
        (∀ v, c ℓ s v ∈ DirectSplice.tracePlanes ψ S T eL eR B ℓ.val j s.val) ∧
        (∀ v ∈ DirectSplice.tracePlanes ψ S T eL eR B ℓ.val j s.val, c ℓ s v = v)) ∧
      (∀ ℓ : Ioi L, ContDiff ℝ ∞ (TrineAmbient.GluingSplicedProjection.extend (c ℓ))) ∧
      ∀ (ℓ : Ioi L) s, HasDerivAt (TrineAmbient.GluingSplicedProjection.extend (c ℓ))
        (retractDeriv s • TrineAmbient.GluingSplicedProjection.extend (dc ℓ) s) s := by
  obtain ⟨trim,hTrim,hTails⟩ := N.tail_features
  obtain ⟨L0,hL0⟩ := eventually_atTop.1 hPhysical
  let L := max (trim+4) L0
  let U := Ioi L
  let O := U ×ˢ Ioo (-4 : ℝ) 4
  have hO : IsOpen O := isOpen_Ioi.prod isOpen_Ioo
  let q (p : Point) := (a (stripParameter (p.2+p.1),chordParameter (sideTime j)),
    b (stripParameter (p.2-p.1),chordParameter (sideTime j)),pregluingCutoff p.2)
  have hq : ContDiff ℝ ∞ q :=
    (hA.comp (contDiff_snd.add contDiff_fst)).prodMk
      ((hB.comp (contDiff_snd.sub contDiff_fst)).prodMk (contDiff_pregluingCutoff.comp contDiff_snd))
  let Λ := compactChordSplice F₀ F₁ eL eR
  let Γ (p : Point) := fiberDerivative Λ (q p,(0 : E))
  have hFeat (p : Point) (hp : p ∈ O) : q p ∈ N.features := by
    have hℓ : trim+4 < p.1 := (le_max_left (trim+4) L0).trans_lt hp.1
    have hs : |p.2| ≤ p.1-trim := (abs_lt.mpr hp.2).le.trans (by linarith)
    exact hTails p.1 p.2 (chordParameter (sideTime j)) hs
  have hD : ContDiffOn ℝ ∞ (fiberDerivative Λ) (N.features ×ˢ ball (0 : E) N.radius) := by
    intro w hw
    have hx := (N.smooth w hw).contDiffAt ((N.features_isOpen.prod isOpen_ball).mem_nhds hw)
    have hInr : ContDiffAt ℝ ∞
        (fun _ : (X × Y × ℝ) × E ↦ ContinuousLinearMap.inr ℝ (X × Y × ℝ) E) w :=
      contDiffAt_const
    unfold fiberDerivative
    exact ((hx.fderiv_right (m := ∞) (by simp)).clm_comp hInr).contDiffWithinAt
  have hΓ : ContDiffOn ℝ ∞ Γ O :=
    hD.comp (hq.prodMk contDiff_const).contDiffOn
      (fun p hp ↦ ⟨hFeat p hp,mem_ball_self N.radius_pos⟩)
  have hInv (p : Point) (hp : p ∈ O) : (Γ p).IsInvertible :=
    (N.displaced (q p) (hFeat p hp) 0 (mem_ball_self N.radius_pos)).2.2.2.2.2
  obtain ⟨P0,hPmem,hPfix⟩ := exists_fixedProjection (B j)
  let Hc (p : Point) := conjugate P0 (Γ p)
  have hHc : ContDiffOn ℝ ∞ Hc O := contDiffOn_conjugate P0 Γ hΓ hInv
  have hU : U ×ˢ Icc (-3 : ℝ) 3 ⊆ O :=
    fun p hp ↦ ⟨hp.1, ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩⟩
  obtain ⟨c,dc,hc,hdc,hApply,hCont,hDeriv⟩ := exists_centralProfiles U O hO Hc hHc hU
  refine ⟨L,c,dc,hc,hdc,fun ℓ s ↦ ?_,hCont,hDeriv⟩
  have hp : (ℓ.val,s.val) ∈ O := hU ⟨ℓ.property,s.property⟩
  have hℓ : L0 ≤ ℓ.val := (le_max_right (trim+4) L0).trans ℓ.property.le
  obtain ⟨hFrame,hPlane⟩ := hL0 ℓ.val hℓ s.val (abs_le.mpr s.property)
  rw [hApply,hPlane,hFrame]
  exact conjugate_projection (B j) P0 (Γ (ℓ.val,s.val)) hPmem hPfix (hInv _ hp)

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_cylindrical_forward_centralProjectionProfiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_cylindrical_forward_centralProjectionProfiles
