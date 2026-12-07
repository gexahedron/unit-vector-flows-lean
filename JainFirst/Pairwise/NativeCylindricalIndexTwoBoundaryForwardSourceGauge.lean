module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardCentralProfiles
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardExteriorProfiles
public import JainFirst.Pairwise.TrineSpatialGluingSplicedAlignment
public import JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyContinuous

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Local norm-continuous gauges on the actual varying cylindrical
weighted source. Exact left and right projections are aligned and
the true finite Darboux projection is spliced only where all active
projections have the same physical trace range. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Pairwise.TrineAmbient.GluingSplicedProjection
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
open TauCeti.Floer (pregluingCutoff)

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "sideTime" b => (if b then (1 : ℝ) else 0)

variable {X Y E H M : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {δ : ℝ} {PL PR : Bool → ℝ → Submodule ℝ E}


private theorem fixed_range_idempotent (p : (E →L[ℝ] E)) (P : Submodule ℝ E)
    (hRange : p.range = P) (hFix : ∀ v ∈ P, p v = v) :
    p * p = p ∧ (∀ v, p v = v ↔ v ∈ P) := by
  have hMem (v : E) : p v ∈ P := hRange ▸ LinearMap.mem_range_self _ v
  refine ⟨?_,fun v ↦ ⟨fun h ↦ h ▸ hMem v,hFix v⟩⟩
  apply ContinuousLinearMap.ext
  exact fun v ↦ hFix _ (hMem v)

/-- Exact family of continuous gauge jets around every sufficiently long
base length, with the original cylindrical trace plane assigned at
every real length. Inputs on the exteriors are the existing original
projector/derivative limits; the compact branch uses the very same
actual finite readouts as the nonlinear preglue. The source transports
are valid for the original weight, without changing its magnitude. -/
theorem exists_cylindrical_forward_continuousSourceGauge
    (S : SpatialStripTube I (M := M) δ PL) (T : SpatialStripTube I (M := M) δ PR)
    (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (a : C(Square,X)) (b : C(Square,Y))
    {F₀ : X × E → E} {F₁ : Y × E → E} {U₀ : Set (X × E)} {U₁ : Set (Y × E)}
    {eL eR : E ≃L[ℝ] E} {r₀ r₁ rChart : ℝ}
    (N : CompactNeckBall a b F₀ F₁ U₀ U₁ eL eR r₀ r₁ rChart)
    (B : Bool → Submodule ℝ E)
    (hA : ∀ j : Bool, ContDiff ℝ ∞ (fun s : ℝ ↦ a (stripParameter s,chordParameter (sideTime j))))
    (hB : ∀ j : Bool, ContDiff ℝ ∞ (fun s : ℝ ↦ b (stripParameter s,chordParameter (sideTime j))))
    (hPhysical : ∀ j : Bool, ∀ᶠ ℓ : ℝ in atTop, ∀ s : ℝ, |s| ≤ 3 →
      DirectSplice.movingFrame ψ S T eL eR ℓ (s,sideTime j) =
        fiberDerivative (compactChordSplice F₀ F₁ eL eR)
          ((a (stripParameter (s+ℓ),chordParameter (sideTime j)),
            b (stripParameter (s-ℓ),chordParameter (sideTime j)),pregluingCutoff s),(0 : E)) ∧
      DirectSplice.tracePlanes ψ S T eL eR B ℓ j s =
        (B j).comap (DirectSplice.movingFrame ψ S T eL eR ℓ (s,sideTime j)).toLinearMap)
    (pL pR : Bool → ℝ → (E →L[ℝ] E)) (pLlo pLhi pRlo pRhi : Bool → (E →L[ℝ] E))
    (hDiffL : ∀ j, ContDiff ℝ ∞ (pL j)) (hDiffR : ∀ j, ContDiff ℝ ∞ (pR j))
    (hTailL : ∀ j, Tendsto (pL j) atBot (𝓝 (pLlo j)) ∧ Tendsto (pL j) atTop (𝓝 (pLhi j)) ∧
      Tendsto (deriv (pL j)) atBot (𝓝 0) ∧ Tendsto (deriv (pL j)) atTop (𝓝 0))
    (hTailR : ∀ j, Tendsto (pR j) atBot (𝓝 (pRlo j)) ∧ Tendsto (pR j) atTop (𝓝 (pRhi j)) ∧
      Tendsto (deriv (pR j)) atBot (𝓝 0) ∧ Tendsto (deriv (pR j)) atTop (𝓝 0))
    (hPL : ∀ j s, (pL j s).range = PL j s ∧ ∀ v ∈ PL j s, pL j s v = v)
    (hPR : ∀ j s, (pR j s).range = PR j s ∧ ∀ v ∈ PR j s, pR j s v = v) :
    ∃ L : ℝ, Nonempty (∀ ℓ₀ : Ioi L,
      ContinuousWeightedSourceGaugeFamily
        (fun ℓ : Ioi L ↦ DirectSplice.tracePlanes ψ S T eL eR B ℓ.val) ℓ₀) := by
  have hCentral (j : Bool) :=
    exists_cylindrical_forward_centralProjectionProfiles S T ψ a b N B j (hA j) (hB j) (hPhysical j)
  choose A c dc hC hDC hCplane hCsmooth hCDeriv using hCentral
  have hEL (j : Bool) := exists_cylindrical_originalTraceTranslatedProfiles (pL j) (hDiffL j)
    (pLlo j) (pLhi j) (hTailL j).1 (hTailL j).2.1 (hTailL j).2.2.1 (hTailL j).2.2.2
  have hER (j : Bool) := exists_cylindrical_originalTraceTranslatedProfiles (pR j) (hDiffR j)
    (pRlo j) (pRhi j) (hTailR j).1 (hTailR j).2.1 (hTailR j).2.2.1 (hTailR j).2.2.2
  choose L dL hL hdL hLval hLdiff hLderiv using hEL
  choose R dR hR hdR hRval hRdiff hRderiv using hER
  let m := max (A false) (A true)
  have hAm (j : Bool) : A j ≤ m := by cases j <;> first | exact le_max_left _ _ | exact le_max_right _ _
  let sub (j : Bool) (ℓ : Ioi m) : Ioi (A j) := ⟨ℓ.val,(hAm j).trans_lt ℓ.property⟩
  have hSub (j : Bool) : Continuous (sub j) := continuous_subtype_val.subtype_mk _
  let l (ℓ : Ioi m) (j : Bool) := align eL (L j ℓ.val)
  let r (ℓ : Ioi m) (j : Bool) := align eR (R j (-ℓ.val))
  let dl (ℓ : Ioi m) (j : Bool) := align eL (dL j ℓ.val)
  let dr (ℓ : Ioi m) (j : Bool) := align eR (dR j (-ℓ.val))
  let p (ℓ : Ioi m) (j : Bool) := splice (l ℓ j) (r ℓ j) (c j (sub j ℓ))
  let dp (ℓ : Ioi m) (j : Bool) := spliceDeriv (l ℓ j) (dl ℓ j) (r ℓ j) (dr ℓ j)
    (c j (sub j ℓ)) (dc j (sub j ℓ))
  have hl (j : Bool) : Continuous fun ℓ ↦ l ℓ j :=
    (align eL).continuous.comp ((hL j).comp continuous_subtype_val)
  have hr (j : Bool) : Continuous fun ℓ ↦ r ℓ j :=
    (align eR).continuous.comp ((hR j).comp continuous_subtype_val.neg)
  have hdl (j : Bool) : Continuous fun ℓ ↦ dl ℓ j :=
    (align eL).continuous.comp ((hdL j).comp continuous_subtype_val)
  have hdr (j : Bool) : Continuous fun ℓ ↦ dr ℓ j :=
    (align eR).continuous.comp ((hdR j).comp continuous_subtype_val.neg)
  have hp (j : Bool) : Continuous fun ℓ ↦ p ℓ j :=
    continuous_splice _ _ _ (hl j) (hr j) ((hC j).comp (hSub j))
  have hdp (j : Bool) : Continuous fun ℓ ↦ dp ℓ j :=
    continuous_spliceDeriv _ _ _ _ _ _ (hl j) (hdl j) (hr j) (hdr j)
      ((hC j).comp (hSub j)) ((hDC j).comp (hSub j))
  have hSmooth (ℓ : Ioi m) (j : Bool) : ContDiff ℝ ∞ (p ℓ j) :=
    contDiff_splice _ _ _ (contDiff_align eL _ (hLdiff j ℓ.val))
      (contDiff_align eR _ (hRdiff j (-ℓ.val))) (hCsmooth j (sub j ℓ))
  have hDeriv (ℓ : Ioi m) (j : Bool) (s : ℝ) : dp ℓ j s = deriv (p ℓ j) s := by
    exact (hasDerivAt_splice _ _ _ _ _ _
      (fun t ↦ hasDerivAt_align eL _ _ t (hLderiv j ℓ.val t))
      (fun t ↦ hasDerivAt_align eR _ _ t (hRderiv j (-ℓ.val) t))
      (hCDeriv j (sub j ℓ)) s).deriv.symm
  have hProj (ℓ : Ioi m) (j : Bool) (s : ℝ) :
      (∀ v, p ℓ j s v = v ↔ v ∈ DirectSplice.tracePlanes ψ S T eL eR B ℓ.val j s) ∧
        p ℓ j s * p ℓ j s = p ℓ j s := by
    refine splice_projection (l ℓ j) (r ℓ j) (c j (sub j ℓ))
      (DirectSplice.tracePlanes ψ S T eL eR B ℓ.val j) ?_ ?_ ?_ s
    · intro t ht
      have hh := fixed_range_idempotent (pL j (t+ℓ.val)) (PL j (t+ℓ.val)) (hPL j _).1 (hPL j _).2
      have h := alignmentMap_projection eL _ _ hh.1 hh.2
      simpa only [DirectSplice.tracePlanes,ht,ite_true,l,align_apply,hLval] using h
    · intro t ht
      have hn : ¬ t ≤ -1 := by linarith
      have hh := fixed_range_idempotent (pR j (t-ℓ.val)) (PR j (t-ℓ.val)) (hPR j _).1 (hPR j _).2
      have h := alignmentMap_projection eR _ _ hh.1 hh.2
      simpa only [DirectSplice.tracePlanes,hn,ht,ite_false,ite_true,r,align_apply,hRval,sub_eq_add_neg] using h
    · intro t _
      exact hCplane j (sub j ℓ) t
  exact ⟨m,⟨fun ℓ₀ ↦ projectionContinuousWeightedSourceGaugeFamily _ p dp hp hdp hSmooth hDeriv
    (fun ℓ j s ↦ (hProj ℓ j s).2) (fun ℓ j s ↦ (hProj ℓ j s).1) ℓ₀⟩⟩

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_cylindrical_forward_continuousSourceGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_cylindrical_forward_continuousSourceGauge
