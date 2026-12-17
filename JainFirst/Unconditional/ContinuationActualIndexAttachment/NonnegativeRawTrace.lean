module

public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHFixedRawTraceProfiles
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.NonnegativeFeatureTail

public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHFixedFeatureTailRate
public import JainFirst.Unconditional.ContinuationActualIndex.RelativeWidthLinearReadout

/-! Nonnegative-neck extension of the existing FiniteHFixedRawTraceProfiles proof.
The same finite-neck clock, original weight, full transverse width and frozen
physical data are retained. The tail argument only needs 0 ≤ T, so it includes
the original zero-neck member without replacing it by a positive neck.

 Extract the raw boundary-chart inputs from the same finite-H inverse
centre and the same certified frame. This does not choose projections. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open JainFirst.Unconditional.ContinuationActualIndex
open JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 ContinuationEndJets ContinuationRemovable JainFirst.Pairwise
  Pairwise.NativeCylindricalSelectedComparison Pairwise.NativeRelativeContinuationMoving
  FiniteHReadoutTransport

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Width" => Icc (0 : ℝ) 1
local notation "Scl" => Floer.closedStrip
local notation "face" d:max => ite (d = true) chordFinish chordStart
local notation "tail" d:max => ite (d = true) (atTop : Filter ℝ) atBot

local notation "R²" => EuclideanSpace ℝ (Fin 2)
local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
  (sphereProductModel D))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "FrameMatrix" => Fibre →L[ℝ] Ambient
local notation "Base" => CobordismFixedBoundaryFeatures Fibre Ambient
local notation "Feature" => Point × (ℝ × Base)

/-- Return the literal raw centre and matrix profiles of this fixed strip,
at the smaller of the two unchanged selected positive rates. -/
theorem finiteH_fixedRawTraceProfiles_of_originalSignedJets_nonnegative
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
    (forward : Bool) {T : ℝ} (hT : 0 ≤ T)
    (c : C(ChordInterval,ℝ)) (hc : ∀ s, c (stripParameter s) = continuationBoundedLength (T+1) s)
    (τ : C(Square,ℝ)) (hτ : ∀ q, τ q = (1 - (q.2 : ℝ)) * compactClock forward T q.1)
    {form : SmoothTwoForm I Target} {D₀ : ContinuationData form}
    {lower upper : ChordInterval → Set Target} {input output : C(ChordInterval,Target)}
    (u : ContinuationStrip D₀ lower upper input output) {δ : ℝ}
    (hEnd : ContinuationStripFullEndJets u δ)
    (hIn : ∀ t : ChordInterval, input t = input chordStart)
    (hOut : ∀ t : ChordInterval, output t = output chordStart)
    (v : C(Square,Target))
    (hvRead : EqOn (stripMap v)
      (fun z ↦ (finiteNeckInverseGraph W forward T (stripMap u.map) z).2) Scl)
    (F : CobordismFixedBoundaryAmbientFrame incl v) :
    let v₀ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.1,v.continuous.fst.snd.fst⟩
    let v₁ : C(Square,UnitSphere) := ⟨fun q ↦ (v q).1.2.2,v.continuous.fst.snd.snd⟩
    let vD : C(Square,D → UnitSphere) := ⟨fun q ↦ (v q).2,v.continuous.snd⟩
    ∀ (T₀ : SphereStripTransport v₀) (T₁ : SphereStripTransport v₁) (Td : StripProductTransport vD),
    SphereStripCertifiedTails v₀ T₀.matrix →
    SphereStripCertifiedTails v₁ T₁.matrix →
    (∀ j, SphereStripCertifiedTails (stripSphereCoordinate vD j) (Td.coords j).matrix) →
    (∀ q, F.matrix q = ((ContinuousLinearMap.id ℝ ℂ).prodMap
      (((continuationRetainedCertFrameSphere v₀ T₀).matrix q).prodMap
        ((continuationRetainedCertFrameSphere v₁ T₁).matrix q))).prodMap
      ((continuationRetainedCertFrameSphereProduct vD Td).matrix q)) →
    ∃ rPos rNeg : ℝ, 0 < rPos ∧ 0 < rNeg ∧ δ < rPos ∧ δ < rNeg ∧
      ContinuationEndJetsAt u false input rPos ∧ ContinuationEndJetsAt u true output rNeg ∧
      ∀ d : Bool,
        let aV : Point → Ambient := fun z ↦ incl (v (face d,chordParameter z.2))
        let aF : Point → FrameMatrix := fun z ↦ F.matrix (face d,chordParameter z.2)
        let ρ := fun s : ℝ ↦ Real.exp (-(min rPos rNeg) * |s|)
        ContDiffOn ℝ ∞ aV Scl ∧ ContDiffOn ℝ ∞ aF Scl ∧
        (∃ K > (0 : ℝ), ∀ᶠ s in tail d, ∀ t ∈ Width,
          ‖(incl ∘ stripMap v) (s,t) - aV (s,t)‖ +
          ‖fderivWithin ℝ (incl ∘ stripMap v) Scl (s,t) -
            fderivWithin ℝ aV Scl (s,t)‖ ≤ K * ρ s) ∧
        (∃ K > (0 : ℝ), ∀ᶠ s in tail d, ∀ t ∈ Width,
          ‖stripMap F.matrix (s,t) - aF (s,t)‖ +
          ‖fderivWithin ℝ (stripMap F.matrix) Scl (s,t) -
            fderivWithin ℝ aF Scl (s,t)‖ ≤ K * ρ s) := by
  intro v₀ v₁ vD T₀ T₁ Td hT₀ hT₁ hTd hMat
  obtain ⟨rPos,rNeg,hPos,hNeg,hδPos,hδNeg,hJetsPos,hJetsNeg,hχ,hRates⟩ :=
    finiteH_fixedFeatureTailRate_of_originalSignedJets_nonnegative W forward hT c hc τ hτ u
      hEnd hIn hOut v hvRead F T₀ T₁ Td hT₀ hT₁ hTd hMat
  refine ⟨rPos,rNeg,hPos,hNeg,hδPos,hδNeg,hJetsPos,hJetsNeg,?_⟩
  intro d aV aF ρ
  let χ : Point → Feature :=
    stripMap (clockedPhysicalFeature c τ (cobordismFixedBoundaryFeature incl v F.matrix))
  let a : Point → Feature := finiteH_frozenPhysicalFeature forward d T v F ∘ Prod.snd
  let r₀ := if d then rPos else rNeg
  let ρ₀ := fun s : ℝ ↦ Real.exp (-r₀ * |s|)
  have hr : min rPos rNeg ≤ r₀ := by
    cases d
    · exact min_le_right rPos rNeg
    · exact min_le_left rPos rNeg
  have hExp (s : ℝ) : ρ₀ s ≤ ρ s :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hr) (abs_nonneg s))
  have hβ : ContDiffOn ℝ ∞ a Scl := (hRates d).2.1
  have hRel : RelativeWidthJetBound (tail d) ρ₀ χ a := (hRates d).2.2
  have hProfile : CobordismFixedBoundaryMatrixProfile F.matrix d ρ₀ := (hRates d).1
  let p : Feature →L[ℝ] (Ambient × FrameMatrix) :=
    (ContinuousLinearMap.snd ℝ ℝ (Ambient × FrameMatrix)).comp
      ((ContinuousLinearMap.snd ℝ ℝ Base).comp (ContinuousLinearMap.snd ℝ Point (ℝ × Base)))
  let pV : Feature →L[ℝ] Ambient := (ContinuousLinearMap.fst ℝ Ambient FrameMatrix).comp p
  have hSource : pV ∘ χ = incl ∘ stripMap v := by
    funext z
    rfl
  have hTarget : pV ∘ a = aV := by
    funext z
    rfl
  have hFConst : aF = fun _ : Point ↦ F.matrix (face d,stripTransportMidpoint) :=
    funext fun z ↦ hProfile.1 (chordParameter z.2)
  refine ⟨?_,?_,?_,?_⟩
  · rw [← hTarget]
    exact pV.contDiff.comp_contDiffOn hβ
  · rw [hFConst]
    exact contDiffOn_const
  · have hL := RelativeWidthJetBound.exists_positive_linearReadout pV
      (hχ.differentiableOn (by simp)) (hβ.differentiableOn (by simp)) hRel
      (fun _ ↦ Real.exp_nonneg _) hExp
    rw [hSource,hTarget] at hL
    exact hL
  · obtain ⟨K,hK,hRate⟩ := hProfile.2
    refine ⟨K,hK,?_⟩
    filter_upwards [hRate] with s hRate sTime ht
    rw [hFConst,fderivWithin_const_apply,sub_zero]
    exact (hRate sTime ht).trans (mul_le_mul_of_nonneg_left (hExp s) hK.le)

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_fixedRawTraceProfiles_of_originalSignedJets_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteH_fixedRawTraceProfiles_of_originalSignedJets_nonnegative

end JainFirst.Unconditional.ContinuationActualIndexAttachment
