module

public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHFixedFrozenCoefficientRate
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.NonnegativeFeatureTail

public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHFixedFeatureTailRate
public import JainFirst.Unconditional.ContinuationActualIndex.NativePairTransverseRateAdapter
public import JainFirst.Pairwise.HamiltonianImageContinuationAmbientCoefficients
public import JainFirst.Analysis.BoundedOpenComposition

/-! Nonnegative-neck extension of the existing FiniteHFixedFrozenCoefficientRate proof.
The same finite-neck clock, original weight, full transverse width and frozen
physical data are retained. The tail argument only needs 0 ≤ T, so it includes
the original zero-neck member without replacing it by a positive neck.

 Transfer the literal finite-H closed-width feature limit to the
zero-displacement coefficient pair of the same original retained chart. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open JainFirst.Unconditional.ContinuationActualIndex
open JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis ContinuationEndJets ContinuationRemovable JainFirst.Pairwise
  Pairwise.NativeCylindricalSelectedComparison Pairwise.NativeRelativeContinuationMoving
  Pairwise.NativeSelectedContinuationSection FiniteHReadoutTransport

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Width" => Icc (0 : ℝ) 1
local notation "Scl" => Floer.closedStrip
local notation "tail" d:max => ite (d = true) (atTop : Filter ℝ) atBot

/-- The exact transverse within jet is in the closure of the range of the
already selected native background, not in a new coefficient window. -/
private theorem transverseJet_mem_closedRange_of_actualBackground
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℝ} [NeBot l] {ρ : ℝ → ℝ} (hρ : Tendsto ρ l (𝓝 0))
    (χ : Point → X) (a : ℝ → X)
    (ha : ContDiffOn ℝ ∞ (a ∘ Prod.snd) Scl)
    (hRate : RelativeWidthJetBound l ρ χ (a ∘ Prod.snd))
    (bg : Point →ᵇ (X × (Point →L[ℝ] X)))
    (hBgJet : ∀ z ∈ Scl, bg z = (χ z,fderivWithin ℝ χ Scl z))
    (t : ℝ) (ht : t ∈ Width) :
    (a t,fderivWithin ℝ (a ∘ Prod.snd) Scl (0,t)) ∈ closure (range bg) := by
  let β := (a t,fderivWithin ℝ (a ∘ Prod.snd) Scl (0,t))
  obtain ⟨_,B,_,hB⟩ := relativeWidthJetBound_to_transverseFeatureJet χ a ha hRate
  have hNorm : ∀ᶠ s in l, ‖bg (s,t)-β‖ ≤ B*ρ s :=
    hB.mono fun s hs ↦ by
      rw [hBgJet (s,t) ht]
      exact hs t ht
  have hUpper : Tendsto (fun s ↦ B*ρ s) l (𝓝 0) := by
    simpa only [mul_zero] using hρ.const_mul B
  have hLim : Tendsto (fun s ↦ bg (s,t)) l (𝓝 β) :=
    tendsto_iff_norm_sub_tendsto_zero.2 <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hNorm hUpper
  exact mem_closure_of_tendsto hLim (Eventually.of_forall fun s ↦ mem_range_self (s,t))

local notation "R²" => EuclideanSpace ℝ (Fin 2)
local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
  (sphereProductModel D))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "Feature" => Point × (ℝ × CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "Jet" => Feature × (Point →L[ℝ] Feature)
local notation "Endo" => Fibre →L[ℝ] Fibre

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

/-- Both selected finite-H rates transfer to the literal principal and
potential slots of the original state derivative at zero. Use the same
radius and closed background range; no change to the actual datum or
frame, and no extra frozen-domain or tail-rate assumption. -/
theorem finiteH_fixedFrozenCoefficientRate_of_originalSignedJets_nonnegative
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
    (forward : Bool) {T : ℝ} (hT : 0 ≤ T)
    (c : C(ChordInterval,ℝ)) (hc : ∀ s, c (stripParameter s) = continuationBoundedLength (T+1) s)
    (τ : C(Square,ℝ)) (hτ : ∀ q, τ q = (1 - (q.2 : ℝ)) * compactClock forward T q.1)
    {form : SmoothTwoForm I Target} {D₀ : ContinuationData form} (hω : form.IsNondegenerate)
    {lower upper : ChordInterval → Set Target} {input output : C(ChordInterval,Target)}
    (u : ContinuationStrip D₀ lower upper input output) {δ : ℝ}
    (hEnd : ContinuationStripFullEndJets u δ)
    (hIn : ∀ t : ChordInterval, input t = input chordStart)
    (hOut : ∀ t : ChordInterval, output t = output chordStart)
    (v : C(Square,Target))
    (hvRead : EqOn (stripMap v)
      (fun z ↦ (finiteNeckInverseGraph W forward T (stripMap u.map) z).2) Scl)
    (F : CobordismFixedBoundaryAmbientFrame incl v)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (C : CobordismFixedBoundaryCompactTube incl j₀ j₁ v F.matrix)
    {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : JainFirst.NativeInterface.V2.SpatialStripTube I (M := Target) δ planes)
    (normalize : Ambient → Target) {O : Set Ambient} (hO : IsOpen O)
    (hN : ContMDiffOn 𝓘(ℝ, Ambient) I ∞ normalize O)
    (tag : HilbertParameters) (bg : Point →ᵇ Jet) (U : Set Jet)
    (hBg : bg ∈ boundedCompositionDomain U) :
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
    let q := continuationPhysicalReadout W C.smoothReadout
    let χ := stripMap (clockedPhysicalFeature c τ (cobordismFixedBoundaryFeature incl v F.matrix))
    (∀ z ∈ Scl, bg z = (χ z,fderivWithin ℝ χ Scl z)) →
    U ×ˢ ball (0 : Fibre) S.radius ⊆ domain q O →
    let J := continuationSpatialAmbientStructure incl normalize D₀.complexStructure
    let V : (HilbertParameters × Point) × Ambient → Ambient := fun p ↦
      continuationSpatialAmbientHamiltonian (form := form) incl normalize
        D₀.hamiltonian (p.1.2,p.2)
    let N (z : Point) := nativeContinuationJetCoefficientPair q (Prod.fst : Feature → Point) J V
      (tag,(χ z,fderivWithin ℝ χ Scl z),(0 : Fibre))
    let M (d : Bool) := finiteH_frozenZeroCoefficientPair q J V tag forward d T v F
    ∃ rPos rNeg : ℝ, 0 < rPos ∧ 0 < rNeg ∧ δ < rPos ∧ δ < rNeg ∧
      ContinuationEndJetsAt u false input rPos ∧ ContinuationEndJetsAt u true output rNeg ∧
      ∀ d : Bool, let r := if d then rPos else rNeg
        let a := finiteH_frozenPhysicalFeature forward d T v F
        (∀ t ∈ Width, ((a t,fderivWithin ℝ (a ∘ Prod.snd) Scl (0,t)),(0 : Fibre)) ∈ domain q O) ∧
        ∃ B ≥ (0 : ℝ), ∀ᶠ s in tail d, ∀ t ∈ Width,
          ‖(N (s,t)).1-(M d t).1‖ + ‖(N (s,t)).2-(M d t).2‖ ≤ B*Real.exp (-r * |s|) := by
  intro v₀ v₁ vD T₀ T₁ Td hT₀ hT₁ hTd hMat q χ hBgJet hDomain J V N M
  have hq : ContDiff ℝ ∞ q := contDiff_continuationPhysicalReadout W C.readout_smooth
  have hJ : ContDiffOn ℝ ∞ J (univ ×ˢ O) :=
    contDiffOn_continuationSpatialAmbientStructure incl normalize D₀.complexStructure
      hO (incl).contMDiff hN
  have hV : ContDiffOn ℝ ∞ V (univ ×ˢ O) := by
    let read : (HilbertParameters × Point) × Ambient → Point × Ambient := fun p ↦ (p.1.2,p.2)
    have hr : ContDiff ℝ ∞ read := contDiff_fst.snd.prodMk contDiff_snd
    have hA : ContDiffOn ℝ ∞
        (continuationSpatialAmbientHamiltonian (form := form) incl normalize D₀.hamiltonian)
          (univ ×ˢ O) :=
      contDiffOn_continuationSpatialAmbientHamiltonian incl normalize
        hω (incl).contMDiff hN D₀.hamiltonian
    exact hA.comp hr.contDiffOn (fun _ hp ↦ ⟨mem_univ _,hp.2⟩)
  obtain ⟨rPos,rNeg,hPos,hNeg,hδPos,hδNeg,hJetsPos,hJetsNeg,_,hRates⟩ :=
    finiteH_fixedFeatureTailRate_of_originalSignedJets_nonnegative W forward hT c hc τ hτ u
      hEnd hIn hOut v hvRead F T₀ T₁ Td hT₀ hT₁ hTd hMat
  refine ⟨rPos,rNeg,hPos,hNeg,hδPos,hδNeg,hJetsPos,hJetsNeg,?_⟩
  intro d r a
  have hr : 0 < r := by
    cases d
    · exact hNeg
    · exact hPos
  let ρ := fun s : ℝ ↦ Real.exp (-r * |s|)
  let _ : (tail d).NeBot := by
    cases d
    · change (atBot : Filter ℝ).NeBot
      infer_instance
    · change (atTop : Filter ℝ).NeBot
      infer_instance
  have hρ : Tendsto ρ (tail d) (𝓝 0) :=
    cobordismFixedBoundary_exponentialMatrixRate_tendsto hr d
  have ha : ContDiffOn ℝ ∞ (a ∘ Prod.snd) Scl := (hRates d).2.1
  have hRate : RelativeWidthJetBound (tail d) ρ χ (a ∘ Prod.snd) := (hRates d).2.2
  have hβ (t : ℝ) (ht : t ∈ Width) :
      ((a t,fderivWithin ℝ (a ∘ Prod.snd) Scl (0,t)),(0 : Fibre)) ∈ domain q O := by
    have hClosed := transverseJet_mem_closedRange_of_actualBackground
      hρ χ a ha hRate bg hBgJet t ht
    exact hDomain ⟨hBg hClosed,mem_ball_self S.radius_pos⟩
  refine ⟨hβ,?_⟩
  have hVal (t : ℝ) (ht : t ∈ Width) :
      Injective (vertical q (a t,0)) ∧ q (a t,(0 : Fibre)) ∈ O :=
    hβ t ht
  exact nativeContinuationJetCoefficientPair_rate_of_transverseFeature
    q hq (Prod.fst : Feature → Point) contDiff_fst hO J V hJ hV tag χ a ha hVal hρ hRate

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_fixedFrozenCoefficientRate_of_originalSignedJets_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteH_fixedFrozenCoefficientRate_of_originalSignedJets_nonnegative

end JainFirst.Unconditional.ContinuationActualIndexAttachment
