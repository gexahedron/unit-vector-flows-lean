module

public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHFixedTraceAndCoefficientRate
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.NonnegativeProjectors
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.NonnegativeCoefficients

public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHTraceProjectorRate
public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHFixedFrozenCoefficientRate

/-! Nonnegative-neck extension of the existing FiniteHFixedTraceAndCoefficientRate proof.
The same finite-neck clock, original weight, full transverse width and frozen
physical data are retained. The tail argument only needs 0 ≤ T, so it includes
the original zero-neck member without replacing it by a positive neck.

 Synchronize the exact held trace-projection and native coefficient rates
of one finite-H chart. The Sobolev weight and both end chords are fixed. -/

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
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Width" => Icc (0 : ℝ) 1
local notation "Scl" => Floer.closedStrip
local notation "tail" d:max => ite (d = true) (atTop : Filter ℝ) atBot
local notation "face" d:max => ite (d = true) chordFinish chordStart

private theorem finiteH_weaken_signed_decay {r r₀ : ℝ} (h : r ≤ r₀) (s : ℝ) :
    Real.exp (-r₀ * |s|) ≤ Real.exp (-r * |s|) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (abs_nonneg s))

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
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- The same native Fredholm inputs have one common admissible decay
exponent, with the original trace planes and original frozen principal and
potential. The only principal identification is the actual compact
closed-strip readback; no independent exponent, gap or endpoint is chosen. -/
theorem finiteH_fixedTraceAndCoefficientRate_of_originalSignedJets_nonnegative
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
    (forward : Bool) {T : ℝ} (hT : 0 ≤ T)
    (c : C(ChordInterval,ℝ)) (hc : ∀ s, c (stripParameter s) = continuationBoundedLength (T+1) s)
    (τ : C(Square,ℝ)) (hτ : ∀ q, τ q = (1 - (q.2 : ℝ)) * compactClock forward T q.1)
    {form : SmoothTwoForm I Target} {D₀ : ContinuationData form} (hω : form.IsNondegenerate)
    {lower upper : ChordInterval → Set Target} {input output : C(ChordInterval,Target)}
    (u : ContinuationStrip D₀ lower upper input output) {δ : ℝ}
    (hδ : 0 ≤ δ) (hEnd : ContinuationStripFullEndJets u δ)
    (hIn : ∀ t : ChordInterval, input t = input chordStart)
    (hOut : ∀ t : ChordInterval, output t = output chordStart)
    (v : C(Square,Target))
    (hvRead : EqOn (stripMap v)
      (fun z ↦ (finiteNeckInverseGraph W forward T (stripMap u.map) z).2) Scl)
    (F : CobordismFixedBoundaryAmbientFrame incl v)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (hv₀ : ∀ s, v (s,chordStart) ∈ range j₀)
    (hv₁ : ∀ s, v (s,chordFinish) ∈ range j₁)
    (C : CobordismFixedBoundaryCompactTube incl j₀ j₁ v F.matrix)
    {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : JainFirst.NativeInterface.V2.SpatialStripTube I (M := Target) δ planes)
    (hPlanes : planes = cobordismFixedBoundaryTracePlanes j₀ j₁ v F.frame hv₀ hv₁)
    (normalize : Ambient → Target) {O : Set Ambient} (hO : IsOpen O)
    (hN : ContMDiffOn 𝓘(ℝ, Ambient) I ∞ normalize O)
    (tag : HilbertParameters) (bg : Point →ᵇ Jet) (U : Set Jet)
    (hBg : bg ∈ boundedCompositionDomain U) (Jp : Point → Endo) :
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
    EqOn (fun z ↦ (N z).1) Jp Scl →
    let M (d : Bool) := finiteH_frozenZeroCoefficientPair q J V tag forward d T v F
    let Q (d b : Bool) : Submodule ℝ Fibre :=
      if b = true then
        (mfderiv I₁ I j₁ (hv₁ (face d)).choose).range.comap
          (F.frame (face d,chordFinish)).toContinuousLinearMap.toLinearMap
      else
        (mfderiv I₀ I j₀ (hv₀ (face d)).choose).range.comap
          (F.frame (face d,chordStart)).toContinuousLinearMap.toLinearMap
    ∃ rXP rXN rCP rCN : ℝ,
      (0 < rXP ∧ δ < rXP ∧ ContinuationEndJetsAt u false input rXP) ∧
      (0 < rXN ∧ δ < rXN ∧ ContinuationEndJetsAt u true output rXN) ∧
      (0 < rCP ∧ δ < rCP ∧ ContinuationEndJetsAt u false input rCP) ∧
      (0 < rCN ∧ δ < rCN ∧ ContinuationEndJetsAt u true output rCN) ∧
      ∃ (X : Bool → ℝ → Endo) (XE : Bool → Bool → Endo),
        (∀ b, ContDiff ℝ ∞ (X b)) ∧ (∀ b s, (X b s).range = planes b s) ∧
        (∀ d b, (XE d b).range = Q d b) ∧
        (∀ b s w, X b s (X b s w) = X b s w) ∧
        (∀ d b w, XE d b (XE d b w) = XE d b w) ∧
        let r := min (min rXP rXN) (min rCP rCN)
        0 ≤ δ ∧ 0 < r ∧ δ < r ∧
        (∀ d b, ∃ K > (0 : ℝ), ∀ᶠ s in tail d,
          ‖X b s-XE d b‖ + ‖deriv (X b) s‖ ≤ K*Real.exp (-r * |s|)) ∧
        ∀ d : Bool,
          let a := finiteH_frozenPhysicalFeature forward d T v F
          (∀ t ∈ Width, ((a t,fderivWithin ℝ (a ∘ Prod.snd) Scl (0,t)),(0 : Fibre)) ∈ domain q O) ∧
          ∃ K ≥ (0 : ℝ), ∀ᶠ s in tail d, ∀ t ∈ Width,
            ‖Jp (s,t)-(M d t).1‖ + ‖(N (s,t)).2-(M d t).2‖ ≤ K*Real.exp (-r * |s|) := by
  intro v₀ v₁ vD T₀ T₁ Td hT₀ hT₁ hTd hMat q χ hBgJet hDomain Ja V N hPrincipal M Q
  obtain ⟨rXP,rXN,hXP,hXN,hδXP,hδXN,hInX,hOutX,X,XE,hXs,hP,hQ,hXi,hXEi,hXRate⟩ :=
    finiteH_traceProjectorRate_of_originalSignedJets_nonnegative W forward hT c hc τ hτ u
      hEnd hIn hOut v hvRead F j₀ j₁ hv₀ hv₁ planes hPlanes T₀ T₁ Td hT₀ hT₁ hTd hMat
  obtain ⟨rCP,rCN,hCP,hCN,hδCP,hδCN,hInC,hOutC,hCoeffs⟩ :=
    finiteH_fixedFrozenCoefficientRate_of_originalSignedJets_nonnegative W forward hT c hc τ hτ hω u
      hEnd hIn hOut v hvRead F j₀ j₁ C S normalize hO hN tag bg U hBg
      T₀ T₁ Td hT₀ hT₁ hTd hMat hBgJet hDomain
  let r := min (min rXP rXN) (min rCP rCN)
  have hrX : r ≤ min rXP rXN := min_le_left _ _
  have hrC : r ≤ min rCP rCN := min_le_right _ _
  have hpos : 0 < r := lt_min (lt_min hXP hXN) (lt_min hCP hCN)
  have hAdmissible : δ < r := lt_min (lt_min hδXP hδXN) (lt_min hδCP hδCN)
  refine ⟨rXP,rXN,rCP,rCN,⟨hXP,hδXP,hInX⟩,⟨hXN,hδXN,hOutX⟩,⟨hCP,hδCP,hInC⟩,
    ⟨hCN,hδCN,hOutC⟩,X,XE,hXs,hP,hQ,hXi,hXEi,hδ,hpos,hAdmissible,?_,?_⟩
  · intro d b
    obtain ⟨K,hK,hRate⟩ := hXRate d b
    exact ⟨K,hK,hRate.mono fun s hs ↦
      hs.trans (mul_le_mul_of_nonneg_left (finiteH_weaken_signed_decay hrX s) hK.le)⟩
  · intro d a
    refine ⟨(hCoeffs d).1,?_⟩
    obtain ⟨K,hK,hRate⟩ := (hCoeffs d).2
    have hr : r ≤ (if d then rCP else rCN) := hrC.trans (by
      cases d
      · exact min_le_right rCP rCN
      · exact min_le_left rCP rCN)
    refine ⟨K,hK,hRate.mono ?_⟩
    intro s hs t ht
    have hz : (s,t) ∈ Scl := ht
    rw [← hPrincipal hz]
    exact (hs t ht).trans (mul_le_mul_of_nonneg_left (finiteH_weaken_signed_decay hr s) hK)

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.finiteH_fixedTraceAndCoefficientRate_of_originalSignedJets_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteH_fixedTraceAndCoefficientRate_of_originalSignedJets_nonnegative

end JainFirst.Unconditional.ContinuationActualIndexAttachment
