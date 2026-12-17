module

public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHFixedFeatureTailRate
public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHFixedCompactVerticalFrame
public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHFrozenPhysicalFrameShear
public import JainFirst.Unconditional.ContinuationActualIndex.ActualNativeFrozenPairCancellation
public import JainFirst.Unconditional.ContinuationActualIndex.SplicedShearDomain
public import JainFirst.Pairwise.NativeRelativeContinuationMovingRelative
import all JainFirst.Floer.StripDomain

/-! Cancellation on the two literal frozen features of a fixed finite round
trip. The absolute gauge has the same start clock at both signed ends; the
two full physical chord values, however, are kept separate. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndex

open Floer Floer.V4 Analysis ContinuationRemovable JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace Pairwise.NativeCylindricalSelectedComparison
  Pairwise.NativeRelativeContinuationMoving Pairwise.NativeSelectedContinuationSection
  FiniteHReadoutTransport JainFirst.Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 5600000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Width" => Icc (0 : ℝ) 1
local notation "Zcl" => Floer.closedStrip
local notation "face" d:max => ite (d = true) chordFinish chordStart

private theorem finiteH_actualCap_at_face (d : Bool) {T : ℝ} (hT : 0 ≤ T)
    (cClock : C(ChordInterval, ℝ))
    (hc : ∀ s, cClock (stripParameter s) = continuationBoundedLength (T+1) s) :
    cClock (face d) = if d then T+2 else -(T+2) := by
  have hCap : 0 ≤ T+1 := by linarith
  cases d
  · change cClock chordStart = -(T+2)
    have h₁ : Tendsto (fun s ↦ cClock (stripParameter s)) atBot (𝓝 (cClock chordStart)) :=
      (cClock.continuous.continuousAt (x := chordStart)).tendsto.comp stripParameter_tendsto_atBot
    have h₂ : Tendsto (fun _ : ℝ ↦ -(T+2)) atBot (𝓝 (-(T+2))) := tendsto_const_nhds
    exact tendsto_nhds_unique_of_eventuallyEq h₁ h₂ <|
      (eventually_le_atBot (-(T+2))).mono fun s hs ↦ calc
        _ = continuationBoundedLength (T+1) s := hc s
        _ = -((T+1)+1) := continuationBoundedLength_left_const hCap (by linarith)
        _ = _ := by ring
  · change cClock chordFinish = T+2
    have h₁ : Tendsto (fun s ↦ cClock (stripParameter s)) atTop (𝓝 (cClock chordFinish)) :=
      (cClock.continuous.continuousAt (x := chordFinish)).tendsto.comp stripParameter_tendsto_atTop
    have h₂ : Tendsto (fun _ : ℝ ↦ T+2) atTop (𝓝 (T+2)) := tendsto_const_nhds
    exact tendsto_nhds_unique_of_eventuallyEq h₁ h₂ <|
      (eventually_ge_atTop (T+2)).mono fun s hs ↦ calc
        _ = continuationBoundedLength (T+1) s := hc s
        _ = (T+1)+1 := continuationBoundedLength_right_const hCap (by linarith)
        _ = _ := by ring

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Feature" => Point × (ℝ × CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "mid" => stripTransportMidpoint
local notation "ωE" => (nativeLiftedCollarForm.prod (sphereProductForm D))

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

/-- The actual frozen pair of the same fixed finite neck cancels its
compensating vertical shear on both original signed ends. The supplied face
matrix and smooth frozen jet are the projections of the already retained
signed feature profile, not assumptions about the native coefficients. -/
theorem finiteH_frozenNativePair_cancels
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
    {A : StripData (ωE)} {O K : Set Target}
    (Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : HilbertParameters) {T : ℝ} (hT : 0 ≤ T)
    (c : HilbertParameters × HilbertParameters) (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    {lower upper : ChordInterval → Set Target} {input output : C(ChordInterval, Target)}
    (u : ContinuationStrip (translatedData Kplus Kminus bplus bminus T c) lower upper input output)
    (hIn : ∀ t, input t = input chordStart) (hOut : ∀ t, output t = output chordStart)
    (hω : (ωE).IsNondegenerate)
    (cClock : C(ChordInterval, ℝ))
    (hc : ∀ s, cClock (stripParameter s) = continuationBoundedLength (T+1) s)
    (τ : C(Square, ℝ))
    (hτ : ∀ a, τ a = (1 - (a.2 : ℝ)) * compactClock forward T a.1)
    (v : C(Square, Target))
    (hvRead : EqOn (stripMap v)
      (fun z ↦ (finiteNeckInverseGraph W forward T (stripMap u.map) z).2) Zcl)
    (F : CobordismFixedBoundaryAmbientFrame incl v) (hRot : MovingFrameRotationData v F)
    {j₀ : SmoothEmbedding I₀ I ∞ N₀ Target} {j₁ : SmoothEmbedding I₁ I ∞ N₁ Target}
    (C : CobordismFixedBoundaryCompactTube incl j₀ j₁ v F.matrix)
    (normalize : Ambient → Target) {Oa : Set Ambient} (hOa : IsOpen Oa)
    (hN : ContMDiffOn 𝓘(ℝ, Ambient) I ∞ normalize Oa)
    (hiOa : MapsTo incl univ Oa) (tag : HilbertParameters)
    (hMatFace : ∀ (d : Bool) (t : ChordInterval), F.matrix (face d,t) = F.matrix (face d,mid))
    (hFrozenSmooth : ∀ d, ContDiffOn ℝ ∞
      (finiteH_frozenPhysicalFeature forward d T v F ∘ Prod.snd) Zcl) :
    let D₀ := translatedData Kplus Kminus bplus bminus T c
    let q := continuationPhysicalReadout W C.smoothReadout
    let x (d : Bool) : Target := (if d then input else output) chordStart
    let κ (d : Bool) := compactClock forward T (face d)
    let gain (d : Bool) := κ d * selectedPlanarProfileDerivative W (planarGaugeMotion W (-κ d) (x d)).1.1
    let E₁ (d : Bool) (t : ℝ) := continuationIndexFibreShear (D := D) (t * gain d)
    let b (d : Bool) := finiteH_frozenPhysicalFeature forward d T v F
    let Ja := continuationSpatialAmbientStructure incl normalize D₀.complexStructure
    let H : (HilbertParameters × Point) × Ambient → Ambient := fun p ↦
      continuationSpatialAmbientHamiltonian (form := ωE) incl normalize D₀.hamiltonian (p.1.2,p.2)
    let P (d : Bool) (t : ℝ) := nativeContinuationJetCoefficientPair q (Prod.fst : Feature → Point) Ja H
      (tag, (b d t, fderivWithin ℝ (b d ∘ Prod.snd) Zcl (0,t)), (0 : Fibre))
    ∀ d, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ w : Fibre,
      (P d t).1 (fderiv ℝ (E₁ d) t 1 w) + (P d t).2 (E₁ d t w) = 0 := by
  dsimp only
  let D₀ := translatedData Kplus Kminus bplus bminus T c
  let q := continuationPhysicalReadout W C.smoothReadout
  let f := clockedPhysicalFeature cClock τ (cobordismFixedBoundaryFeature incl v F.matrix)
  let x (d : Bool) : Target := (if d then input else output) chordStart
  let κ (d : Bool) := compactClock forward T (face d)
  let gain (d : Bool) := κ d * selectedPlanarProfileDerivative W (planarGaugeMotion W (-κ d) (x d)).1.1
  let E₁ (d : Bool) (t : ℝ) := continuationIndexFibreShear (D := D) (t * gain d)
  let b (d : Bool) := finiteH_frozenPhysicalFeature forward d T v F
  let clock : Feature → Point := Prod.fst
  let Ja := continuationSpatialAmbientStructure incl normalize D₀.complexStructure
  let H₀ := continuationSpatialAmbientHamiltonian (form := ωE) incl normalize D₀.hamiltonian
  let H : (HilbertParameters × Point) × Ambient → Ambient := fun p ↦ H₀ (p.1.2,p.2)
  let Er (a : Square) : Fibre ≃L[ℝ] TangentSpace I (u.map a) :=
    ((F.frame a).trans ((planarGaugeDiffeomorph (D := D) W (τ a)).mfderivToContinuousLinearEquiv
      (by simp) (v a)) : Fibre ≃L[ℝ] Fibre)
  obtain ⟨hAt, hVert, _⟩ := finiteH_fixedCompactVerticalFrame W forward T cClock τ hτ
    u.map v hvRead F hRot C hω
  have hq : ContDiff ℝ ∞ q := contDiff_continuationPhysicalReadout W C.readout_smooth
  have hCl : ContDiff ℝ ∞ clock := contDiff_fst
  have hJa : ContDiffOn ℝ ∞ Ja (univ ×ˢ Oa) :=
    contDiffOn_continuationSpatialAmbientStructure incl normalize D₀.complexStructure
      hOa (incl).contMDiff hN
  have hH : ContDiffOn ℝ ∞ H (univ ×ˢ Oa) := by
    let read : (HilbertParameters × Point) × Ambient → Point × Ambient := fun p ↦ (p.1.2,p.2)
    have hr : ContDiff ℝ ∞ read := contDiff_fst.snd.prodMk contDiff_snd
    have hH₀ : ContDiffOn ℝ ∞ H₀ (univ ×ˢ Oa) :=
      contDiffOn_continuationSpatialAmbientHamiltonian incl normalize
        hω (incl).contMDiff hN D₀.hamiltonian
    exact hH₀.comp hr.contDiffOn (fun _ h ↦ ⟨mem_univ _, h.2⟩)
  have hEnd (d : Bool) (t : ChordInterval) :
      u.map (face d,t) = u.map (face d,chordStart) := by
    cases d
    · exact (u.atOutput t).trans ((hOut t).trans (u.atOutput chordStart).symm)
    · exact (u.atInput t).trans ((hIn t).trans (u.atInput chordStart).symm)
  have hCompAll := finiteH_frozenPhysicalFrame_comp_shear W forward T τ hτ u.map v hvRead F hRot hEnd
  intro d
  have hFace (t : ChordInterval) : u.map (face d,t) = x d := by
    cases d
    · exact (u.atOutput t).trans (hOut t)
    · exact (u.atInput t).trans (hIn t)
  let gain₀ := κ d *
    selectedPlanarProfileDerivative W
      (planarGaugeMotion W (-κ d) (u.map (face d,chordStart))).1.1
  have hGain₀ : gain₀ = gain d :=
    congrArg (fun y : Target ↦ κ d * selectedPlanarProfileDerivative W
      (planarGaugeMotion W (-κ d) y).1.1) (hFace chordStart)
  have hComp (p : ChordInterval) (w : Fibre) :
      (Er (face d,p) (E₁ d (p : ℝ) w) : Fibre) = Er (face d,chordStart) w := by
    have hh := hCompAll d p w
    change (Er (face d,p) (continuationIndexFibreShear ((p : ℝ) * gain₀) w) : Fibre) =
      Er (face d,chordStart) w at hh
    rw [hGain₀] at hh
    exact hh
  have hbEq (t : ℝ) (ht : t ∈ Width) : b d t = f (face d,chordParameter t) := by
    have ht' : (chordParameter t : ℝ) = t :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
    change ((if d then T+2 else -(T+2),t),
      ((1-t)*κ d,(t,(incl (v (face d,chordParameter t)),F.matrix (face d,mid))))) =
      ((cClock (face d),(chordParameter t : ℝ)),
        (τ (face d,chordParameter t),((chordParameter t : ℝ),
          (incl (v (face d,chordParameter t)),F.matrix (face d,chordParameter t)))))
    have hτ' : τ (face d,chordParameter t) = (1-t) * κ d := by
      calc
        _ = (1 - (chordParameter t : ℝ)) * κ d := hτ (face d,chordParameter t)
        _ = _ := congrArg (fun t' : ℝ ↦ (1-t') * κ d) ht'
    rw [finiteH_actualCap_at_face d hT cClock hc, hτ', ht',
      hMatFace d (chordParameter t)]
  have hCentre (t : ℝ) (ht : t ∈ Width) : q (b d t,(0 : Fibre)) = incl (x d) := by
    rw [hbEq t ht]
    exact (hAt (face d,chordParameter t)).trans (congrArg (incl : Target → Ambient) (hFace _))
  have hf (t : ℝ) (ht : t ∈ Width) (w : Fibre) :
      vertical q (b d t,(0 : Fibre)) w =
        mfderiv I 𝓘(ℝ, Ambient) incl (x d) (Er (face d,chordParameter t) w) := by
    rw [hbEq t ht]
    exact (hVert (face d,chordParameter t) w).trans
      (congrArg (fun y : Target ↦ mfderiv I 𝓘(ℝ, Ambient) incl y (Er (face d,chordParameter t) w))
        (hFace _))
  have hI (t : ℝ) (ht : t ∈ Width) : Injective (vertical q (b d t,(0 : Fibre))) := by
    intro a b hab
    rw [hf t ht a, hf t ht b] at hab
    exact (Er (face d,chordParameter t)).injective
      ((incl).isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) (x d) hab)
  let C₀ : Fibre →L[ℝ] Ambient := (mfderiv I 𝓘(ℝ, Ambient) incl (x d)).comp
    (Er (face d,chordStart)).toContinuousLinearMap
  have hFrame (t : ℝ) (ht : t ∈ Width) (w : Fibre) :
      vertical q (b d t,0) (E₁ d t w) = C₀ w := by
    have hp : (chordParameter t : ℝ) = t :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
    have hv := hComp (chordParameter t) w
    rw [hp] at hv
    exact (hf t ht (E₁ d t w)).trans (congrArg (mfderiv I 𝓘(ℝ, Ambient) incl (x d)) hv)
  have hHZ (t : ℝ) (_ht : t ∈ Width) (y : Ambient) : H ((tag,clock (b d t)),y) = 0 := by
    let s := if d then T+2 else -(T+2)
    have hs : s ∈ Iic (-T) ∪ Ici (T+1) := by
      cases d
      · exact Or.inl (show -(T+2) ≤ -T by linarith)
      · exact Or.inr (show T+1 ≤ T+2 by linarith)
    have hz (k : Target) : D₀.hamiltonian (clock (b d t),k) = 0 :=
      ((translatedData_exact_tails Kplus Kminus bplus bminus hT c).hamiltonian s hs t k).trans (hZero t k)
    change mfderiv I 𝓘(ℝ, Ambient) incl (normalize y) ((ωE).hamiltonianVectorField
      (fun k ↦ D₀.hamiltonian (clock (b d t),k)) (normalize y)) = 0
    rw [show (fun k ↦ D₀.hamiltonian (clock (b d t),k)) = fun _ ↦ (0 : ℝ) from funext hz,
      SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, map_zero]
  have hE : ContDiff ℝ ∞ (E₁ d) := (contDiff_continuationIndexFibreShear (D := D)).comp
    (contDiff_id.mul contDiff_const)
  exact nativeContinuationJetCoefficientPair_zeroHFrozenGauge_cancels
    q hq clock hCl hOa Ja H hJa hH tag (b d) (hFrozenSmooth d) (E₁ d) hE
    C₀ (incl (x d)) (hiOa (mem_univ _)) hI hCentre hHZ hFrame

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.finiteH_frozenNativePair_cancels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteH_frozenNativePair_cancels

end JainFirst.Unconditional.ContinuationActualIndex
