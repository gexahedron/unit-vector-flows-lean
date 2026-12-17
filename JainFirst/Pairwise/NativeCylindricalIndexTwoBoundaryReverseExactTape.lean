module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReverseExactTapeLocal
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReversePhase
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReverseZero

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Adopt the reverse-recovered regional phase-zero strip in the
literal same forward tape. The Supply witness is indexed by the
original neck and is an equality with its chosen physical tube; it
does not merely assert that some forward family exists there. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices PhaseObservations
open JainFirst.StripGluing
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 130000

local instance reverseExactTapeSequenceFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => ((volume.restrict openStrip : Measure Point))

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ} {PL PR : Bool → ℝ → Submodule ℝ E}
  {L₀ L₁ : Set M} {input middle output : HamiltonianChord A L₀ L₁}
  (u : Strip A middle output) (v : Strip A input middle)

variable
  {Fr₀ : CobordismFixedBoundaryAmbientFrame i (Strip.map (I := I) (D := A) u)} {Fr₁ : CobordismFixedBoundaryAmbientFrame i (Strip.map (I := I) (D := A) v)}
  {T₀ : CobordismFixedBoundaryCompactTube i j₀ j₁ (Strip.map (I := I) (D := A) u) Fr₀.matrix}
  {T₁ : CobordismFixedBoundaryCompactTube i j₀ j₁ (Strip.map (I := I) (D := A) v) Fr₁.matrix}
  (C₀ : CobordismFixedBoundarySpatialSectionData A T₀ δ PL)
  (C₁ : CobordismFixedBoundarySpatialSectionData A T₁ δ PR)
  (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞) (eL eR : E ≃L[ℝ] E)
  (B : Bool → Submodule ℝ E)

local notation "S" => (C₀.S)
local notation "T" => (C₁.S)
local notation "a" => (cobordismFixedBoundaryFeature i (Strip.map (I := I) (D := A) u) Fr₀.matrix)
local notation "b" => (cobordismFixedBoundaryFeature i (Strip.map (I := I) (D := A) v) Fr₁.matrix)
local notation "left" => (cobordismFixedBoundary_physicalFeatures i (Strip.map (I := I) (D := A) u) Fr₀.matrix)
local notation "right" => (cobordismFixedBoundary_physicalFeatures i (Strip.map (I := I) (D := A) v) Fr₁.matrix)
local notation "Feat" => (CobordismFixedBoundaryFeatures E W)
local notation "PairFeature" => (Feat × Feat × ℝ)
local notation "TimedJet" => (ℝ × (PairFeature × (Point →L[ℝ] PairFeature)))
local notation "P" ℓ:max => (DirectSplice.tracePlanes ψ S T eL eR B ℓ)
local notation "Φ" ℓ:max => (DirectSplice.coordinate ψ S T eL eR ℓ)
local notation "Γ" ℓ:max => (DirectSplice.movingFrame ψ S T eL eR ℓ)
local notation "Dom" ℓ:max => (StripW1p δ (P ℓ) 4)
local notation "Target" => (StripLp (E := E) 4)
local notation "ClosedBuffer" => (Set.prod (Icc (-2 : ℝ) 2) (Icc (0 : ℝ) 1))
local notation "Middle" => (Set.prod (Ioo (-2 : ℝ) 2) (Icc (0 : ℝ) 1))
local notation "Window" => (Set.prod (Icc (-1 : ℝ) 1) (Ioo (0 : ℝ) 1))

local notation "Jet" => (E × E × E)
local notation "Symbol" => (Lp (Jet →L[ℝ] E) ∞ ν)
local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)
local notation "Whole" => ((ℝ × ℝ) × Jets × TimedJet × Jets)
local notation "Jc" => (cobordismFixedBoundary_endComplex A ψ)



local notation "TubeOf" ℓ:max => (SpatialStripTube I (M := M) δ (P ℓ))
local notation "TubeMap" ℓ:max => (DirectSplice.tube ψ S T eL eR ℓ)

/-- An actual reverse re-centering is identified with the SAME original
forward selected g, using its literal offset equation and exact Sq
phase kernel. No membership in a newly chosen existential forward
family, and no small weighted norm of the incoming strip, is assumed. -/
theorem exists_reverse_adopts_exact_selectedTape
    (KL KR : InteriorPhaseTest E)
    (hKL : (∫ z, KL.cutoff z * KL.covector (cobordismFixedBoundary_longitudinalField (I := I) (Strip.map (I := I) (D := A) u) Fr₀.frame z) ∂ν) = 1)
    (hKR : (∫ z, KR.cutoff z * KR.covector (cobordismFixedBoundary_longitudinalField (I := I) (Strip.map (I := I) (D := A) v) Fr₁.frame z) ∂ν) = 1)
    (hδ : 0 ≤ δ) {F₀ F₁ : Feat × E → E} {ρ rad Mnorm Kvalue : ℝ}
    (hρ : 0 < ρ) (hM : 0 ≤ Mnorm) (hK : 0 ≤ Kvalue) (L : ℝ)
    (m : ℝ → Point →ᵇ TimedJet) (off : ℝ → Target) (M₀ : ℝ → Symbol)
    (U : ∀ l : Ioi L, TubeOf l.val)
    (E₀ : ∀ l : Ioi L, Dom l.val → Target) (D : ∀ l : Ioi L, Dom l.val →L[ℝ] Target)
    (Sq : ∀ l : Ioi L, Target →L[ℝ] Dom l.val)
    (x : ∀ l : Ioi L, Dom l.val) (g : Ioi L → Strip A input output)
    (hPack : ∀ l : Ioi L, RetainedNeckEquationAt C₀ C₁ ψ eL eR B F₀ F₁ l.val ρ
      (U l) (m l.val) (off l.val) (E₀ l) (D l) (M₀ l.val))
    (hMap : ∀ l : Ioi L, (g l).map = (U l).map (x l))
    (hSq : ∀ l : Ioi L, (D l).comp (Sq l) = ContinuousLinearMap.id ℝ Target)
    (hRange : ∀ l : Ioi L, (Sq l).range =
      (cylindricalPhysicalPhase (planes := P l.val) KL KR hδ l.val eL eR).ker)
    (hBound : ∀ l : Ioi L, ‖Sq l‖ ≤ Mnorm)
    (hRem : ∀ (l : Ioi L) (y : Dom l.val), y ∈ (U l).region → ‖(U l).fullBoundedValue y‖ < ρ/2 →
      ‖remainder (E₀ l) (D l) y‖ ≤ (2*Kvalue)*‖(U l).fullBoundedValue y‖*‖y‖)
    (hDefect : ∀ l : Ioi L, 2*Mnorm*‖off l.val‖ ≤ rad)
    (hUnique : ∀ (l : Ioi L) (y : Dom l.val), y ∈ closedBall (0 : Dom l.val) rad →
      cylindricalPhysicalPhase (planes := P l.val) KL KR hδ l.val eL eR y = 0 →
        E₀ l y = 0 → y = x l)
    (hPhysicalCoef : ∀ l : Ioi L, ∀ z ∈ openStrip, ∀ q ∈ ball (0 : E) (U l).radius,
      let β := stitchedCoefficientBackground (X := Jets) (Z := TimedJet) (Y := Jets) (shiftedCoefficientBackground (X := Jets) C₀.background l.val)
        (m l.val) (shiftedCoefficientBackground (X := Jets) C₁.background (-l.val))
      stitchedCoefficient (exteriorPrincipal eL C₀.principal)
        (TimedCoefficients.principal (compactChordSplice F₀ F₁ eL eR) Jc)
        (exteriorPrincipal eR C₁.principal) (β z,q) = (U l).pairPrincipalInFrame A z q ∧
      stitchedCoefficient (exteriorZeroth eL C₀.zerothResidual)
        (TimedCoefficients.zeroth (compactChordSplice F₀ F₁ eL eR) Jc)
        (exteriorZeroth eR C₁.zerothResidual) (β z,q) = (U l).pairZerothResidualInFrame A z q)
    (hSmooth : ∀ (l : Ioi L) (y : Dom l.val) (w : Strip A input output), y ∈ (U l).region →
      (U l).map y = w.map → ContDiffOn ℝ ∞ ((U l).fullBoundedValue y : Point → E) closedStrip)
    (hRef : ∀ ε > (0 : ℝ), ∀ᶠ l in atTop, ∀ s : ℝ, |s| ≤ 2 → ∀ t : ChordInterval,
      dist ((TubeMap l) ((s,t.val),0)) (middle.val t) < ε)
    (hReader : ∀ rad > (0:ℝ), rad < ρ → ∃ ε > (0:ℝ), ∀ᶠ l in atTop,
      ∀ (U' : TubeOf l), U'.radius = ρ → U'.tube = TubeMap l →
        ∀ w' : Strip A input output,
        (∀ s ≤ -1, ∀ t : ChordInterval, dist (w'.slice s t) (u.slice (s+l) t) < ε) →
        (∀ s ≥ 1, ∀ t : ChordInterval, dist (w'.slice s t) (v.slice (s-l) t) < ε) →
        (∀ s : ℝ, |s| ≤ 2 → ∀ t : ChordInterval,
          dist (w'.slice s t) (middle.val t) < ε ∧ dist ((TubeMap l) ((s,t.val),0)) (middle.val t) < ε) →
        ∃ x : Dom l, x ∈ U'.region ∧ U'.map x = w'.map ∧
          ∀ z ∈ closedStrip, ‖U'.fullBoundedValue x z‖ ≤ rad)
    (w : ℕ → Strip A input output) (cL cR : ℕ → ℝ)
    (hClose : reverseTwoProfilePhysicalSupClose w u v cL cR) :
    ∃ (l : ℕ → Ioi L) (c : ℕ → ℝ), Tendsto (fun n ↦ (l n).val) atTop atTop ∧
      ∀ᶠ n in atTop, ((w n).longitudinalShift (c n)).map = (g (l n)).map := by
  have normalize (K : InteriorPhaseTest E) (ξ : Point → E)
      (h : (∫ z, K.cutoff z * K.covector (ξ z) ∂ν) = 1) :
      (∫ z, K.cutoff z * K.covector (ξ z)) = 1 := by
    rw [← h]
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz ↦ by
      have hh := fun hmem : z ∈ tsupport K.cutoff ↦ hz (K.interior hmem)
      rw [image_eq_zero_of_notMem_tsupport hh,zero_mul])
  let cap := min (ρ/4) (1/(4*Mnorm*Kvalue+1))
  have hCap : 0 < cap := lt_min (by positivity) (by positivity)
  have hHalf : cap < ρ/2 := (min_le_left _ _).trans_lt (by linarith)
  have hSmall : 4*Mnorm*Kvalue*cap ≤ 1 := by
    have hpos : 0 < 4*Mnorm*Kvalue+1 := by positivity
    calc
      _ ≤ (4*Mnorm*Kvalue)*(1/(4*Mnorm*Kvalue+1)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = (4*Mnorm*Kvalue)/(4*Mnorm*Kvalue+1) := by ring
      _ ≤ 1 := (div_le_iff₀ hpos).2 (by linarith)
  let Supply (l : ℝ) (U' : TubeOf l) : Prop :=
    ∃ (hl : L < l), ∀ (w' : Strip A input output) (y : Dom l), y ∈ U'.region →
      U'.map y = w'.map →
      cylindricalPhysicalPhase (planes := P l) KL KR hδ l eL eR y = 0 →
      ‖U'.fullBoundedValue y‖ ≤ cap → w'.map = (g ⟨l,hl⟩).map
  have hSup : ∀ᶠ l in atTop, ∃ U' : TubeOf l, Supply l U' ∧ U'.radius = ρ ∧ U'.tube = TubeMap l := by
    filter_upwards [eventually_gt_atTop L] with l hl
    let ℓ : Ioi L := ⟨l,hl⟩
    refine ⟨U ℓ,⟨hl,?_⟩,(hPack ℓ).1,(hPack ℓ).2.1⟩
    intro w' y hy hyMap hyPhase hyVal
    exact reverse_fixedTape_map_eq C₀ C₁ ψ eL eR B ℓ.val KL KR hδ hM hK hHalf hSmall
      (m ℓ.val) (off ℓ.val) (M₀ ℓ.val) (U ℓ) (E₀ ℓ) (D ℓ) (Sq ℓ) (x ℓ) (g ℓ) w'
      (hPack ℓ) (hMap ℓ) (hSq ℓ) (hRange ℓ) (hBound ℓ) (hRem ℓ) (hDefect ℓ) (hUnique ℓ)
      (hPhysicalCoef ℓ) y hy hyMap hyPhase hyVal (hSmooth ℓ y w' hy hyMap)
  obtain ⟨aL,aR,haL,haR,hRet⟩ := exists_reverseCentered_regionalState_for_sameFamily
    ψ S T eL eR B C₀.compactTube_eq C₁.compactTube_eq KL KR
    (normalize KL _ hKL) (normalize KR _ hKR) hδ hρ cap hCap Supply hSup hRef hReader w cL cR hClose
  let c (n : ℕ) := (cL n+cR n)/2 + (aL n+aR n)/2
  let lg (n : ℕ) := (cR n-cL n)/2 + (aR n-aL n)/2
  have hLong : Tendsto lg atTop atTop :=
    (reversePhase_recentered_physicalWindows hClose rfl aL aR haL haR).1
  let lBase : Ioi L := ⟨L+1,lt_add_of_pos_right _ one_pos⟩
  let l (n : ℕ) := if h : L < lg n then (⟨lg n,h⟩ : Ioi L) else lBase
  have hl : Tendsto (fun n ↦ (l n).val) atTop atTop := by
    refine hLong.congr' ?_
    filter_upwards [hLong.eventually_gt_atTop L] with n hn
    simp only [l,dite_eq_left hn]
  refine ⟨l,c,hl,?_⟩
  filter_upwards [hRet,hLong.eventually_gt_atTop L] with n hn hnL
  change ∃ (U' : TubeOf (lg n)) (y : Dom (lg n)), Supply (lg n) U' ∧
    y ∈ U'.region ∧ U'.map y = ((w n).longitudinalShift (c n)).map ∧
    cylindricalPhysicalPhase (planes := P (lg n)) KL KR hδ (lg n) eL eR y = 0 ∧
    ‖U'.fullBoundedValue y‖ ≤ cap at hn
  obtain ⟨U',y,hTaken,hy,hyMap,hyPhase,hyVal⟩ := hn
  obtain ⟨hℓ,hAdopt⟩ := hTaken
  have hSame := hAdopt ((w n).longitudinalShift (c n)) y hy hyMap hyPhase hyVal
  simpa only [l,dite_eq_left hnL] using hSame

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly



/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_reverse_adopts_exact_selectedTape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_reverse_adopts_exact_selectedTape
