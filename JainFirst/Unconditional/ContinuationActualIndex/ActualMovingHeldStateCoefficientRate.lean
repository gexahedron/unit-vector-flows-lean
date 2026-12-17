module
public import JainFirst.Unconditional.ContinuationActualIndex.ActualMovingHeldCoefficientInputs
public import JainFirst.Unconditional.ContinuationActualIndex.ActualHeldCoefficientFullWidthTail
import all JainFirst.Floer.StripDomain

/-! Closed-width coefficient rate for the original held moving (K) state,
in the given spatial tube at its unchanged weight. -/

@[expose] public noncomputable section

open Function Filter Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis NativeInterface.V2 JainFirst.Unconditional.ContinuationActualIndex
  JainFirst.Unconditional.ContinuationData JainFirst.Pairwise.NativeSelectedContinuationFredholm
  JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => ChordInterval × ChordInterval
local notation "face" d:max => ite (d = true) chordFinish chordStart
local notation "tail" d:max => ite (d = true) (atTop : Filter ℝ) atBot

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "i" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "X" => (Point × (ℝ × CobordismFixedBoundaryFeatures Fibre A))
local notation "Endo" => (Fibre →L[ℝ] Fibre)
local notation "mid" => stripTransportMidpoint

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

/-- The literal frozen pair in the signed physical end. Its coefficient
clock, transverse within jet and zero displacement agree with the pair
in the frozen native gauge cancellation. -/
def retainedMovingHeldFrozenNativePair
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward d : Bool)
    {form : SmoothTwoForm Model Target} {D₀ : ContinuationData form}
    {Pminus Pplus : StripData form} {O K : Set Target}
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (a₀ : HilbertParameters)
    (u : C(Square,Target))
    {j₀ : SmoothEmbedding I₀ Model ∞ N₀ Target} {j₁ : SmoothEmbedding I₁ Model ∞ N₁ Target}
    (F : CobordismFixedBoundaryAmbientFrame i (planarGaugePullbackCenter W forward u))
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ (planarGaugePullbackCenter W forward u) F.matrix)
    (normalize : A → Target) : ℝ → Endo × Endo :=
  let v := planarGaugePullbackCenter W forward u
  let q : X × Fibre → A := continuationPhysicalReadout W T.smoothReadout
  let b (t : ℝ) : X := ((if d then 2 else -2,t),
    ((1-t)*movingBoundaryClock forward (face d),
      (t,(i (v (face d,chordParameter t)),F.matrix (face d,mid)))))
  fun t ↦ nativeContinuationJetCoefficientPair q Prod.fst
    (continuationSpatialAmbientStructure i normalize D₀.complexStructure)
    (selectedContinuationAmbientHamiltonian i normalize family)
    (a₀,(b t,fderivWithin ℝ (b ∘ Prod.snd) closedStrip (0,t)),(0 : Fibre))

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]

/-- The stored principal and potential of the very same (C) approach
its exact frozen native pair on the whole width. No intermediate rate
theorem about a separately presented live coefficient pair is needed. -/
theorem retainedMovingHeldStateCoefficient_expRate
    {R : ℝ} (hR : 0 < R) (W : NativeCylindricalTestWindow hR) (forward d : Bool)
    {form : SmoothTwoForm Model Target} {D₀ : ContinuationData form}
    {Pminus Pplus : StripData form} {O K : Set Target}
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
    (hω : form.IsNondegenerate) (a₀ : HilbertParameters)
    (u : C(Square,Target)) (x : Target) (hFace : ∀ t, u (face d,t) = x)
    (hu : ContDiffOn ℝ ∞ (i ∘ stripMap u) closedStrip)
    {j₀ : SmoothEmbedding I₀ Model ∞ N₀ Target} {j₁ : SmoothEmbedding I₁ Model ∞ N₁ Target}
    (F : CobordismFixedBoundaryAmbientFrame i (planarGaugePullbackCenter W forward u))
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ (planarGaugePullbackCenter W forward u) F.matrix)
    (c : C(ChordInterval,ℝ)) (hc : ∀ s, c (stripParameter s) = continuationBoundedLength 1 s)
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube Model (M := Target) δ planes)
    {Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := Fibre) 4}
    {L : StripW1p δ planes 4 →L[ℝ] StripLp (E := Fibre) 4}
    (C : ContinuationSectionCoefficients (Z := Z) S family a₀ Ψ L)
    (normalize : A → Target) {U : Set A} (hU : IsOpen U)
    (hN : ContMDiffOn 𝓘(ℝ,A) Model ∞ normalize U)
    (hiU : MapsTo i univ U) (hleft : LeftInverse normalize i)
    {r : ℝ} (hr : 0 < r) {B : ℝ} (hB : 0 ≤ B)
    (hRate : ∀ᶠ s in tail d, ∀ t ∈ Width, ‖i (stripMap u (s,t))-i x‖ +
      ‖fderivWithin ℝ (i ∘ stripMap u) closedStrip (s,t)‖ ≤ B * Real.exp (-r * |s|))
    (hMatrix : CobordismFixedBoundaryMatrixProfile F.matrix d (fun s ↦ Real.exp (-r * |s|)))
    (hrT : S.radius ≤ T.radius)
    (hTube : ∀ a w, S.compactTube (a,w) =
      planarGaugeMotion W (taperedGaugeClock forward a) (T.tube (a,w))) :
    let P := retainedMovingHeldFrozenNativePair W forward d family a₀ u F T normalize
    ∃ M ≥ (0 : ℝ), ∀ᶠ s in tail d, ∀ t ∈ Width,
      ‖C.statePrincipal (s,t)-(P t).1‖ + ‖C.statePotential (s,t)-(P t).2‖ ≤ M * Real.exp (-r * |s|) := by
  let v := planarGaugePullbackCenter W forward u
  let χ : Point → X := stripMap (compactContinuationPhysicalFeature forward c
    (cobordismFixedBoundaryFeature i v F.matrix))
  let q : X × Fibre → A := continuationPhysicalReadout W T.smoothReadout
  let b (t : ℝ) : X := ((if d then 2 else -2,t),
    ((1-t)*movingBoundaryClock forward (face d),
      (t,(i (v (face d,chordParameter t)),F.matrix (face d,mid)))))
  let clock : X → Point := Prod.fst
  have hClockSmooth : ContDiff ℝ ∞ clock := contDiff_fst
  let ρ : ℝ → ℝ := fun s ↦ Real.exp (-r * |s|)
  have hρ : Tendsto ρ (tail d) (𝓝 0) :=
    cobordismFixedBoundary_exponentialMatrixRate_tendsto hr d
  have hInputs := retainedMovingHeldCoefficientPhysicalInputs hR W forward d u x hFace hu F T c hc
    S hiU hρ hB hRate hMatrix hrT hTube
  rcases hInputs with ⟨hq,hχ,hClock,hRead,hb,hDomain,hRel⟩
  have hRel' : RelativeWidthJetBound (tail d) ρ χ (b ∘ Prod.snd) := hRel
  have hResult := C.statePair_actualHeldFullWidthTail (E := Fibre)
    hω i normalize hU hN hiU hleft q hq clock hClockSmooth χ hχ hClock hRead
    b hb hDomain hρ hRel'
  unfold retainedMovingHeldFrozenNativePair
  exact hResult

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingHeldStateCoefficient_expRate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedMovingHeldStateCoefficient_expRate

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
