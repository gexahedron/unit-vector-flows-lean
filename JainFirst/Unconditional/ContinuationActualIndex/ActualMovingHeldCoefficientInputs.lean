module
public import JainFirst.Unconditional.ContinuationActualIndex.ActualMovingPhysicalFeatureTail
public import JainFirst.Unconditional.ContinuationActualIndex.ActualMovingFrozenFeatureDomain
import all JainFirst.Floer.StripDomain

/-! The actual original held state pair approaches the same exact full
transverse feature of the chosen physical K chart. -/

@[expose] public noncomputable section

open Function Filter Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 NativeInterface.V2 JainFirst.Unconditional.ContinuationActualIndex
  JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2250000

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

/-- The exact same retained T/S state has the required finite live and
frozen native coefficient inputs. All off-shell readbacks are literal. -/
theorem retainedMovingHeldCoefficientPhysicalInputs
    {R : ℝ} (hR : 0 < R) (W : NativeCylindricalTestWindow hR) (forward d : Bool)
    (u : C(Square,Target)) (x : Target) (hFace : ∀ t, u (face d,t) = x)
    (hu : ContDiffOn ℝ ∞ (i ∘ stripMap u) closedStrip)
    {j₀ : SmoothEmbedding I₀ Model ∞ N₀ Target} {j₁ : SmoothEmbedding I₁ Model ∞ N₁ Target}
    (F : CobordismFixedBoundaryAmbientFrame i (planarGaugePullbackCenter W forward u))
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ (planarGaugePullbackCenter W forward u) F.matrix)
    (c : C(ChordInterval,ℝ)) (hc : ∀ s, c (stripParameter s) = continuationBoundedLength 1 s)
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube Model (M := Target) δ planes)
    {U : Set A} (hiU : MapsTo i univ U)
    {ρ : ℝ → ℝ} (hρ : Tendsto ρ (tail d) (𝓝 0)) {B : ℝ} (hB : 0 ≤ B)
    (hRate : ∀ᶠ s in tail d, ∀ t ∈ Width, ‖i (stripMap u (s,t))-i x‖ +
      ‖fderivWithin ℝ (i ∘ stripMap u) closedStrip (s,t)‖ ≤ B*ρ s)
    (hMatrix : CobordismFixedBoundaryMatrixProfile F.matrix d ρ)
    (hrT : S.radius ≤ T.radius)
    (hTube : ∀ a w, S.compactTube (a,w) =
      planarGaugeMotion W (taperedGaugeClock forward a) (T.tube (a,w))) :
    let v := planarGaugePullbackCenter W forward u
    let χ := stripMap (compactContinuationPhysicalFeature forward c (cobordismFixedBoundaryFeature i v F.matrix))
    let q := continuationPhysicalReadout W T.smoothReadout
    let b (t : ℝ) : X := ((if d then 2 else -2,t),
      ((1-t)*movingBoundaryClock forward (face d),
        (t,(i (v (face d,chordParameter t)), F.matrix (face d,mid)))))
    ContDiff ℝ ∞ q ∧ ContDiffOn ℝ ∞ χ closedStrip ∧
      (∀ z ∈ closedStrip, (χ z).1 = (continuationBoundedLength 1 z.1,z.2)) ∧
      (∀ z ∈ closedStrip, ∀ w ∈ ball (0 : Fibre) S.radius, q (χ z,w) = i (S.tube (z,w))) ∧
      ContDiffOn ℝ ∞ (b ∘ Prod.snd) closedStrip ∧
      (∀ t ∈ Width, Injective (vertical q (b t,0)) ∧ q (b t,(0 : Fibre)) ∈ U) ∧
      RelativeWidthJetBound (tail d) ρ χ (b ∘ Prod.snd) := by
  dsimp only
  obtain ⟨hχ,hb,hRel⟩ := retainedMovingPhysicalFeature_tailFirstJet
    hR W forward d c hc u x hFace hu F hρ hB hRate hMatrix
  refine ⟨contDiff_continuationPhysicalReadout W T.readout_smooth,hχ,?_,?_,hb,?_,hRel⟩
  · exact fun z hz ↦ compactContinuationPhysicalFeature_clock forward c hc _ hz
  · exact fun z _ w hw ↦ continuationPhysicalReadout_eq_tube W forward F T c S hrT hTube z hw
  · intro t ht
    obtain ⟨_,hIn,hVal⟩ := retainedMovingFrozenFeature_centerDomain
      hR W forward d c hc u x hFace F T hMatrix.1 t ht
    exact ⟨hIn,hVal.symm ▸ hiU (mem_univ x)⟩

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingHeldCoefficientPhysicalInputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedMovingHeldCoefficientPhysicalInputs

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
