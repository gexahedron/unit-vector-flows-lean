module
public import JainFirst.Pairwise.NativeSelectedContinuationSectionReadout
public import JainFirst.Pairwise.CobordismFixedBoundaryFrameMatrixProfile
public import JainFirst.Unconditional.ContinuationActualIndex.ActualMovingTailClockGerm

/-! The actual frozen feature lies in the native coefficient domain at both
whole end faces. Injectivity is that of the retained tube at the original
compactified face (not a limit of arbitrary injective matrices). -/

@[expose] public noncomputable section

open Filter Function Set Manifold TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Width" => Icc (0 : ℝ) 1
local notation "face" d:max => ite (d = true) chordFinish chordStart

/-- Continuity determines the face value of this very same selected clock. -/
theorem actualMovingCompactClock_face (d : Bool)
    (c : C(ChordInterval,ℝ)) (hc : ∀ s, c (stripParameter s) = continuationBoundedLength 1 s) :
    c (face d) = if d then (2 : ℝ) else -2 := by
  cases d
  · have h₁ : Tendsto (fun s ↦ c (stripParameter s)) atBot (𝓝 (c chordStart)) :=
      (c.continuous.continuousAt (x := chordStart)).tendsto.comp stripParameter_tendsto_atBot
    have h₂ : Tendsto (fun _ : ℝ ↦ (-2 : ℝ)) atBot (𝓝 (-2 : ℝ)) := tendsto_const_nhds
    exact tendsto_nhds_unique_of_eventuallyEq h₁ h₂ <|
      (eventually_le_atBot (-2 : ℝ)).mono fun s hs ↦ (hc s).trans (by
        simpa only [one_add_one_eq_two] using
          (continuationBoundedLength_left_const (by norm_num : (0 : ℝ) ≤ 1)
            (by simpa only [one_add_one_eq_two] using hs)))
  · have h₁ : Tendsto (fun s ↦ c (stripParameter s)) atTop (𝓝 (c chordFinish)) :=
      (c.continuous.continuousAt (x := chordFinish)).tendsto.comp stripParameter_tendsto_atTop
    have h₂ : Tendsto (fun _ : ℝ ↦ (2 : ℝ)) atTop (𝓝 (2 : ℝ)) := tendsto_const_nhds
    exact tendsto_nhds_unique_of_eventuallyEq h₁ h₂ <|
      (eventually_ge_atTop (2 : ℝ)).mono fun s hs ↦ (hc s).trans (by
        simpa only [one_add_one_eq_two] using
          (continuationBoundedLength_right_const (by norm_num : (0 : ℝ) ≤ 1)
            (by simpa only [one_add_one_eq_two] using hs)))

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "E" => ((ℂ × (R² × R²)) × (D → R²))
local notation "X" => (Point × (ℝ × CobordismFixedBoundaryFeatures E A))
local notation "i" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "mid" => stripTransportMidpoint

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

/-- The exact frozen point is the literal compact face feature. Hence the
original closed-strip readout is defined at the identical physical point. -/
theorem retainedMovingFrozenFeature_centerDomain
    {R : ℝ} (hR : 0 < R) (W : NativeCylindricalTestWindow hR) (forward d : Bool)
    (c : C(ChordInterval,ℝ)) (hc : ∀ s, c (stripParameter s) = continuationBoundedLength 1 s)
    (u : C(Square,Target)) (x : Target) (hFace : ∀ t, u (face d,t) = x)
    {j₀ : SmoothEmbedding I₀ I ∞ N₀ Target} {j₁ : SmoothEmbedding I₁ I ∞ N₁ Target}
    (F : CobordismFixedBoundaryAmbientFrame i (planarGaugePullbackCenter W forward u))
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ (planarGaugePullbackCenter W forward u) F.matrix)
    (hm : ∀ t, F.matrix (face d,t) = F.matrix (face d,mid)) :
    let v := planarGaugePullbackCenter W forward u
    let β (t : ℝ) : X := ((if d then 2 else -2,t),
      ((1-t)*movingBoundaryClock forward (face d),
        (t,(i (v (face d,chordParameter t)), F.matrix (face d,mid)))))
    let χ := compactContinuationPhysicalFeature forward c (cobordismFixedBoundaryFeature i v F.matrix)
    let q := continuationPhysicalReadout W T.smoothReadout
    ∀ t ∈ Width, β t = χ (face d,chordParameter t) ∧
      Injective (NativeSelectedContinuationSection.vertical q (β t,0)) ∧ q (β t,0) = i x := by
  dsimp only
  intro t ht
  let v := planarGaugePullbackCenter W forward u
  let a : Square := (face d,chordParameter t)
  let χ := compactContinuationPhysicalFeature forward c (cobordismFixedBoundaryFeature i v F.matrix)
  have htime : (chordParameter t : ℝ) = t :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
  have hfeat : χ a = ((if d then (2 : ℝ) else -2,t),
      ((1-t)*movingBoundaryClock forward (face d),
        (t,(i (v (face d,chordParameter t)), F.matrix (face d,mid))))) := by
    change ((c (face d), (chordParameter t : ℝ)),
      (((1-(chordParameter t : ℝ))*movingBoundaryClock forward (face d)),
        ((chordParameter t : ℝ),(i (v a), F.matrix a)))) = _
    rw [actualMovingCompactClock_face d c hc,htime,show F.matrix a = _ from hm _]
  have he := continuationPhysicalReadout_centerFiniteDomain W forward F T c a
  have hphys : planarGaugeMotion W (taperedGaugeClock forward a) (v a) = x :=
    (planarGaugePullbackCenter_push W forward u a).trans (hFace _)
  have h₀ := he.1
  have h₁ := he.2
  change Injective (NativeSelectedContinuationSection.vertical (continuationPhysicalReadout W T.smoothReadout)
    (χ a,0)) at h₀
  change continuationPhysicalReadout W T.smoothReadout (χ a,0) =
    i (planarGaugeMotion W (taperedGaugeClock forward a) (v a)) at h₁
  rw [hfeat] at h₀ h₁
  exact ⟨hfeat.symm,h₀,h₁.trans (congrArg i hphys)⟩

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualMovingCompactClock_face' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actualMovingCompactClock_face

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingFrozenFeature_centerDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedMovingFrozenFeature_centerDomain

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
