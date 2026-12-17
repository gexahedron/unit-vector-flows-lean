module

public import JainFirst.Pairwise.NativeSelectedContinuationSectionTube
public import JainFirst.Unconditional.ContinuationRemovable.FiniteNeckGauge
import all JainFirst.Floer.StripDomain
import all JainFirst.Native.SliceStationaryStrips

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationActualIndex

open Floer Floer.V4 NativeInterface.V2 ContinuationRemovable JainFirst.Pairwise
  Pairwise.NativeCylindricalSelectedComparison Pairwise.NativeRelativeContinuationMoving

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
  (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)

/-- The absolute gauge of one finite neck. At the reverse orientation it
differs from the relative shift from zero neck, including on the end faces. -/
def finiteHAbsoluteTubeGauge (forward : Bool) (T : ℝ)
    (τ : C(Square, ℝ))
    (hτ : ∀ q, τ q = (1 - (q.2 : ℝ)) * compactClock forward T q.1) :
    ContinuationTubeGauge I (M := Target) where
  action := fun q ↦ planarGaugeDiffeomorph W (τ q)
  jointContinuous := (contMDiff_planarGaugeMotion W).continuous.comp
    ((τ.continuous.comp continuous_fst).prodMk continuous_snd)
  physicalSmooth := by
    have hτS : EqOn (fun z : Point ↦ τ (stripParameter z.1, chordParameter z.2))
        (finiteNeckClockExtended forward T) Floer.closedStrip := by
      intro z hz
      exact (hτ _).trans (finiteNeckClockExtended_on_strip forward T hz).symm
    have hclock := (finiteNeckClockExtended_smooth forward T).contDiffOn.congr hτS
    have hclock' : ContMDiffOn ((𝓘(ℝ, Point)).prod I) 𝓘(ℝ) ∞
        (fun p : Point × Target ↦ τ (stripParameter p.1.1, chordParameter p.1.2))
        (Floer.closedStrip ×ˢ univ) :=
      hclock.contMDiffOn.comp contMDiff_fst.contMDiffOn (fun _ hp ↦ hp.1)
    exact (contMDiff_planarGaugeMotion W).comp_contMDiffOn
      (hclock'.prodMk contMDiff_snd.contMDiffOn)

/-- The very same supplied compact inverse center pushes to the compactified
physical center at every point, including both complete signed face paths. -/
theorem finiteHAbsoluteTubeGauge_recovers_center (forward : Bool) (T : ℝ)
    (τ : C(Square, ℝ))
    (hτ : ∀ q, τ q = (1 - (q.2 : ℝ)) * compactClock forward T q.1)
    (u v : C(Square, Target))
    (hvRead : EqOn (stripMap v)
      (fun z ↦ (finiteNeckInverseGraph W forward T (stripMap u) z).2) Floer.closedStrip) :
    ∀ q, (finiteHAbsoluteTubeGauge W forward T τ hτ).action q (v q) = u q := by
  let g := finiteHAbsoluteTubeGauge (D := D) W forward T τ hτ
  let f : C(Square, Target) := ⟨fun q ↦ g.action q (v q),
    g.jointContinuous.comp (continuous_id.prodMk v.continuous)⟩
  let embed : ℝ × ChordInterval → Square := Prod.map stripParameter id
  have hd : DenseRange embed := Native.Slice.Block.denseRange_stripParameter.prodMap denseRange_id
  have hFin : (f : Square → Target) ∘ embed = (u : Square → Target) ∘ embed := by
    funext p
    rcases p with ⟨s,t⟩
    let z : Point := (s, (t : ℝ))
    have hz : z ∈ Floer.closedStrip := t.property
    have ht : chordParameter (t : ℝ) = t :=
      Subtype.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one t.property))
    have hV := hvRead hz
    change v (stripParameter s, chordParameter (t : ℝ)) =
      (finiteNeckInverseGraph W forward T (stripMap u) z).2 at hV
    rw [ht] at hV
    have hClock := finiteNeckClockExtended_on_strip forward T hz
    change finiteNeckClockExtended forward T z =
      (1 - (chordParameter (t : ℝ) : ℝ)) * compactClock forward T (stripParameter s) at hClock
    rw [ht] at hClock
    have hRecover := congrArg Prod.snd
      (finiteNeckInverseGraph_recover W forward T (stripMap u) z)
    change planarGaugeMotion W (finiteNeckClockExtended forward T z)
      (finiteNeckInverseGraph W forward T (stripMap u) z).2 =
      u (stripParameter s, chordParameter (t : ℝ)) at hRecover
    rw [ht] at hRecover
    change planarGaugeMotion W (τ (stripParameter s,t)) (v (stripParameter s,t)) =
      u (stripParameter s,t)
    rw [hτ, ← hClock, hV]
    exact hRecover
  exact fun q ↦ congrFun (hd.equalizer f.continuous u.continuous hFin) q

/-- Push the raw weighted tube without changing its states, radius, planes or
frame selection. Both compactified face paths are preserved in full. -/
theorem finiteHAbsoluteTubeGauge_postcompose_faces (forward : Bool) (T : ℝ)
    (τ : C(Square, ℝ))
    (hτ : ∀ q, τ q = (1 - (q.2 : ℝ)) * compactClock forward T q.1)
    (u v : C(Square, Target))
    (hvRead : EqOn (stripMap v)
      (fun z ↦ (finiteNeckInverseGraph W forward T (stripMap u) z).2) Floer.closedStrip)
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (Raw : SpatialStripTube I (M := Target) δ planes)
    (hZero : Raw.map 0 = v)
    (hEnds : ∀ b t, Raw.map b (chordStart, t) = v (chordStart, t) ∧
      Raw.map b (chordFinish, t) = v (chordFinish, t)) :
    let g := finiteHAbsoluteTubeGauge W forward T τ hτ
    let S := Raw.postcomposeContinuationGauge g
    S.map 0 = u ∧
      ∀ b t, S.map b (chordStart, t) = u (chordStart, t) ∧
        S.map b (chordFinish, t) = u (chordFinish, t) := by
  dsimp only
  have hPush := finiteHAbsoluteTubeGauge_recovers_center W forward T τ hτ u v hvRead
  refine ⟨ContinuousMap.ext fun q ↦ ?_, fun b t ↦ ⟨?_, ?_⟩⟩
  · rw [SpatialStripTube.postcomposeContinuationGauge_map_apply, hZero, hPush]
  · rw [SpatialStripTube.postcomposeContinuationGauge_map_apply, (hEnds b t).1, hPush]
  · rw [SpatialStripTube.postcomposeContinuationGauge_map_apply, (hEnds b t).2, hPush]

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.finiteHAbsoluteTubeGauge_postcompose_faces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteHAbsoluteTubeGauge_postcompose_faces

end JainFirst.Unconditional.ContinuationActualIndex
