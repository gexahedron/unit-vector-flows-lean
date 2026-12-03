module

public import JainFirst.Pairwise.MixedStageCompatibleCoreEnds
public import JainFirst.Floer.V4.PairExistence.ChordFlowStrip
import all JainFirst.Floer.V4.PairExistence.ChordFlowStrip

/-!
# The geometric centre of a proper-stage spatial chart

The construction uses the original map and both actual curved boundary sides.
It does not impose a round Cauchy–Riemann equation on the compact core.
-/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {V E : Type} [Fintype E] (G : Graph V E)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "σ" => sphereProductForm D
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)

/-- The literal geometric data used to construct the spatial tube. -/
structure MixedStageCompatibleCoreMap (stage : Finset E) where
  map : C(Square, P)
  smooth : ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞ (stripMap map) closedStrip
  atLower : ∀ s, map (s, chordStart) ∈ G.vertexConstraint
  atUpper : ∀ s, map (s, chordFinish) ∈ edgeStage stage

/-- An arbitrary actual native strip on the pair supplies the same geometry. -/
@[expose] def MixedStageCompatibleCoreMap.ofStrip {A : StripData σ} {stage : Finset E} {i o : mixedStageChord G A stage}
    (u : Strip A i o) : MixedStageCompatibleCoreMap G stage :=
  ⟨u.map, u.smooth, u.atLower, u.atUpper⟩

variable {G} {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage) (axes : Dart E → Vec3)

local notation "A₀" => (mixedStageRoundData axes)

/-- Apply the selected Hamiltonian's literal reverse time flow to the centre. -/
@[expose] def MixedStageCompatibleCoreMap.straightened : C(Square, P) :=
  ⟨fun q : Square ↦ chordFlow (I := Iₛ) (M := P) A₀ (q.2 : ℝ) 0 (u.map q),
    (chordFlow_contMDiff (I := Iₛ) (M := P) A₀ hω).continuous.comp
      (((continuous_subtype_val.comp continuous_snd).prodMk continuous_const).prodMk u.map.continuous)⟩

theorem MixedStageCompatibleCoreMap.straightened_apply (q : Square) :
    u.straightened axes q = chordFlow (I := Iₛ) (M := P) A₀ (q.2 : ℝ) 0 (u.map q) := rfl

theorem MixedStageCompatibleCoreMap.straightened_forward (q : Square) :
    chordFlow (I := Iₛ) (M := P) A₀ 0 (q.2 : ℝ) (u.straightened axes q) = u.map q := by
  rw [MixedStageCompatibleCoreMap.straightened_apply, chordFlow_trans A₀ hω, chordFlow_self]

theorem MixedStageCompatibleCoreMap.straightened_smooth :
    ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞ (stripMap (u.straightened axes)) closedStrip := by
  have ht : ContMDiff 𝓘(ℝ, Point) 𝓘(ℝ) ∞ (Prod.snd : Point → ℝ) :=
    contDiff_snd.contMDiff
  refine ((chordFlow_contMDiff (I := Iₛ) (M := P) A₀ hω).comp_contMDiffOn
    (((ht.prodMk (contMDiff_const (c := (0 : ℝ)))).contMDiffOn).prodMk u.smooth)).congr ?_
  intro z hz
  change chordFlow (I := Iₛ) (M := P) A₀ (chordParameter z.2 : ℝ) 0 (stripMap u.map z) =
    chordFlow (I := Iₛ) (M := P) A₀ z.2 0 (stripMap u.map z)
  rw [congrArg Subtype.val (projIcc_of_mem zero_le_one hz)]

theorem MixedStageCompatibleCoreMap.straightened_atLower (s : ChordInterval) :
    u.straightened axes (s, chordStart) ∈ G.vertexConstraint := by
  rw [MixedStageCompatibleCoreMap.straightened_apply]
  change chordFlow (I := Iₛ) (M := P) A₀ 0 0 (u.map (s, chordStart)) ∈ G.vertexConstraint
  rw [chordFlow_self]
  exact u.atLower s

theorem MixedStageCompatibleCoreMap.straightened_atUpper (s : ChordInterval) :
    u.straightened axes (s, chordFinish) ∈ chordFlow (I := Iₛ) (M := P) A₀ 0 1 ⁻¹' edgeStage stage := by
  change chordFlow (I := Iₛ) (M := P) A₀ 0 (chordFinish : ℝ) (u.straightened axes (s, chordFinish)) ∈ edgeStage stage
  rw [u.straightened_forward axes (s, chordFinish)]
  exact u.atUpper s

/-- This is exactly the true straightening of the original datum, not a
replacement of the actual strip by a solution of a round problem. -/
theorem MixedStageCompatibleCoreMap.straightened_ofStrip_eq {A : StripData σ} {i o : mixedStageChord G A stage}
    (hH : A.hamiltonian = (A₀).hamiltonian) (v : Strip A i o) :
    (MixedStageCompatibleCoreMap.ofStrip G v).straightened axes = chordFlowStraightenedMap hω v := by
  apply ContinuousMap.ext
  intro q
  change chordFlow (I := Iₛ) (M := P) A₀ (q.2 : ℝ) 0 (v.map q) = chordFlow A (q.2 : ℝ) 0 (v.map q)
  rw [mixedStageCompatibleCore_chordFlow_eq axes hH]

end JainFirst.Pairwise
