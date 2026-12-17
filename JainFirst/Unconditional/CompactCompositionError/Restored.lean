module

public import JainFirst.Unconditional.CompactCompositionError.Decay
public import JainFirst.Unconditional.CompactCompositionError.Endpoint
public import JainFirst.Unconditional.CompactCompositionError.Frames
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore

/-! The estimate in an actual restored equation uses the same fixed readout for all necks. The centre, the coefficients of the equation, and both exterior chords are literal. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactCompositionError

open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width


open JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationBreakingFrames
open scoped ENNReal
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

open JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuation
local notation "Λ" => HilbertParameters
variable {E V : Type} [Fintype E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A B : StripData (sphereProductForm (Dart E))}
  (Qf : CompactContinuationFamily (E := E) A B) (Qr : CompactContinuationFamily (E := E) B A)
  (bf br c : HilbertParameters)
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {i o : C(ChordInterval, Dart E → UnitSphere)}
  {x : HamiltonianChord B L₀ L₁}
  (C : ChordFlowCoordinates B L₀ L₁ x.val V)
  (u : ContinuationStrip (Qf.family.data bf) (fun _ ↦ L₀) (fun _ ↦ L₁) x.val o)
  (v : ContinuationStrip (Qr.family.data br) (fun _ ↦ L₀) (fun _ ↦ L₁) i x.val)
local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Xₛ" => (Dart E → EuclideanSpace ℝ (Fin 2))

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D] [FiniteDimensional ℝ V]
  (incl : SmoothEmbedding (sphereProductModel (Dart E)) 𝓘(ℝ, D) ∞ (Dart E → UnitSphere) D)

local notation "U" => splice C u.map v.map
local notation "H" => (fun T ↦ selectedCompactRelativeData Qf Qr bf br T c)
set_option synthInstance.maxHeartbeats 240000

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]

theorem selected_section_small (m : NondegenerateEnd B L₀ L₁)
    {δ : ℝ} (hδ : 0 ≤ δ) (A₀ : FixedCoefficients incl F)
    (low high : ChordInterval → BraneData Iₛ Mₛ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ W : FramedSectionAt (H T) δ (fun _ ↦ L₀) (fun _ ↦ L₁)
      low high i o A₀ (U T), ‖W.sectionMap 0‖ < ε := by
  obtain ⟨r, hr, _, M, hM, N, hN, hb⟩ :=
    selected_ambient_decay Qf Qr bf br c C u v incl (rate_of_transverse m)
  obtain ⟨K, _, hk⟩ := window_section_bound (form := sphereProductForm (Dart E))
    (lower := fun _ ↦ L₀) (upper := fun _ ↦ L₁) (lowerBrane := low)
    (upperBrane := high) (input := i) (output := o) hδ A₀
  let d : ℝ → ℝ := fun T ↦ M * Real.exp (-(r * T)) + relativeScale T * N
  have hd : Tendsto d atTop (𝓝 0) := composition_bound_tendsto_zero hr M N
  have hsmall : Tendsto (fun T ↦ K * d T) atTop (𝓝 0) := by
    simpa only [mul_zero] using hd.const_mul K
  filter_upwards [hb, eventually_ge_atTop (2 : ℝ), hsmall.eventually (gt_mem_nhds hε),
      eventually_good C u.map v.map u.smooth v.smooth u.atInput v.atOutput] with T hbound ht hs hg W
  have hdT : 0 ≤ d T := add_nonneg (mul_nonneg hM.le (Real.exp_pos _).le)
    (mul_nonneg (relativeScale_nonneg _) hN.le)
  exact lt_of_le_of_lt (hk (H T) (U T) W (d T) hdT hbound
    (fun z hz hw ↦ selected_off_window Qf Qr bf br c C u v ht hg hz hw)) hs

end JainFirst.Unconditional.CompactCompositionError
