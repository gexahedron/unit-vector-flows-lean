module

public import JainFirst.Unconditional.ContinuationActualIndex.SelectedActualSplicedState

/-! The analytic step is independent of how the one original state has
been constructed. Its typed input records the exact same measured native
symbol, trace idempotents and signed frozen tests. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndex

open Floer Floer.V4 Analysis NativeInterface.V2 JainFirst.Native.StripAnalysis
  JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeSelectedContinuationFredholm
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 95000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Endo" => (Fibre →L[ℝ] Fibre)
local notation "RawJet" => Fibre × Fibre × Fibre
local notation "Width" => Icc (0 : ℝ) 1
local notation "face" d:max => ite (d = true) chordFinish chordStart
local notation "tail" d:max => ite (d = true) (atTop : Filter ℝ) atBot
local notation "edge" b:max => ite (b = true) (1 : ℝ) 0
local notation "ωE" => (nativeLiftedCollarForm.prod (sphereProductForm D))

set_option quotPrecheck false in
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

/-- All the same-state measured-round handoff data. The fixed-weight native
operator, both physical traces and the signed gains are parameters, not choices.
The transported projectors include the interior idempotence needed by the
measured-round comparison. -/
structure FiniteHNormalizedAnalyticPacket
    (δ : ℝ) (P : Bool → ℝ → Submodule ℝ Fibre) (Q : Bool → Bool → Submodule ℝ Fibre)
    (gain : Bool → ℝ) (σ : SymplecticForm Fibre) (J₀ : AlmostComplexStructure Fibre)
    (L : StripW1p δ P 4 →L[ℝ] StripLp (E := Fibre) 4) where
  r : ℝ
  r_pos : 0 < r
  weight_lt : δ < r
  X : Bool → ℝ → Endo
  XE : Bool → Bool → Endo
  X_smooth : ∀ b, ContDiff ℝ ∞ (X b)
  X_range : ∀ b s, (X b s).range = P b s
  XE_range : ∀ d b, (XE d b).range = Q d b
  X_idem : ∀ b s w, X b s (X b s w) = X b s w
  XE_idem : ∀ d b w, XE d b (XE d b w) = XE d b w
  X_rate : ∀ d b, ∃ B > (0 : ℝ), ∀ᶠ s in tail d,
    ‖X b s - XE d b‖ + ‖deriv (X b) s‖ ≤ B * Real.exp (-r * |s|)
  Y : Bool → ℝ → Endo
  YE : Bool → Bool → Endo
  Y_range : ∀ b s, (Y b s).range = continuationIndexNormalizedPlanes P (gain false) (gain true) b s
  YE_range : ∀ d b, (YE d b).range = continuationIndexNormalizedEndPlanes Q gain d b
  Y_idem : ∀ b s w, Y b s (Y b s w) = Y b s w
  YE_idem : ∀ d b w, YE d b (YE d b w) = YE d b w
  Y_smooth : ∀ b, ContDiff ℝ ∞ (Y b)
  Y_rate : ∀ d b, ∃ B > (0 : ℝ), ∀ᶠ s in tail d,
    ‖Y b s - YE d b‖ + ‖deriv (Y b) s‖ ≤ B * Real.exp (-r * |s|)
  compatible : σ.Compatible J₀
  lag : ∀ b s, σ.IsLagrangian (continuationIndexNormalizedPlanes P (gain false) (gain true) b s)
  endLag : ∀ d b, σ.IsLagrangian (continuationIndexNormalizedEndPlanes Q gain d b)
  endDisjoint : ∀ d, Disjoint (continuationIndexNormalizedEndPlanes Q gain d false)
    (continuationIndexNormalizedEndPlanes Q gain d true)
  restore : ∀ b s, (continuationIndexNormalizedPlanes P (gain false) (gain true) b s).map
    (continuationIndexSplicedShear (gain false) (gain true) (s,edge b)).toLinearMap = P b s
  restoreEnd : ∀ d b, (continuationIndexNormalizedEndPlanes Q gain d b).map
    (continuationIndexFibreShear ((edge b) * gain d)).toLinearMap = Q d b
  fredholm : L.IsFredholm
  modelFredholm : (stripConstantPrincipal J₀.toLinearMap.toContinuousLinearMap 0
    (continuationIndexNormalizedPlanes P (gain false) (gain true)) 4).IsFredholm
  index_eq : L.index = (stripConstantPrincipal J₀.toLinearMap.toContinuousLinearMap 0
    (continuationIndexNormalizedPlanes P (gain false) (gain true)) 4).index

/-- Analytic input on a single fixed raw chart and measured operator. The
rate is shared by the coefficient and trace fields, not identified with a
spectral gap. Frozen endpoints and their gains are indexed independently. -/
structure FiniteHNormalizedAnalyticInput
    (hω : (ωE).IsNondegenerate) (p : Target) (δ : ℝ)
    (P : Bool → ℝ → Submodule ℝ Fibre) (Q : Bool → Bool → Submodule ℝ Fibre)
    (gain : Bool → ℝ) (J : C(Square,AlmostComplexStructure Fibre))
    (J₀ : AlmostComplexStructure Fibre) (V : Point → Endo)
    (M : Lp (RawJet →L[ℝ] Fibre) ∞ ν) where
  compatible : ∀ a, (hω.symplecticFormAt p).Compatible (J a)
  compatible_base : (hω.symplecticFormAt p).Compatible J₀
  principal_smooth : ContDiffOn ℝ ∞
    (stripAlmostComplexPrincipal (J ∘ continuationIndexCompactifiedPoint)) closedStrip
  raw_lag : ∀ b s, (hω.symplecticFormAt p).IsLagrangian (P b s)
  raw_end_lag : ∀ d b, (hω.symplecticFormAt p).IsLagrangian (Q d b)
  r : ℝ
  r_pos : 0 < r
  weight_lt : δ < r
  X : Bool → ℝ → Endo
  XE : Bool → Bool → Endo
  X_smooth : ∀ b, ContDiff ℝ ∞ (X b)
  X_range : ∀ b s, (X b s).range = P b s
  XE_range : ∀ d b, (XE d b).range = Q d b
  X_idem : ∀ b s w, X b s (X b s w) = X b s w
  XE_idem : ∀ d b w, XE d b (XE d b w) = XE d b w
  X_rate : ∀ d b, ∃ B > (0 : ℝ), ∀ᶠ s in tail d,
    ‖X b s - XE d b‖ + ‖deriv (X b) s‖ ≤ B * Real.exp (-r * |s|)
  potential_cont : ContinuousOn V closedStrip
  JEnd : Bool → ℝ → Endo
  VEnd : Bool → ℝ → Endo
  frozen_cancellation : ∀ d, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : Fibre,
    JEnd d t (deriv (fun t ↦ continuationIndexFibreShear (D := D) (t * gain d)) t x) +
    VEnd d t (continuationIndexFibreShear (t * gain d) x) = 0
  coefficient_rate : ∀ d, ∃ B ≥ 0, ∀ᶠ s in tail d, ∀ t ∈ Width,
    ‖stripAlmostComplexPrincipal (J ∘ continuationIndexCompactifiedPoint) (s,t) - JEnd d t‖ +
      ‖V (s,t) - VEnd d t‖ ≤ B * Real.exp (-r * |s|)
  Jspec : Bool → ℝ → AlmostComplexStructure Fibre
  face_eq : ∀ d t, t ∈ Width →
    (J (face d,chordParameter t)).transport
      (continuationIndexFibreShearEquiv ((chordParameter t : ℝ) * gain d)).symm.toLinearEquiv =
      Jspec d t
  spectrum_smooth : ∀ d, ContDiffOn ℝ ∞
    (fun t ↦ (Jspec d t).toLinearMap.toContinuousLinearMap) Width
  gap : Bool → ℝ
  weight_nonneg : 0 ≤ δ
  weight_lt_gap : ∀ d, δ < gap d
  spectrum : let _ : CompleteSpace Fibre := FiniteDimensional.completeSpace ℝ Fibre
    ∀ d a, |a| < gap d → StripGluing.TransverseChordPlanes (shiftGenerator (Jspec d) a)
      (continuationIndexNormalizedEndPlanes Q gain d false)
      (continuationIndexNormalizedEndPlanes Q gain d true)
  symbol_ae : ∀ᵐ z ∂ν, ∀ x : RawJet, M z x = x.2.1 +
    stripAlmostComplexPrincipal (J ∘ continuationIndexCompactifiedPoint) z x.2.2 + V z x.1

/-- Consume the checked analytic hypotheses without reselecting an operator,
plane, gain or weight. Use the complete projector readback, including the
interior idempotence needed by the subsequent measured-round comparison. -/
theorem finiteH_normalizedAnalyticPacket_of_sameState
    {hω : (ωE).IsNondegenerate} {p : Target} {δ : ℝ}
    {P : Bool → ℝ → Submodule ℝ Fibre} {Q : Bool → Bool → Submodule ℝ Fibre}
    {gain : Bool → ℝ} {J : C(Square,AlmostComplexStructure Fibre)}
    {J₀ : AlmostComplexStructure Fibre} {V : Point → Endo}
    {M : Lp (RawJet →L[ℝ] Fibre) ∞ ν}
    (a : FiniteHNormalizedAnalyticInput hω p δ P Q gain J J₀ V M) :
    Nonempty (FiniteHNormalizedAnalyticPacket δ P Q gain (hω.symplecticFormAt p) J₀
      (stripJetOperator δ P 4 M)) := by
  obtain ⟨hFred,hModel,hIndex,hPLag,hEndLag,hDisjoint,hRestore,hRestoreEnd,_⟩ :=
    selectedSplicedStateIndex_eq_constantWithTraceReadback (D := D)
      hω p J a.compatible a.principal_smooth J₀ a.compatible_base P Q a.raw_lag a.raw_end_lag
      a.X a.XE a.X_smooth a.X_range a.XE_range a.X_idem a.XE_idem a.r_pos a.X_rate gain
      V a.potential_cont a.JEnd a.VEnd a.frozen_cancellation a.coefficient_rate
      a.Jspec a.face_eq a.spectrum_smooth a.gap a.weight_nonneg a.weight_lt_gap a.spectrum M a.symbol_ae
  obtain ⟨Y,YE,hY,hYE,hYi,hYEi,hYs,hYr⟩ :=
    exists_continuationIndexSplicedTraceProjectors (D := D)
      P Q a.X a.XE a.X_smooth a.X_range a.XE_range a.X_idem a.XE_idem a.X_rate
      (gain false) (gain true)
  have hGain (d : Bool) : (if d then gain true else gain false) = gain d := by cases d <;> rfl
  have hYE' (d b : Bool) :
      (YE d b).range = continuationIndexNormalizedEndPlanes Q gain d b := by
    simpa only [continuationIndexNormalizedEndPlanes,hGain] using hYE d b
  exact ⟨{
    r := a.r, r_pos := a.r_pos, weight_lt := a.weight_lt
    X := a.X, XE := a.XE, X_smooth := a.X_smooth, X_range := a.X_range, XE_range := a.XE_range
    X_idem := a.X_idem, XE_idem := a.XE_idem, X_rate := a.X_rate
    Y := Y, YE := YE, Y_range := hY, YE_range := hYE'
    Y_idem := hYi, YE_idem := hYEi, Y_smooth := hYs, Y_rate := hYr
    compatible := a.compatible_base, lag := hPLag, endLag := hEndLag, endDisjoint := hDisjoint
    restore := hRestore, restoreEnd := hRestoreEnd
    fredholm := hFred, modelFredholm := hModel, index_eq := hIndex }⟩

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.finiteH_normalizedAnalyticPacket_of_sameState' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteH_normalizedAnalyticPacket_of_sameState

end JainFirst.Unconditional.ContinuationActualIndex
