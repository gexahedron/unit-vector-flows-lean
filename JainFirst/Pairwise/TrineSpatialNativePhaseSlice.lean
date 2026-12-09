module

public import JainFirst.Pairwise.TrineSpatialAveragedPhase
public import JainFirst.Native.StripLocalPhaseQuotient
import all JainFirst.Floer.V4.PairExistence.SpatialStripWeakEquation
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip
import all JainFirst.Pairwise.TrineSpatialResidualDomain
import all JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
import Mathlib.Tactic.FinCases

/-!
# The actual trine phase and its bounded linear slice

Every nonstationary native trine strip supplies a physical translation
phase on all compactified continuous maps. On the original spatial tube,
inside one ordinary compact-open ball, the phase is exactly a bounded
linear functional of the completed state. The same functional is
normalized on every completed realization of the physical translation
jet. No native chart coverage or chosen phase is assumed.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 130000

local notation "P" => TrineProduct
local notation "Iₛ" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Maps" => C(Square, P)
local notation "ι" => trineSpatialInclusion
local notation "ν" => (volume.restrict openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The actual ambient inclusion does not enlarge distances in the native
right-associated product metric. -/
theorem trineSpatialInclusion_norm_sub_le (x y : P) : ‖ι x - ι y‖ ≤ dist x y := by
  rw [pi_norm_le_iff_of_nonempty, Prod.dist_eq, Prod.dist_eq]
  intro i
  fin_cases i
  · change ‖(x.1 : Vec3) - (y.1 : Vec3)‖ ≤ max (dist x.1 y.1) (max (dist x.2.1 y.2.1) (dist x.2.2 y.2.2))
    simpa only [Subtype.dist_eq, dist_eq_norm] using (le_max_left (dist x.1 y.1) (max (dist x.2.1 y.2.1) (dist x.2.2 y.2.2)))
  · change ‖(x.2.1 : Vec3) - (y.2.1 : Vec3)‖ ≤
      max (dist x.1 y.1) (max (dist x.2.1 y.2.1) (dist x.2.2 y.2.2))
    simpa only [Subtype.dist_eq, dist_eq_norm] using
      ((le_max_left (dist x.2.1 y.2.1) (dist x.2.2 y.2.2)).trans (le_max_right (dist x.1 y.1) _))
  · change ‖(x.2.2 : Vec3) - (y.2.2 : Vec3)‖ ≤
      max (dist x.1 y.1) (max (dist x.2.1 y.2.1) (dist x.2.2 y.2.2))
    simpa only [Subtype.dist_eq, dist_eq_norm] using
      ((le_max_right (dist x.2.1 y.2.1) (dist x.2.2 y.2.2)).trans (le_max_right (dist x.1 y.1) _))

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map)) {δ : ℝ}
  (S : SpatialStripTube Iₛ (M := P) δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))
  (hTube : S.compactTube = trineSpatialCompactTube u.map T)

local notation "State" => StripW1p δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)) 4
local notation "phys" => stripMap u.map

include hTube in
/-- Equality of the raw completed translation jet identifies its continuous
value reader with the actual smooth longitudinal field at every interior
point, not merely almost everywhere. -/
theorem trineSpatialTranslationOrbit_readout (orbit : State)
    (hRaw : (orbit.val : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
      stripJet δ (fun z ↦ (S.frame 0 z : Fibre ≃L[ℝ] Fibre)
        (mfderiv 𝓘(ℝ, Point) Iₛ phys z (1, 0)))) :
    EqOn (S.fullBoundedValue orbit : Point → Fibre)
      (trineSpatialNativeTranslationField u T) openStrip := by
  let ξ := trineSpatialNativeTranslationField u T
  let w := fun z : Point ↦ (S.frame 0 z : Fibre ≃L[ℝ] Fibre)
    (mfderiv 𝓘(ℝ, Point) Iₛ phys z (1, 0))
  have hξ := contDiffOn_trineSpatialNativeTranslationField u T
  have hPhys : EqOn ξ w openStrip := fun z hz ↦
    trineSpatialNativeTranslationField_eq_mfderiv u T S hTube hz
  have hopen : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hread : (S.fullBoundedValue orbit : Point → Fibre) =ᵐ[ν] ξ := by
    filter_upwards [S.fullBoundedValue_ae orbit, hRaw, ae_restrict_mem hopen.measurableSet] with z hval hjet hz
    rw [hval, hjet]
    change Real.exp (-δ * |z.1|) • (Real.exp (δ * |z.1|) • w z) = ξ z
    rw [smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_smul, hPhys hz]
  exact Measure.eqOn_open_of_ae_eq hread hopen (S.fullBoundedValue orbit).continuous.continuousOn
    (hξ.continuousOn.mono (fun _ hz ↦ Ioo_subset_Icc_self hz))

include hTube in
/-- A nonstationary actual trine strip constructs all phase data on the
same weighted tube. The readback holds on a genuine compact-open ball;
any completed realization of the physical translation is normalized by
the very same bounded linear slice. -/
theorem exists_trineSpatialNativePhaseSlice (hu : u.Nonstationary) :
    ∃ (slice : State →L[ℝ] ℝ) (F : ℝ → Maps → ℝ) (r : ℝ),
      0 < r ∧ Continuous (uncurry F) ∧
      Continuous (fun p : ℝ × Maps ↦ deriv (fun a ↦ F a p.2) p.1) ∧
      (∀ a m, DifferentiableAt ℝ (fun r ↦ F r m) a) ∧
      F 0 u.map = 0 ∧ HasDerivAt (fun a ↦ F a u.map) 1 0 ∧
      (∀ a m, F a m = F 0 (compactStripShift a m)) ∧
      (∀ b ∈ S.region, dist (S.map b) u.map < r → F 0 (S.map b) = slice b) ∧
      ∀ orbit : State,
        (orbit.val : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
          stripJet δ (fun z ↦ (S.frame 0 z : Fibre ≃L[ℝ] Fibre)
            (mfderiv 𝓘(ℝ, Point) Iₛ phys z (1, 0))) → slice orbit = 1 := by
  obtain ⟨ρ, U, Q, hρ, hU, hFeat, hQ, hQ₀, hRecover⟩ :=
    exists_trineSpatialInverseCoordinates u.map T S.radius_pos
  obtain ⟨slice, K, _, hNorm, hF₀, hDeriv, hFC, hDC, hDiff, hRead⟩ :=
    exists_trineSpatialAveragedPhase u T S hTube hu hρ U hU hFeat Q hQ hQ₀ hRecover
  let F (a : ℝ) (m : Maps) := stripShiftIntegral K (1, 0) (ι ∘ stripMap m) a
  refine ⟨slice, F, ρ / 2, half_pos hρ, hFC, hDC, hDiff, hF₀, hDeriv, ?_, ?_, ?_⟩
  · exact fun a m ↦ stripShiftIntegral_compactStripShift ι K m a
  · intro b hb hclose
    apply hRead b hb
    intro z
    let q : Square := (stripParameter z.1, chordParameter z.2)
    change ‖ι (S.map b q) - ι (u.map q)‖ < ρ / 2
    exact (trineSpatialInclusion_norm_sub_le _ _).trans_lt
      (((ContinuousMap.dist_le dist_nonneg).mp (le_refl (dist (S.map b) u.map)) q).trans_lt hclose)
  · intro orbit hRaw
    exact hNorm orbit (trineSpatialTranslationOrbit_readout u T S hTube orbit hRaw)

end JainFirst.Pairwise.TrineAmbient
