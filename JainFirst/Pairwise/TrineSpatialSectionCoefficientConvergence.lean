module

public import JainFirst.Pairwise.TrineSpatialSectionEndLimits
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! Continuity and uniform convergence of the two literal linearized trine coefficients. -/

public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface TrineReindex

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Fibre" => TrineArcFibre
local notation "Jets" => TrineSpatialJetFeatures
local notation "Width" => Icc (0 : ℝ) 1
local notation "tail" out => (ite (out = true) (atBot : Filter ℝ) atTop)
local notation "side" out => (ite (out = true) chordStart chordFinish)
local notation "𝓛" => (Fibre →L[ℝ] Fibre)

/-- The nonzero potential is the actual vertical derivative of a smooth
coefficient family, so both true linearization slots are smoothly readable. -/
theorem contDiffOn_trineSpatialResidualLinearCoefficients
    (f : C(Square, TrineProduct)) (D : StripData trineProductForm) :
    ContDiffOn ℝ ∞ (trineSpatialResidualLinearCoefficients f D)
      ((fun z : Jets ↦ (z.1, (0 : Fibre))) ⁻¹' trineSpatialResidualDomain f) := by
  let Ω : Set (Jets × Fibre) := trineSpatialResidualPrimary ⁻¹' trineSpatialResidualDomain f
  have hΩ : IsOpen Ω :=
    (isOpen_trineSpatialResidualDomain f).preimage (contDiff_trineSpatialResidualPrimary (n := ∞)).continuous
  let g (z : Jets) := (z, (0 : Fibre))
  let V : Set Jets := g ⁻¹' Ω
  have hg : ContDiff ℝ ∞ g := contDiff_id.prodMk contDiff_const
  have hTo : MapsTo g V Ω := fun _ hz ↦ hz
  have hG := (contDiffOn_trineSpatialResidualPrincipal f D).comp hg.contDiffOn hTo
  let F := trineSpatialResidualZeroth f D
  have hD₀ : ContDiffOn ℝ ∞ (fderiv ℝ F) Ω :=
    (contDiffOn_trineSpatialResidualZeroth f D).fderiv_of_isOpen hΩ (by simp)
  have hD : ContDiffOn ℝ ∞ (fun z : Jets ↦ fiberDerivative F (g z)) V :=
    (hD₀.comp hg.contDiffOn hTo).clm_comp contDiffOn_const
  change ContDiffOn ℝ ∞ (trineSpatialResidualLinearCoefficients f D) V
  apply hG.prodMk (hD.congr ?_)
  intro z hz
  exact (hasFDerivAt_fiberDerivative F (p := g z)
    (((contDiffOn_trineSpatialResidualZeroth f D).contDiffAt (hΩ.mem_nhds (hTo hz))).differentiableAt
      (by simp))).fderiv

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))
local notation "K" => trineSpatialIndexedMap u.map
local notation "b∞" => trineSpatialResidualLimitJet u.map T

/-- The genuine principal and potential coefficients tend at the same
positive exponential rate to their literal whole-end models. No potential
is asserted to vanish in the original frame. -/
theorem exists_trineSpatialResidualLinearCoefficients_exp_limit
    (hCert : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate K i) (T.coords i).matrix)
    {γ : ℝ} (hγ : 0 < γ) (hDecay : ExponentialChordAsymptotics D u γ)
    (a : Bool → TrineProduct) (ha : ∀ (out : Bool) t, (if out then output else input).val t = a out)
    (out : Bool) :
    ∃ B > (0 : ℝ), ∀ᶠ s in tail out, ∀ t ∈ Width,
      ‖trineSpatialResidualLinearCoefficients u.map D (trineSpatialResidualJetAt u.map T (s, t)) -
        trineSpatialResidualLinearCoefficients u.map D (b∞ out t)‖ ≤ B * Real.exp (-γ * |s|) := by
  let F := trineSpatialResidualLinearCoefficients u.map D
  obtain ⟨b, hb, hB⟩ := exists_trineSpatialJetBackground u T hCert hγ hDecay a ha
  let W := (b∞ out) '' Width
  let K' := closure (range b) ∪ W
  have hCont : Continuous (b∞ out) := by
    change Continuous (fun t : ℝ ↦ (trineSpatialFeatures u.map T (side out, chordParameter t),
      ((0 : TrineSpatialFeatures), ((1, 0, 0) : TrineSpatialFeatures))))
    exact ((trineSpatialFeatures u.map T).continuous.comp
      (continuous_const.prodMk continuous_projIcc)).prodMk continuous_const
  have hW : IsCompact W := isCompact_Icc.image hCont
  have hK : IsCompact K' := b.isBounded_range.isCompact_closure.union hW
  obtain ⟨U, r, _, hr, hRange, hDomain⟩ := exists_trineSpatialResidualDomain u.map T
  let V : Set Jets := (fun z : Jets ↦ (z.1, (0 : Fibre))) ⁻¹' trineSpatialResidualDomain u.map
  have hV : IsOpen V := (isOpen_trineSpatialResidualDomain u.map).preimage
    (continuous_fst.prodMk continuous_const)
  have hMem : K' ⊆ V := by
    intro z hz
    change (z.1, (0 : Fibre)) ∈ trineSpatialResidualDomain u.map
    apply hDomain
    refine ⟨hRange ?_, mem_ball_self hr⟩
    rcases hz with h | ⟨t, _, rfl⟩
    · exact hB h
    · exact mem_range_self (side out, chordParameter t)
  have hDiff : ContDiffOn ℝ 1 F V :=
    (contDiffOn_trineSpatialResidualLinearCoefficients u.map D).of_le (by simp)
  have hL : LocallyLipschitzOn K' F := by
    intro z hz
    obtain ⟨L, T', hT', hL⟩ := (hDiff.contDiffAt (hV.mem_nhds (hMem hz))).exists_lipschitzOnWith
    exact ⟨L, T', mem_nhdsWithin_of_mem_nhds hT', hL⟩
  obtain ⟨L, hL⟩ := hL.exists_lipschitzOnWith_of_compact hK
  obtain ⟨B, hB₀, hJet⟩ := exists_trineSpatialResidualJet_exp_limit u T hCert hγ hDecay out (ha out)
  refine ⟨((L : ℝ) + 1) * B, mul_pos (by positivity) hB₀, ?_⟩
  filter_upwards [hJet] with s hs
  intro t ht
  have h1 : trineSpatialResidualJetAt u.map T (s, t) ∈ K' := by
    apply Or.inl
    rw [← hb (s,t) ht]
    exact subset_closure (mem_range_self (s,t))
  have h2 : b∞ out t ∈ K' := Or.inr (mem_image_of_mem _ ht)
  let ρ := Real.exp (-γ * |s|)
  have hh := hL.dist_le_mul _ h1 _ h2
  rw [dist_eq_norm, dist_eq_norm] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left (hs t ht) L.property).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (mul_nonneg hB₀.le (Real.exp_nonneg _))))

end JainFirst.Pairwise.TrineAmbient
