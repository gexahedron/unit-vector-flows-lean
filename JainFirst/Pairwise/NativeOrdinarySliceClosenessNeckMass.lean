module

public import JainFirst.Pairwise.NativeOrdinarySliceClosenessShiftedMass
public import JainFirst.Unconditional.Gluing.StripBrokenConvergence
import all JainFirst.Floer.StripBreakMassBudget

/-!
Prescribed compact breaking windows and total energy conservation give
the actual local mass bound everywhere on both exteriors and the entire
middle neck. A cofinal subsequence chooses genuinely growing body
windows. This construction will be applied to every bad subsequence
when proving eventual collar coverage.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinarySliceCoverage

open Floer Floer.V4 NativeInterface.V2 StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 180000

local notation "Point" => (ℝ × ℝ)
local notation "CI" => ChordInterval

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {D : StripData (sphereProductForm (Dart E))} {stage : Finset E}
  {input middle output : HamiltonianChord D G.vertexConstraint (edgeStage stage)}

include φ in
/-- A cofinal sequence with growing nominal windows and uniformly
vanishing mass off them, of the actual original native strips. -/
theorem exists_ordinary_broken_neckMass
    (w : ℕ → Strip D input output) (u : Strip D middle output) (v : Strip D input middle)
    (a b : ℕ → ℝ)
    (hsep : Tendsto (fun n ↦ b n - a n) atTop atTop)
    (hWin : ∀ K : Set Point, IsCompact K → K ⊆ Floer.closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z + (a n,0))) (stripMap u.map) atTop K ∧
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z + (b n,0))) (stripMap v.map) atTop K)
    (hE : Tendsto (fun n ↦ (w n).energy) atTop (𝓝 (u.energy+v.energy))) :
    ∃ (τ : ℕ → ℕ) (R : ℕ → ℝ), StrictMono τ ∧ Tendsto R atTop atTop ∧
      (∀ n, a (τ n) + R n ≤ b (τ n) - R n) ∧
      (∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc (-R n) (R n), ∀ t : CI,
        dist ((w (τ n)).slice (s+a (τ n)) t) (u.slice s t) < ε) ∧
      (∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc (-R n) (R n), ∀ t : CI,
        dist ((w (τ n)).slice (s+b (τ n)) t) (v.slice s t) < ε) ∧
      ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ twoLevelRealNeckSet (a (τ n)) (b (τ n)) (R n),
        (∫ z in affineFootprint (s : ℂ) 1 (complexStrip ∩ closedBall 0 2),
          (w (τ n)).complexDensity z) < ε := by
  let L (R : ℝ) (n : ℕ) := ∫ z in affineFootprint (a n : ℂ) 1 (ordinarySliceAccountingBody R),
    (w n).complexDensity z
  let U (R : ℝ) (n : ℕ) := ∫ z in affineFootprint (b n : ℂ) 1 (ordinarySliceAccountingBody R),
    (w n).complexDensity z
  have comps (R ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ s ∈ Icc (-R) R, ∀ t : CI,
        dist ((w n).slice (s+a n) t) (u.slice s t) < ε ∧
        dist ((w n).slice (s+b n) t) (v.slice s t) < ε := by
    let B : Set Point := Icc (-R) R ×ˢ Icc (0 : ℝ) 1
    obtain ⟨hl,hr⟩ := hWin B (isCompact_Icc.prod isCompact_Icc) (fun _ hz ↦ hz.2)
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl ε hε,
      Metric.tendstoUniformlyOn_iff.mp hr ε hε] with n hn hm s hs t
    have hpar : chordParameter t.val = t := projIcc_of_mem zero_le_one t.property
    have e₀ := hn (s,t.val) ⟨hs,t.property⟩
    have e₁ := hm (s,t.val) ⟨hs,t.property⟩
    rw [dist_comm,stripMap,stripMap] at e₀ e₁
    simpa only [Prod.mk_add_mk,add_zero,hpar,Strip.slice,ContinuousMap.curry_apply] using And.intro e₀ e₁
  have hK (R : ℝ) : IsCompact (ordinarySliceAccountingBody R) := isCompact_ordinarySliceAccountingBody R
  have hKS (R : ℝ) : ordinarySliceAccountingBody R ⊆ complexStrip := ordinarySliceAccountingBody_subset_strip R
  obtain ⟨τ,R,hτ,hR,horder,hBodyL,hBodyR,hL,hU⟩ := exists_growing_two_level_body_windows
    (fun n s t ↦ (w n).slice s t) (fun s t ↦ u.slice s t) (fun s t ↦ v.slice s t)
    a b L U (fun R ↦ ∫ z in ordinarySliceAccountingBody R, u.complexDensity z)
    (fun R ↦ ∫ z in ordinarySliceAccountingBody R, v.complexDensity z) u.energy v.energy hsep
    (fun R ε hε ↦ (comps R ε hε).mono fun n hn s hs t ↦ (hn s hs t).1)
    (fun R ε hε ↦ (comps R ε hε).mono fun n hn s hs t ↦ (hn s hs t).2)
    (fun R ↦ tendsto_ordinary_shifted_bodyMass G φ w u a (fun K hK hKS ↦ (hWin K hK hKS).1) _ (hK R) (hKS R))
    (fun R ↦ tendsto_ordinary_shifted_bodyMass G φ w v b (fun K hK hKS ↦ (hWin K hK hKS).2) _ (hK R) (hKS R))
    (tendsto_ordinarySliceAccountingBody_energy G u) (tendsto_ordinarySliceAccountingBody_energy G v)
  let B₁ (n : ℕ) := affineFootprint (a (τ n) : ℂ) 1 (ordinarySliceAccountingBody (R n))
  let B₂ (n : ℕ) := affineFootprint (b (τ n) : ℂ) 1 (ordinarySliceAccountingBody (R n))
  have hs₁ (n : ℕ) := ordinarySliceAccountingBody_shift_subset (a (τ n)) (R n)
  have hs₂ (n : ℕ) := ordinarySliceAccountingBody_shift_subset (b (τ n)) (R n)
  have hdisj : ∀ n, Disjoint (B₁ n) (B₂ n) := by
    intro n
    apply Set.disjoint_left.2
    intro z h₁ h₂
    have hh₁ := (hs₁ n h₁).2
    have hh₂ := (hs₂ n h₂).1
    linarith only [hh₁,hh₂,horder n]
  have hM := Strip.tendsto_mass_compl_two_bodies (w ∘ τ) u v B₁ B₂
    (fun n ↦ (isCompact_affineFootprint (hK (R n)) _ _).measurableSet)
    (fun n ↦ (isCompact_affineFootprint (hK (R n)) _ _).measurableSet)
    (Eventually.of_forall hdisj) (hE.comp hτ.tendsto_atTop) hL hU
  refine ⟨τ,R,hτ,hR,horder,hBodyL,hBodyR,?_⟩
  apply Strip.local_mass_small_of_residual_mass (w ∘ τ) ?_ hM
  filter_upwards [hR.eventually (eventually_ge_atTop (0 : ℝ))] with n hn s hs
  exact (twoLevelNeckWindow_subset_accountingBody_compl hn (horder n) hs).trans
    (compl_subset_compl.mpr (union_subset_union (hs₁ n) (hs₂ n)))

end JainFirst.Pairwise.NativeOrdinarySliceCoverage

/-- info: 'JainFirst.Pairwise.NativeOrdinarySliceCoverage.exists_ordinary_broken_neckMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinarySliceCoverage.exists_ordinary_broken_neckMass
