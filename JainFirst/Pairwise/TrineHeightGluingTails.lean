module

public import JainFirst.Pairwise.TrineHeightTailC1
public import JainFirst.Pairwise.TrineHeightStationaryLocal
public import JainFirst.StripGluingChartBounds
import all JainFirst.Pairwise.TrineHeightTailC1
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Strip

/-!
# Common physical tail data for prescribed-height trine pregluing

The decay rate is chosen before the compatible datum. Both ends of any
matching pair are read in one prescribed centered chart. Local roundness
at the middle chord supplies an actual closed coordinate ball on which
the reverse-flow equation is the round equation.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "P" => TrineProduct
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "hω" => isSymplectic_trineProductForm
local notation "J₀" => triangleProductStructure
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ, Fibre) P Fibre ∞

/-- A real coordinate ball at the selected middle chord stays inside the
region where the actual pulled equation equals the round equation. -/
theorem exists_trineHeight_gluing_round_ball
    (D : StripData trineProductForm) (ε : ℝ)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Width, ∀ p ∈ U₀,
        ∀ v : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t, p) v = J₀ p v)
    (middle : HamiltonianChord D globalTrine globalEquators)
    (ψ : Chart) (hx : middle.val chordStart ∈ ψ.source)
    (hzero : ψ (middle.val chordStart) = 0) :
    ∃ r > (0 : ℝ), closedBall (0 : Fibre) r ⊆ ψ.target ∧
      ∀ t ∈ Width, ∀ y ∈ closedBall (0 : Fibre) r, ∀ w : Fibre,
        chordFlowPulledStructure D (hω).isNondegenerate (ψ.symm y) t w =
          (J₀).toEndomorphism (ψ.symm y) w := by
  obtain ⟨b, hb⟩ := (prescribedHeightChord_bijective D ε hH hε hπ).surjective middle
  have hMiddle : middle.val chordStart = globalArcEndPoint b.1 b.2 :=
    congrArg (fun c : HamiltonianChord D globalTrine globalEquators ↦ c.val chordStart) hb.symm
  obtain ⟨U, hU, hpU, hJU⟩ := hRound b
  let W : Set P := {x | ∀ t ∈ Width, chordFlow D 0 t x ∈ U}
  have hW : IsOpen W := isOpen_trineChordFlow_neighbourhood D hU
  have hxW : middle.val chordStart ∈ W := by
    intro t _
    rw [hMiddle, prescribedHeight_chordFlow D ε hH, trineInterpolatedFlow_endpoint]
    exact hpU
  have hZeroTarget : (0 : Fibre) ∈ ψ.target := hzero ▸ ψ.map_source hx
  have hInv : ψ.symm 0 = middle.val chordStart := by
    rw [← hzero]
    exact ψ.toPartialEquiv.left_inv hx
  have hOpen : IsOpen (ψ.target ∩ ψ.symm ⁻¹' W) :=
    ψ.symm.contMDiffOn.continuousOn.isOpen_inter_preimage ψ.open_target hW
  have hCenter : (0 : Fibre) ∈ ψ.target ∩ ψ.symm ⁻¹' W := by
    refine ⟨hZeroTarget, ?_⟩
    change ψ.symm 0 ∈ W
    rwa [hInv]
  obtain ⟨ρ, hρ, hBall⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hCenter)
  have hClose : closedBall (0 : Fibre) (ρ / 2) ⊆ ψ.target ∩ ψ.symm ⁻¹' W :=
    (closedBall_subset_ball (half_lt_self hρ)).trans hBall
  refine ⟨ρ / 2, half_pos hρ, fun y hy ↦ (hClose hy).1, ?_⟩
  intro t ht y hy w
  have hFlow : chordFlow D 0 t (ψ.symm y) ∈ U := (hClose hy).2 t ht
  let e := chordFlowTangentTransport D (hω).isNondegenerate (ψ.symm y) t
  change e.symm (D.complexStructure.tangentEndomorphism
    (t, chordFlow D 0 t (ψ.symm y)) (e w)) = (J₀).toEndomorphism (ψ.symm y) w
  rw [hJU t ht _ hFlow]
  have hE (v : TangentSpace I₃ (ψ.symm y)) :
      e v = mfderiv I₃ I₃ (chordFlow D 0 t) (ψ.symm y) v :=
    chordFlowTangentTransport_apply D (hω).isNondegenerate (ψ.symm y) t v
  have hComm : J₀ (chordFlow D 0 t (ψ.symm y)) (e w) = e (J₀ (ψ.symm y) w) := by
    rw [hE, hE]
    exact prescribedHeight_chordFlow_roundStructure D ε hH 0 t (ψ.symm y) w
  rw [hComm, e.symm_apply_apply]

/-- One positive rate works before the datum and every matching pair.
Only the multiplicative constant depends on the strips and the prescribed
common chart. Decay and both closed boundary derivatives are conclusions. -/
theorem exists_trineHeight_uniform_gluingTailC1
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Width, ∀ p ∈ U₀,
          ∀ v : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) v = J₀ p v)
      (input middle output : HamiltonianChord D globalTrine globalEquators)
      (u : Strip D middle output) (v : Strip D input middle)
      (ψ : Chart), middle.val chordStart ∈ ψ.source → ψ (middle.val chordStart) = 0 →
      ∃ K > (0 : ℝ),
        (∀ᶠ s in atTop, ∀ t ∈ Width, (stripMap (chordFlowStraightenedMap (hω).isNondegenerate u)) (s, t) ∈ ψ.source ∧
          ‖ψ ((stripMap (chordFlowStraightenedMap (hω).isNondegenerate u)) (s, t))‖ +
            ‖fderivWithin ℝ (ψ ∘ (stripMap (chordFlowStraightenedMap (hω).isNondegenerate u))) Floer.closedStrip (s, t)‖ ≤
              K * Real.exp (-(κ * s))) ∧
        (∀ᶠ s in atBot, ∀ t ∈ Width, (stripMap (chordFlowStraightenedMap (hω).isNondegenerate v)) (s, t) ∈ ψ.source ∧
          ‖ψ ((stripMap (chordFlowStraightenedMap (hω).isNondegenerate v)) (s, t))‖ +
            ‖fderivWithin ℝ (ψ ∘ (stripMap (chordFlowStraightenedMap (hω).isNondegenerate v))) Floer.closedStrip (s, t)‖ ≤
              K * Real.exp (κ * s)) := by
  obtain ⟨γ, hγ, hC1⟩ := exists_trineHeight_uniform_C1 ε hε hπ
  let κ := γ / 2
  have hκ : 0 < κ := half_pos hγ
  have hκγ : κ < γ := half_lt_self hγ
  refine ⟨κ, hκ, fun D hH hRound input middle output u v ψ hx hzero ↦ ?_⟩
  obtain ⟨b, hb⟩ := (prescribedHeightChord_bijective D ε hH hε hπ).surjective middle
  have hMiddle : middle.val chordStart = globalArcEndPoint b.1 b.2 :=
    congrArg (fun c : HamiltonianChord D globalTrine globalEquators ↦ c.val chordStart) hb.symm
  obtain ⟨χ, hχ, hχ₀, hCu⟩ := hC1 b false
  obtain ⟨η, hη, hη₀, hCv⟩ := hC1 b true
  obtain ⟨Ku, hKu, hU⟩ := hCu D hH hRound middle output u hMiddle κ hκ hκγ
  obtain ⟨Kv, hKv, hV⟩ := hCv D hH hRound input middle v hMiddle κ hκ hκγ
  have hχm : middle.val chordStart ∈ χ.source := hMiddle.symm ▸ hχ
  have hηm : middle.val chordStart ∈ η.source := hMiddle.symm ▸ hη
  have hχm₀ : χ (middle.val chordStart) = 0 := by rw [hMiddle]; exact hχ₀
  have hηm₀ : η (middle.val chordStart) = 0 := by rw [hMiddle]; exact hη₀
  have hb : Band ⊆ Floer.closedStrip := fun _ hz ↦ hz.2
  have hUS := ((chordFlowStraightenedMap_smooth (hω).isNondegenerate u).of_le (by simp : 1 ≤ ∞)).mono hb
  have hVS := ((chordFlowStraightenedMap_smooth (hω).isNondegenerate v).of_le (by simp : 1 ≤ ∞)).mono hb
  have hUl := chordFlowStraightened_tendsto_end hω u false
  have hVl := chordFlowStraightened_tendsto_end hω v true
  obtain ⟨Bu, hBu, hBu'⟩ := StripGluing.exists_exp_end_bound_changeChart
    χ ψ hχm hx hχm₀ hzero hUS hUl hKu (fun s ↦ -κ * |s|)
    (hU.mono fun _ hs t ht ↦ (hs t ht).2)
  obtain ⟨Bv, hBv, hBv'⟩ := StripGluing.exists_exp_end_bound_changeChart
    η ψ hηm hx hηm₀ hzero hVS hVl hKv (fun s ↦ -κ * |s|)
    (hV.mono fun _ hs t ht ↦ (hs t ht).2)
  have hEq : Band = Floer.closedStrip := le_antisymm hb (fun _ hz ↦ ⟨mem_univ _, hz⟩)
  refine ⟨max Bu Bv, hBu.trans_le (le_max_left _ _), ?_, ?_⟩
  · filter_upwards [hBu', eventually_ge_atTop (0 : ℝ)] with s hs hnon t ht
    refine ⟨(hs t ht).1, ?_⟩
    have h := (hs t ht).2.trans (mul_le_mul_of_nonneg_right (le_max_left Bu Bv) (Real.exp_nonneg _))
    simpa only [hEq, abs_of_nonneg hnon, neg_mul] using h
  · filter_upwards [hBv', eventually_le_atBot (0 : ℝ)] with s hs hnon t ht
    refine ⟨(hs t ht).1, ?_⟩
    have h := (hs t ht).2.trans (mul_le_mul_of_nonneg_right (le_max_right Bu Bv) (Real.exp_nonneg _))
    simpa only [hEq, abs_of_nonpos hnon, neg_mul_neg] using h

end JainFirst.Pairwise.TrineAmbient
