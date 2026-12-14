module

public import JainFirst.Validation.OriginalTrinePairSquareCharts
public import JainFirst.Pairwise.TrineHeightSingleSelectedConvergence
import JainFirst.Pairwise.TrineHeightCriticalWeight
import JainFirst.Unconditional.NativeInteriorCharts.RetainedTrineStratum
import JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Profiles
import all JainFirst.Pairwise.NativeLabelEquiv
import all JainFirst.Pairwise.TrineLowEnergyWeights
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Floer.StripQuotientClass

/-! One empty-concentration level in the diagonal square.  Keep the given
representatives and extraction; the only further subsequence is the one
from the native whole-strip convergence theorem. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeInteriorCharts

open Floer Floer.V4 NativeInterface.V2 NativeTrineIndexTwoBreaking
  JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.NativeTorusWeights

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5900000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000

variable {ε : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
  (K : RetainedInput ε hε hπ)
  (i : HamiltonianChord (K.family.data K.parameter) globalTrine globalEquators)

local notation "D" => K.family.data K.parameter
local notation "N" => Subtype (fun u : Floer.Strip D i i ↦ Floer.Strip.Nonstationary u)
local notation "Y" => Floer.StripModuli (nativeLabelChord i) (nativeLabelChord i)

/-- The one-profile alternative lands in the *same* native signed class
and the original index-two stratum. The open global class of the limit
provides a sampled representative for the retained finite-chain index law.
There is no identification or injectivity hypothesis on the two groups. -/
theorem retained_pairSquare_one_level
    (A : NativeInterface.RelativeClass nativeLabels)
    (seq : ℕ → PairSquare.Fibre (retainedPairSquareIndexTwo K i)
      (fun q ↦ q.polygonClass) A)
    (u : ℕ → N)
    (hu : ∀ n, nativeLabelModuliHomeomorph (stripPoint D i i (u n)) = (seq n).val ∧
      K.localSystem.index (u n).val = 2)
    (σ : ℕ → ℕ) (c : Fin 1 → ℕ → ℝ) {χ : ℝ}
    (p : ∀ j, TrineSelectedStripProfile (fun n ↦ (u (σ n)).val) (c j) χ)
    (hσ : StrictMono σ)
    (hSmall : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ j, R ≤ |s - c j n|) → (u (σ n)).val.longitudinalWindowMass s 2 < η)
    (hZ : ∀ j, (p j).concentration = ∅) :
    ∃ β : ℕ → ℕ, StrictMono β ∧ StrictMono (σ ∘ β) ∧
      ∃ x, Tendsto (seq ∘ (σ ∘ β)) atTop (𝓝 x) := by
  let e : Floer.StripModuli i i ≃ₜ Y := nativeLabelModuliHomeomorph
  have read (w : N) : (e (stripPoint D i i w)).polygonClass =
      trineGlobalClassToNative w.val.polygonClass :=
    (trineGlobalClassToNative_strip w.val).symm
  obtain ⟨hE,hNon⟩ := source_energy_and_nonstationarity K (fun n ↦ (u n).val)
    (fun n ↦ ⟨K.localSystem.transport (u n).val,K.localSystem.certified (u n).val,
      (hu n).2 ▸ K.localSystem.hasIndex (u n).val⟩)
  have hTail : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      R ≤ |s - c 0 n| → (u (σ n)).val.longitudinalWindowMass s 2 < η := by
    intro η hη
    obtain ⟨R,hR,h⟩ := hSmall η hη
    refine ⟨R,hR,h.mono ?_⟩
    intro n hn s hs
    apply hn s
    intro j
    rw [Subsingleton.elim j 0]
    exact hs
  obtain ⟨β,v,hv,hβ,_,_,hq⟩ :=
    exists_prescribedHeight_singleSelected_tendsto_quotient ε D (K.family.height K.parameter)
      hε hπ (p 0) (fun n ↦ (hE (σ n)).le) (fun n ↦ hNon (σ n)) (hZ 0) hTail
  have ho := isOpen_retained_trine_native_class_subspace K.family K.parameter i i v.polygonClass
  have hm := (stripPoint_mem_retained_trine_native_class_subspace
    K.family K.parameter i i v.polygonClass ⟨v,hv⟩).2 rfl
  have hit : ∀ᶠ n in atTop, stripPoint D i i (u (σ (β n))) ∈
      retained_trine_native_class_subspace K.family K.parameter i i v.polygonClass :=
    hq.eventually_mem (ho.mem_nhds hm)
  obtain ⟨n,hn⟩ := hit.exists
  let m := σ (β n)
  have hc : (u m).val.polygonClass = v.polygonClass :=
    (stripPoint_mem_retained_trine_native_class_subspace
      K.family K.parameter i i v.polygonClass (u m)).1 hn
  have hclass : (e (stripPoint D i i ⟨v,hv⟩)).polygonClass = A := by
    rw [read ⟨v,hv⟩, ← hc, ← read (u m)]
    exact (congrArg (fun q : Y ↦ q.polygonClass) (hu m).1).trans (seq m).property.2
  have hindex : K.localSystem.index v = 2 := by
    obtain ⟨_,_,_,_,_,hAdd,_⟩ := K.packet
    have h := hAdd i i (u m).val (K.localSystem.transport (u m).val)
      (K.localSystem.index (u m).val) (K.localSystem.certified (u m).val)
      (K.localSystem.hasIndex (u m).val)
      0 (fun _ ↦ i) (fun _ ↦ i) (fun _ ↦ v)
      (fun _ ↦ K.localSystem.transport v) (fun _ ↦ K.localSystem.index v)
      (fun _ ↦ K.localSystem.certified v) (fun _ ↦ K.localSystem.hasIndex v)
      rfl (fun j ↦ j.elim0) rfl (by
        change (u m).val.polygonClass = ∑ _j : Fin 1, v.polygonClass
        rw [Fin.sum_univ_one]
        exact hc)
    change K.localSystem.index (u m).val = ∑ _j : Fin 1, K.localSystem.index v at h
    rw [Fin.sum_univ_one] at h
    exact h.symm.trans (hu m).2
  refine ⟨β,hβ,hσ.comp hβ,⟨e (stripPoint D i i ⟨v,hv⟩),⟨⟨⟨v,hv⟩,rfl,hindex⟩,hclass⟩⟩,?_⟩
  rw [tendsto_subtype_rng]
  exact ((e.continuous.tendsto _).comp hq).congr fun j ↦ (hu (σ (β j))).1

end JainFirst.Unconditional.NativeInteriorCharts

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_one_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_one_level
