module

public import JainFirst.Validation.OriginalTrinePairSquareCharts
public import JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Breaking
public import JainFirst.Unconditional.Gluing.M1Reduction
import JainFirst.Pairwise.TrineHeightCriticalWeight
import all JainFirst.Pairwise.NativeLabelEquiv
import all JainFirst.Pairwise.TrineLowEnergyWeights
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Floer.StripQuotientClass
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Tactic.Ring

/-! Two occupied levels without concentration, in the original selected
trine family. Physical readings are left then right. The native broken tag
is chronological, hence right then left, with the full middle chord. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeInteriorCharts

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 NativeTrineIndexTwoBreaking
  JainFirst.Unconditional.Gluing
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

/-- The native quotient reading of a broken tag, with no preselected
collar representatives or assumption about the class of a broken pair. -/
def retainedPairSquareBroken (s : ℕ → Y)
    (b : PairSquare.Broken (nativeLabelChord i)) : Prop :=
  ∃ (z : HamiltonianChord D globalTrine globalEquators)
    (q₀ : IsolatedStrip z i) (q₁ : IsolatedStrip i z),
    b = ⟨nativeLabelChord z,nativeLabelIsolatedHomeomorph q₁,
      nativeLabelIsolatedHomeomorph q₀⟩ ∧
    ∃ (l : {w : Floer.Strip D z i // w.Nonstationary})
      (r : {w : Floer.Strip D i z // w.Nonstationary}),
      stripPoint D z i l = q₀.val ∧ stripPoint D i z r = q₁.val ∧
      ModuliBrokenConverges D
        (fun n ↦ (nativeLabelModuliHomeomorph (x := i) (y := i)).symm (s n)) l.val r.val

/-- At exactly two empty-concentration levels, retain the original
subsequence, actual quotient representatives, and entire integral class.
The order swap is made only when forming the native chronological tag. -/
theorem retained_pairSquare_two_levels
    (A : NativeInterface.RelativeClass nativeLabels)
    (seq : ℕ → PairSquare.Fibre (retainedPairSquareIndexTwo K i)
      (fun q ↦ q.polygonClass) A)
    (u : ℕ → N)
    (hu : ∀ n, nativeLabelModuliHomeomorph (stripPoint D i i (u n)) = (seq n).val ∧
      K.localSystem.index (u n).val = 2)
    (σ : ℕ → ℕ) (c : Fin 2 → ℕ → ℝ) {χ : ℝ}
    (p : ∀ j, TrineSelectedStripProfile (fun n ↦ (u (σ n)).val) (c j) χ)
    (hσ : StrictMono σ)
    (hOrder : ∀ j k, j < k → Tendsto (fun n ↦ c k n - c j n) atTop atTop)
    (hSmall : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∀ j, R ≤ |s - c j n|) → (u (σ n)).val.longitudinalWindowMass s 2 < η)
    (hZ : ∀ j, (p j).concentration = ∅) :
    ∃ b, retainedPairSquareBroken K i (fun n ↦ (seq (σ n)).val) b ∧
      PairSquare.total b = A := by
  obtain ⟨B⟩ := exists_selectedBreaking K (fun n ↦ (u n).val)
    (fun n ↦ ⟨K.localSystem.transport (u n).val,K.localSystem.certified (u n).val,
      (hu n).2 ▸ K.localSystem.hasIndex (u n).val⟩) σ c p hσ hOrder hSmall hZ
  have retarget (j : Fin 2) (a b : HamiltonianChord D globalTrine globalEquators)
      (ha : B.chord j.succ = a) (hb : B.chord j.castSucc = b) :
      ∃ w : {v : Floer.Strip D a b // v.Nonstationary},
        IsOpen ({stripPoint D a b w} : Set (Floer.StripModuli a b)) ∧
        w.val.map = (B.level j).map ∧ w.val.energy = (B.level j).energy ∧
        w.val.polygonClass = (B.level j).polygonClass := by
    subst a
    subst b
    exact ⟨⟨B.level j,B.nonstationary j⟩,B.isolated rfl j,rfl,rfl,rfl⟩
  let z := B.chord 1
  obtain ⟨l,hl,hlm,hle,hlc⟩ := retarget 0 z i rfl B.output_eq
  obtain ⟨r,hr,hrm,hre,hrc⟩ := retarget 1 i z B.input_eq rfl
  let q₀ : IsolatedStrip z i := ⟨stripPoint D z i l,hl⟩
  let q₁ : IsolatedStrip i z := ⟨stripPoint D i z r,hr⟩
  let b : PairSquare.Broken (nativeLabelChord i) :=
    ⟨nativeLabelChord z,nativeLabelIsolatedHomeomorph q₁,nativeLabelIsolatedHomeomorph q₀⟩
  refine ⟨b,⟨z,q₀,q₁,rfl,l,r,rfl,rfl,fun n ↦ u (σ n),?_,?_⟩,?_⟩
  · intro n
    let e : Floer.StripModuli i i ≃ₜ Y := nativeLabelModuliHomeomorph
    exact (e.symm_apply_apply _).symm.trans (congrArg e.symm (hu (σ n)).1)
  · let a (n : ℕ) := (c 0 n + c 1 n) / 2
    let d (n : ℕ) := (c 1 n - c 0 n) / 2
    have hL (n : ℕ) (x : ℝ × ℝ) : x + (a n - d n,0) = (x.1 + c 0 n,x.2) := by
      rw [show a n - d n = c 0 n by dsimp [a,d]; ring]
      exact Prod.ext rfl (add_zero _)
    have hR (n : ℕ) (x : ℝ × ℝ) : x + (a n + d n,0) = (x.1 + c 1 n,x.2) := by
      rw [show a n + d n = c 1 n by dsimp [a,d]; ring]
      exact Prod.ext rfl (add_zero _)
    refine ⟨a,d,(B.separated 0 1 (by decide)).atTop_div_const two_pos,?_,?_⟩
    · intro S hS hSub
      simp only [hL,hR,hlm,hrm]
      exact ⟨(tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hS).1
          ((B.smooth_at_centres 0).1.mono hSub),
        (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hS).1
          ((B.smooth_at_centres 1).1.mono hSub)⟩
    · have h := B.energy_sum
      rw [Fin.sum_univ_two] at h
      rw [hle,hre,h]
      exact (tendsto_const_nhds :
        Tendsto (fun _ : ℕ ↦ (u 0).val.energy) atTop (𝓝 (u 0).val.energy)).congr
          fun n ↦ (B.source_energy (σ n)).symm
  · have read {x y : HamiltonianChord D globalTrine globalEquators}
        (w : {v : Floer.Strip D x y // v.Nonstationary}) :
        (nativeLabelModuliHomeomorph (stripPoint D x y w)).polygonClass =
          trineGlobalClassToNative w.val.polygonClass :=
      (trineGlobalClassToNative_strip w.val).symm
    obtain ⟨n,hn⟩ := B.class_conservation.exists
    rw [Fin.sum_univ_two] at hn
    have hA : trineGlobalClassToNative (u (σ n)).val.polygonClass = A :=
      (read (u (σ n))).symm.trans
        ((congrArg (fun q : Y ↦ q.polygonClass) (hu (σ n)).1).trans (seq (σ n)).property.2)
    change (nativeLabelModuliHomeomorph (stripPoint D i z r)).polygonClass +
      (nativeLabelModuliHomeomorph (stripPoint D z i l)).polygonClass = A
    rw [read r,read l,hrc,hlc,add_comm]
    rw [hn] at hA
    exact (trineGlobalClassToNative.hom.map_add _ _).symm.trans hA

end JainFirst.Unconditional.NativeInteriorCharts

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_two_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_two_levels
