module

public import JainFirst.Validation.OriginalTrinePairSquareTwoLevels
public import JainFirst.Pairwise.NativeTrineCoherentCollar
import JainFirst.Pairwise.NativeTrineSliceClosenessQuotient
import JainFirst.Unconditional.NativeStripConvergence.FaceReading
import JainFirst.Unconditional.NativeInteriorCharts.RetainedTrineStratum
import JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Profiles
import JainFirst.Pairwise.TrineHeightCriticalWeight
import all JainFirst.Pairwise.NativeTrineCoherentCollar
import all JainFirst.Pairwise.NativeLabelEquiv
import all JainFirst.Pairwise.TrineLowEnergyWeights
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Floer.StripQuotientClass
import Mathlib.Topology.Homeomorph.Lemmas

/-! Read the original assigned local-S collar in the diagonal native
labels. Keep its actual intermediate chord, two prescribed quotient
points, recovery strip, selected weight and integral relative class. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeInteriorCharts

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 NativeTrineIndexTwoBreaking
  JainFirst.Unconditional.Gluing JainFirst.Unconditional.TrineCoherentCorrections
  JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.NativeTorusWeights
  JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
  JainFirst.Analysis.NativeCoherentBrokenCollar

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 512

variable {ε : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
  (K : RetainedInput ε hε hπ)
  (i : HamiltonianChord (K.family.data K.parameter) globalTrine globalEquators)

local notation "D" => K.family.data K.parameter
local notation "Y" => Floer.StripModuli (nativeLabelChord i) (nativeLabelChord i)

/-- Invert only the boundary notation. In the coherent carrier the
output-side strip is first, whereas the native pair is chronological. -/
def retainedPairSquareCarrier (b : PairSquare.Broken (nativeLabelChord i)) :
    TrineHeightBrokenConfigurations D :=
  let z : HamiltonianChord D globalTrine globalEquators := nativeLabelChordEquiv.symm b.1
  ⟨i,i,z,(nativeLabelIsolatedHomeomorph (x := z) (y := i)).symm b.2.2,
    (nativeLabelIsolatedHomeomorph (x := i) (y := z)).symm b.2.1⟩

variable {A : TrineHeightSourceGluingFiniteFamilyData
    (K.family.data K.parameter) K.weight K.rate}
  {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) K.weight_pos.le}
  {C : TrineCoherentCorrectionFamily A K.weight_pos.le Csl}
  (H : NativeTrineCoherentCollar.CollarFamily C K.weight_pos)

/-- The given chart pulled back by reciprocal neck. The unused complement
of the open ray is assigned one point of the very same chart. -/
def retainedPairSquareGlue (b : PairSquare.Broken (nativeLabelChord i)) (R : ℝ) : Y :=
  let r : Ioi H.neck :=
    if h : H.neck < R then ⟨R,h⟩ else ⟨H.neck + 1,lt_add_of_pos_right _ zero_lt_one⟩
  nativeLabelModuliHomeomorph (x := i) (y := i)
    (H.chart (retainedPairSquareCarrier K i b) ((reciprocalNeckHomeomorph H.neck_pos).symm r)).val

theorem retained_pairSquare_glue_chart (b : PairSquare.Broken (nativeLabelChord i))
    (R : ℝ) (hR : H.neck < R) :
    retainedPairSquareGlue K i H b R = nativeLabelModuliHomeomorph (x := i) (y := i)
      (H.chart (retainedPairSquareCarrier K i b)
        ((reciprocalNeckHomeomorph H.neck_pos).symm ⟨R,hR⟩)).val := by
  unfold retainedPairSquareGlue
  rw [dite_eq_left hR]

/-- The recovery field: read the full state index of this recovered
representative using the open chart itself, and transport its exact class. -/
theorem retained_pairSquare_recovery (b : PairSquare.Broken (nativeLabelChord i))
    (R : ℝ) (hR : H.neck < R) :
    retainedPairSquareIndexTwo K i (retainedPairSquareGlue K i H b R) ∧
      (retainedPairSquareGlue K i H b R).polygonClass = PairSquare.total b := by
  let c := retainedPairSquareCarrier K i b
  let z := c.2.2.1
  let t := (reciprocalNeckHomeomorph H.neck_pos).symm ⟨R,hR⟩
  let u : {v : Floer.Strip D i i // v.Nonstationary} :=
    ⟨H.nativeStrip c t,H.nonstationary c (reciprocalNeckHomeomorph H.neck_pos t)⟩
  let l : {v : Floer.Strip D z i // v.Nonstationary} :=
    ⟨(A.branches c).left.representative,(A.branches c).left.nonstationary⟩
  let r : {v : Floer.Strip D i z // v.Nonstationary} :=
    ⟨(A.branches c).right.representative,(A.branches c).right.nonstationary⟩
  have hu : (H.chart c t).val = stripPoint D i i u := H.chart_eq_stripPoint c t
  rw [retained_pairSquare_glue_chart K i H b R hR]
  change retainedPairSquareIndexTwo K i (nativeLabelModuliHomeomorph (x := i) (y := i)
    (H.chart c t).val) ∧ (nativeLabelModuliHomeomorph (x := i) (y := i)
      (H.chart c t).val).polygonClass = PairSquare.total b
  rw [hu]
  constructor
  · refine ⟨u,rfl,?_⟩
    have hm := (H.chart c t).property
    rw [hu] at hm
    obtain ⟨T,hCert,hIndex⟩ := (retained_trine_representative_localInterval_iff_index_two
      K.family K.parameter K.packet u (H.open_image c) hm).1
      ⟨univ,univ_mem,Ioo (0 : ℝ) (1 / H.neck),isOpen_Ioo,
        ⟨(Homeomorph.Set.univ _).trans (H.chart c).symm⟩⟩
    exact local_index_eq_of_certified K u.val T 2 hCert hIndex
  · let L := nativeLabelIsolatedHomeomorph (x := z) (y := i)
    let M := nativeLabelIsolatedHomeomorph (x := i) (y := z)
    have hl : stripPoint D z i l = (L.symm b.2.2).val := (A.branches c).left.point
    have hr : stripPoint D i z r = (M.symm b.2.1).val := (A.branches c).right.point
    have hl' : nativeLabelModuliHomeomorph (stripPoint D z i l) = b.2.2.val :=
      (congrArg (nativeLabelModuliHomeomorph (x := z) (y := i)) hl).trans
        (congrArg Subtype.val (L.apply_symm_apply b.2.2))
    have hr' : nativeLabelModuliHomeomorph (stripPoint D i z r) = b.2.1.val :=
      (congrArg (nativeLabelModuliHomeomorph (x := i) (y := z)) hr).trans
        (congrArg Subtype.val (M.apply_symm_apply b.2.1))
    have read {x y : HamiltonianChord D globalTrine globalEquators}
        (w : {v : Floer.Strip D x y // v.Nonstationary}) :
        (nativeLabelModuliHomeomorph (stripPoint D x y w)).polygonClass =
          trineGlobalClassToNative w.val.polygonClass :=
      (trineGlobalClassToNative_strip w.val).symm
    have hc : u.val.polygonClass = l.val.polygonClass + r.val.polygonClass :=
      H.nativeStrip_class c t
    rw [PairSquare.total,← hr',← hl',read u,read r,read l,
      add_comm (trineGlobalClassToNative r.val.polygonClass)
        (trineGlobalClassToNative l.val.polygonClass),hc]
    exact trineGlobalClassToNative.hom.map_add _ _

/-- Every broken reading enters this original chart past any prescribed
lower bound. Only the two limit representatives are changed by translation. -/
theorem retained_pairSquare_covers (s : ℕ → Y) (b : PairSquare.Broken (nativeLabelChord i))
    (hs : retainedPairSquareBroken K i s b) (T : ℝ) :
    ∀ᶠ n in atTop, ∃ R, H.neck < R ∧ T < R ∧ retainedPairSquareGlue K i H b R = s n := by
  obtain ⟨z,q₀,q₁,rfl,l,r,hl,hr,hB⟩ := hs
  let L := nativeLabelIsolatedHomeomorph (x := z) (y := i)
  let M := nativeLabelIsolatedHomeomorph (x := i) (y := z)
  let b : PairSquare.Broken (nativeLabelChord i) := ⟨nativeLabelChord z,M q₁,L q₀⟩
  let c := retainedPairSquareCarrier K i b
  let e := nativeLabelModuliHomeomorph (x := i) (y := i)
  let l' : {v : Floer.Strip D z i // v.Nonstationary} :=
    ⟨(A.branches c).left.representative,(A.branches c).left.nonstationary⟩
  let r' : {v : Floer.Strip D i z // v.Nonstationary} :=
    ⟨(A.branches c).right.representative,(A.branches c).right.nonstationary⟩
  have hl' : stripPoint D z i l' = (L.symm (L q₀)).val := (A.branches c).left.point
  have hr' : stripPoint D i z r' = (M.symm (M q₁)).val := (A.branches c).right.point
  have hb := NativeStripConvergence.moduliBrokenConverges_of_stripPoint_eq
    (u := l) (v := r) (u' := l') (v' := r') hB
    (hl'.trans ((congrArg Subtype.val (L.symm_apply_apply q₀)).trans hl.symm))
    (hr'.trans ((congrArg Subtype.val (M.symm_apply_apply q₁)).trans hr.symm))
  filter_upwards [eventually_trine_chart_of_moduliBrokenConverges H c K.packet
    (fun n ↦ e.symm (s n)) hb T] with n hn
  obtain ⟨t,ht,he⟩ := hn
  let a := reciprocalNeckHomeomorph H.neck_pos
  refine ⟨(a t).val,(a t).property,ht,?_⟩
  change retainedPairSquareGlue K i H b (a t).val = s n
  rw [retained_pairSquare_glue_chart K i H b _ (a t).property]
  change e (H.chart c (a.symm (a t))).val = s n
  rw [a.symm_apply_apply]
  exact (congrArg e he).trans (e.apply_symm_apply _)

end JainFirst.Unconditional.NativeInteriorCharts

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_glue_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_glue_chart

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_recovery

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_covers
