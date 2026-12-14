module

public import JainFirst.Validation.OriginalTrinePairSquareHeldCollar
public import JainFirst.Pairwise.NativeTrineCoherentCollarSelected
import JainFirst.Pairwise.NativeTrineCoherentConvergence
import JainFirst.Unconditional.BrokenCollarFullConvergence.Generic
import JainFirst.Unconditional.NativeStripConvergence.SphereCharts
import all JainFirst.Pairwise.NativeTrineCoherentCollar
import all JainFirst.Pairwise.NativeLabelEquiv
import all JainFirst.Pairwise.TrineLowEnergyWeights
import all JainFirst.Floer.StripTopologyCore
import Mathlib.Topology.ContinuousOn

/-! A before-selection cap for the very same retained trine datum,
and the two forward properties of its assigned quotient ray. -/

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

/-- Pass this bound to the original joint selector before fixing the
weight. On its output use any one supplied source family, simultaneously
on its whole broken carrier, without selecting a new datum or weight. -/
theorem exists_retained_pairSquare_collar_cap (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ β > (0 : ℝ), ∀ (K : RetainedInput ε hε hπ), K.weight < β →
      ∀ A : TrineHeightSourceGluingFiniteFamilyData (K.family.data K.parameter) K.weight K.rate,
      ∃ Φ : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse
          (A.source_data b) K.weight_pos.le,
        (∀ b, A.parameter_neck ≤ (Φ b).neck) ∧
        HasUniformOriginalTrinePhysicalSliceInverse A K.weight_pos.le Φ ∧
        ∃ C : TrineCoherentCorrectionFamily A K.weight_pos.le Φ,
          Nonempty (NativeTrineCoherentCollar.CollarFamily C K.weight_pos) := by
  classical
  obtain ⟨κ,hκ,hMiddle⟩ := exists_trineOriginalMiddleCap ε hε hπ
  let γ := Classical.choose (exists_trineHeight_family_uniform_gluingNativeIndex ε hε hπ)
  have hγ : 0 < γ :=
    (Classical.choose_spec (exists_trineHeight_family_uniform_gluingNativeIndex ε hε hπ)).1
  refine ⟨min κ γ,lt_min hκ hγ,?_⟩
  intro K hK A
  let : Finite (TrineHeightBrokenConfigurations (K.family.data K.parameter)) :=
    finite_brokenConfigurations_of_originalLocalPacket ε hε hπ K.family K.parameter K.packet
  choose Φ hΦ using exists_trinePhysicalTwoPhaseSlices_on_original_family A K.weight_pos.le
  have hInv := exists_uniform_trinePhysicalSliceInverse_on_original_family A K.weight_pos.le Φ
    ε hε hπ (K.family.height K.parameter) (K.family.roundEnds K.parameter)
    κ hMiddle (hK.trans_le (min_le_left _ _))
  obtain ⟨C⟩ := exists_trineCoherentCorrectionFamily_of_originalLocalPacket
    ε hε hπ K.rate_pos K.weight_pos K.family K.parameter K.packet A Φ hInv.atOriginalPackets
  exact ⟨Φ,hΦ,hInv,C,NativeTrineCoherentCollar.exists_collarFamily_of_originalLocalPacket
    hε hπ K.packet (hK.trans_le (min_le_right _ _)) C K.weight_pos K.rate_pos⟩

variable {ε : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
  (K : RetainedInput ε hε hπ)
  (i : HamiltonianChord (K.family.data K.parameter) globalTrine globalEquators)

local notation "D" => K.family.data K.parameter

variable {A : TrineHeightSourceGluingFiniteFamilyData
    (K.family.data K.parameter) K.weight K.rate}
  {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) K.weight_pos.le}
  {C : TrineCoherentCorrectionFamily A K.weight_pos.le Csl}
  (H : NativeTrineCoherentCollar.CollarFamily C K.weight_pos)

/-- Continuity is that of the assigned chart, on its original open ray. -/
theorem retained_pairSquare_continuous (b : PairSquare.Broken (nativeLabelChord i)) :
    ContinuousOn (retainedPairSquareGlue K i H b) (Ioi H.neck) := by
  let e := nativeLabelModuliHomeomorph (x := i) (y := i)
  let a := reciprocalNeckHomeomorph H.neck_pos
  let c := retainedPairSquareCarrier K i b
  have he : (fun R : Ioi H.neck ↦ retainedPairSquareGlue K i H b R.val) =
      fun R : Ioi H.neck ↦ e (H.chart c (a.symm R)).val :=
    funext fun R ↦ retained_pairSquare_glue_chart K i H b R.val R.property
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun R : Ioi H.neck ↦ retainedPairSquareGlue K i H b R.val)
  rw [he]
  exact e.continuous.comp (continuous_subtype_val.comp
    ((H.chart c).continuous.comp a.symm.continuous))

/-- As the original necks diverge, the same chart gives the two physical
readings in the prescribed order. Only the quotient labels are restored. -/
theorem retained_pairSquare_converges (b : PairSquare.Broken (nativeLabelChord i))
    (R : ℕ → ℝ) (hr : ∀ n, H.neck < R n) (hR : Tendsto R atTop atTop) :
    retainedPairSquareBroken K i (fun n ↦ retainedPairSquareGlue K i H b (R n)) b := by
  let c := retainedPairSquareCarrier K i b
  let z := c.2.2.1
  let e := nativeLabelModuliHomeomorph (x := i) (y := i)
  let a := reciprocalNeckHomeomorph H.neck_pos
  let t (n : ℕ) := a.symm ⟨R n,hr n⟩
  let d (n : ℕ) := (a (t n)).val
  have hRD : d = R := funext fun n ↦ congrArg Subtype.val (a.apply_symm_apply ⟨R n,hr n⟩)
  have hd : Tendsto d atTop atTop := hRD.symm ▸ hR
  have hN : ∀ n, C.neck ≤ d n :=
    fun n ↦ H.original_neck_le.trans (a (t n)).property.le
  let w (n : ℕ) : {u : Floer.Strip D i i // u.Nonstationary} :=
    ⟨H.nativeStrip c (t n),H.nonstationary c (a (t n))⟩
  let l : {u : Floer.Strip D z i // u.Nonstationary} :=
    ⟨(A.branches c).left.representative,(A.branches c).left.nonstationary⟩
  let r : {u : Floer.Strip D i z // u.Nonstationary} :=
    ⟨(A.branches c).right.representative,(A.branches c).right.nonstationary⟩
  refine ⟨z,c.2.2.2.1,c.2.2.2.2,?_,l,r,(A.branches c).left.point,
    (A.branches c).right.point,w,?_,?_⟩
  · let L := nativeLabelIsolatedHomeomorph (x := z) (y := i)
    let M := nativeLabelIsolatedHomeomorph (x := i) (y := z)
    change b = ⟨b.1,M (M.symm b.2.1),L (L.symm b.2.2)⟩
    rw [M.apply_symm_apply,L.apply_symm_apply]
  · intro n
    change stripPoint D i i (w n) = e.symm (retainedPairSquareGlue K i H b (R n))
    rw [retained_pairSquare_glue_chart K i H b _ (hr n)]
    exact (H.chart_eq_stripPoint c (t n)).symm.trans (e.symm_apply_apply _).symm
  · obtain ⟨jL,jR⟩ := C.physicalJets K.rate_pos K.weight_pos c d hd hN
    refine ⟨fun _ ↦ 0,d,hd,?_,?_⟩
    · intro S hS hSub
      have hL (n : ℕ) (x : ℝ × ℝ) : x + (0 - d n,0) = (x.1 - d n,x.2) :=
        Prod.ext (by change x.1 + (0 - d n) = x.1 - d n; rw [zero_sub,sub_eq_add_neg])
          (add_zero _)
      have hP (n : ℕ) (x : ℝ × ℝ) : x + (0 + d n,0) = (x.1 + d n,x.2) :=
        Prod.ext (congrArg (x.1 + ·) (zero_add (d n))) (add_zero _)
      simp only [hL,hP]
      exact ⟨BrokenCollarFullConvergence.tendstoUniformlyOn_of_chartJets
          NativeStripConvergence.twoPointCharts_trineProduct
          (F := fun n (x : ℝ × ℝ) ↦ stripMap (w n).val.map (x.1 - d n,x.2))
          l.val.smooth.continuousOn jL hS hSub,
        BrokenCollarFullConvergence.tendstoUniformlyOn_of_chartJets
          NativeStripConvergence.twoPointCharts_trineProduct
          (F := fun n (x : ℝ × ℝ) ↦ stripMap (w n).val.map (x.1 + d n,x.2))
          r.val.smooth.continuousOn jR hS hSub⟩
    · have hE : (fun n ↦ (w n).val.energy) = fun _ ↦ l.val.energy + r.val.energy := by
        funext n
        change (H.nativeStrip c (t n)).energy =
          (A.branches c).left.representative.energy + (A.branches c).right.representative.energy
        rw [H.nativeStrip_energy c (t n),(A.branches c).left.energy,(A.branches c).right.energy]
      change Tendsto (fun n ↦ (w n).val.energy) atTop (𝓝 (l.val.energy + r.val.energy))
      rw [hE]
      exact tendsto_const_nhds

end JainFirst.Unconditional.NativeInteriorCharts

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.exists_retained_pairSquare_collar_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.exists_retained_pairSquare_collar_cap

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_continuous

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_converges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.retained_pairSquare_converges
