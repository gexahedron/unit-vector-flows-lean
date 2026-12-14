module

public import JainFirst.Validation.OriginalTrinePairSquareHeldRay
import JainFirst.Validation.OriginalTrinePairSquareInterior
import JainFirst.Validation.OriginalTrinePairSquareOneLevel
import JainFirst.Validation.OriginalTrinePairSquareReadingSeparation
import JainFirst.Validation.OriginalTrinePairSquareDisc
import JainFirst.Pairwise.TrineHeightCriticalDiscSelection
import JainFirst.Pairwise.TrineHeightCriticalEnergyCompactnessBudget
import JainFirst.Pairwise.TrineHeightSelectedConcentrationBudgetChain
import JainFirst.Unconditional.NativeTrineIndexTwoBreaking.Profiles
import JainFirst.Floer.HamiltonianStationaryStripCore
import all JainFirst.Pairwise.NativeLabelEquiv
import all JainFirst.Pairwise.TrineLowEnergyWeights
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Floer.StripQuotientClass

/-! All native fixed-end square fields at one retained local-S packet.
The bound is passed into the original selector before the weight is
fixed. One coherent collar family works for every diagonal chord. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeInteriorCharts

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 NativeTrineIndexTwoBreaking
  JainFirst.Unconditional.TrineCoherentCorrections
  JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.NativeTorusWeights
  JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 512

/-- The family, parameter, rate, positive weight, local index system and
relative law all belong to K. The family of rays is supplied once from
its original source data. No compactification or count identity is input. -/
theorem exists_retained_pairSquare_ends (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ β > (0 : ℝ), ∀ (K : RetainedInput ε hε hπ), K.weight < β →
      ∃ (A : TrineHeightSourceGluingFiniteFamilyData (K.family.data K.parameter) K.weight K.rate)
        (Φ : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse
          (A.source_data b) K.weight_pos.le),
        (∀ b, A.parameter_neck ≤ (Φ b).neck) ∧
        HasUniformOriginalTrinePhysicalSliceInverse A K.weight_pos.le Φ ∧
        ∃ (C : TrineCoherentCorrectionFamily A K.weight_pos.le Φ)
          (H : NativeTrineCoherentCollar.CollarFamily C K.weight_pos),
          ∀ i : HamiltonianChord (K.family.data K.parameter) globalTrine globalEquators,
          ∃ E : PairSquare.Ends (retainedPairSquareIndexTwo K i)
            (fun q ↦ q.polygonClass) (PairSquare.total (a := nativeLabelChord i)) PairSquare.Minimal,
            E.broken = retainedPairSquareBroken K i ∧ E.neck = (fun _ ↦ H.neck) ∧
            E.glue = retainedPairSquareGlue K i H := by
  classical
  obtain ⟨β,hβ,hCollar⟩ := exists_retained_pairSquare_collar_cap ε hε hπ
  refine ⟨β,hβ,?_⟩
  intro K hK
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,⟨A⟩,_⟩ := K.packet
  obtain ⟨Φ,hΦ,hInv,C,⟨H⟩⟩ := hCollar K hK A
  refine ⟨A,Φ,hΦ,hInv,C,H,?_⟩
  intro i
  refine ⟨{
    interior := NativeLimitUniqueness.retained_pairSquare_interior hε hπ K.family K.parameter
      i (retainedPairSquareIndexTwo K i)
    charts := retained_pairSquare_charts K i
    broken := retainedPairSquareBroken K i
    unique := retained_pairSquare_unique K i
    separate := retained_pairSquare_separate K i
    compact := ?_
    neck := fun _ ↦ H.neck
    glue := retainedPairSquareGlue K i H
    continuous := retained_pairSquare_continuous K i H
    recovery := retained_pairSquare_recovery K i H
    converges := retained_pairSquare_converges K i H
    covers := retained_pairSquare_covers K i H
  },rfl,rfl,rfl⟩
  intro B seq
  let D := K.family.data K.parameter
  let N := {v : Floer.Strip D i i // v.Nonstationary}
  have hU (n : ℕ) : ∃ v : N, nativeLabelModuliHomeomorph (stripPoint D i i v) =
      (seq n).val ∧ K.localSystem.index v.val = 2 := (seq n).property.1
  choose u hu using hU
  let o := chordStationaryStrip D i
  have ho : o.energy = 0 := chordStationaryStrip_energy D i
  have hz := K.localSystem.index_zero o (o.not_nonstationary_of_energy_eq_zero ho)
  have hE (n : ℕ) : (u n).val.energy = 2 * Real.pi := by
    have h := K.localSystem.relative_energy (u n).val (N := 0)
      (fun _ ↦ i) (fun _ ↦ i) (fun _ ↦ o) rfl (fun j ↦ j.elim0) rfl
    change (u n).val.energy - (∑ _j : Fin 1, o.energy) =
      Real.pi * ((K.localSystem.index (u n).val - ∑ _j : Fin 1, K.localSystem.index o : ℤ) : ℝ) at h
    simpa only [Fin.sum_univ_one,ho,hz,(hu n).2,sub_zero,Int.cast_ofNat,mul_comm] using h
  obtain ⟨χ,hχ,hExtract⟩ := exists_prescribedHeight_profile_chain_with_concentration
    ε D (K.family.height K.parameter) hε hπ
  obtain ⟨m,σ,c,p,hσ,_,hOrder,_,hSharp,hSmall,hOut,_,hIn⟩ :=
    hExtract (fun n ↦ (u n).val) (fun n ↦ (hE n).le) (fun n ↦ (u n).property)
  rcases trineSelectedStripProfiles_criticalEnergy_alternative p hSharp with hZ | hAtom
  · have hLength := (selected_profile_accounting K (fun n ↦ (u n).val)
      (fun n ↦ ⟨K.localSystem.transport (u n).val,K.localSystem.certified (u n).val,
        (hu n).2 ▸ K.localSystem.hasIndex (u n).val⟩) σ c p hOrder hSmall hZ).extraLevels_le_one
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · obtain ⟨ρ,_,hρ,x,hx⟩ :=
        retained_pairSquare_one_level K i B seq u hu σ c p hσ hSmall hZ
      exact ⟨σ ∘ ρ,hρ,Or.inl ⟨x,hx⟩⟩
    · obtain ⟨b,hb,_⟩ :=
        retained_pairSquare_two_levels K i B seq u hu σ c p hσ hOrder hSmall hZ
      exact ⟨σ,hσ,Or.inr (Or.inl ⟨b,hb⟩)⟩
  obtain ⟨hm,z,hBoundary,hConc,hZero,hStat⟩ := hAtom
  subst m
  change (p 0).input = i at hIn
  have hTail : ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      R ≤ |s - c 0 n| → (u (σ n)).val.longitudinalWindowMass s 2 < η := by
    intro η hη
    obtain ⟨R,hR,h⟩ := hSmall η hη
    refine ⟨R,hR,h.mono ?_⟩
    intro n hn s hs
    apply hn s
    intro j
    rw [show j = 0 from Fin.eq_zero j]
    exact hs
  let P : TrineHeightCriticalBoundaryProfile (fun n ↦ (u n).val) :=
    ⟨χ,hχ,σ,hσ,c 0,p 0,z,hBoundary,hConc,hIn,hOut.symm,hZero,hStat,rfl,hE,hTail⟩
  obtain ⟨upper,w,_,d,j,hd,_,_,_,hClass,_⟩ :=
    P.exists_classifiedPhysicalFirstDisc hε hπ K.family K.parameter
  obtain ⟨hMinimal,hSource⟩ :=
    P.nativePair_minimal_and_eventually_sourceClass hε hπ K.family K.parameter w d j hd hClass
  let Z := trineGlobalClassToNative (trineNativeBoundaryClosedClass upper d.val.relClass).val
  let τ := P.subsequence ∘ w.sub
  refine ⟨τ,P.strictMono.comp w.strictMono,Or.inr (Or.inr ⟨Z,hMinimal,?_⟩)⟩
  filter_upwards [hSource] with n hn
  have he : (seq (τ n)).val.polygonClass =
      (nativeLabelStrip (u (τ n)).val).polygonClass :=
    (congrArg (fun q : Floer.StripModuli (nativeLabelChord i) (nativeLabelChord i) ↦
      q.polygonClass) (hu (τ n)).1).symm
  exact he.trans hn

end JainFirst.Unconditional.NativeInteriorCharts

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.exists_retained_pairSquare_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.exists_retained_pairSquare_ends
