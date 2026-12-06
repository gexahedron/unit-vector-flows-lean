module

public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseMiddleWitness
public import JainFirst.Pairwise.TrineKleinHilbertHeightSourceGluing
import all JainFirst.Floer.IsolatedStripCore
import all JainFirst.Floer.Strip
import all JainFirst.Floer.StripTopologyCore

/-! Carry the original middle-operator cap through the original gluing
selection chain. Only the cap certificate is retained; the original
choices, order, and all other conclusions are unchanged. -/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 NativeTorusWeights NativeTrineWeights
open JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem exists_trineKleinHilbertHeight_accepted_whole_finite_weakCorrections_retainingMiddleCap
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) {β : ℝ} (hβ : 0 < β) :
    ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < β ∧
      ∃ κG : ℝ, δ < κG ∧ OriginalTrineMiddleCap ε κG ∧
      ∃ (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters),
        ∃ gap : HamiltonianChord (F.data a) globalTrine globalEquators → ℝ,
          PairRegularityAcceptance (F.data a) ambientForm_nondegenerate
            (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data a) 0) gap ∧
          PairIndexParityAcceptance (F.data a) (trineArcBrane false) (trineArcBrane true) 4 δ
            (trineHeightChordDegree ε hε hπ (F.height a)) ∧
          (∀ (input output : HamiltonianChord (F.data a) globalTrine globalEquators)
            (u : Strip (F.data a) input output),
            u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ)) ∧
          TrineHeightIsolatedRegularity (D := F.data a) δ ∧
          TrineSpatialFiniteChainIndexAdditivity (F.data a) δ ∧
          (∀ (input output : HamiltonianChord (F.data a) globalTrine globalEquators),
            Finite (IsolatedStrip input output)) ∧
          (∀ (input output : HamiltonianChord (F.data a) (nativeLabels false) (nativeLabels true)),
            Finite (IsolatedStrip input output)) ∧
          (∀ (other bit : Bool)
            (q : IsolatedStrip (nativeHeightFourChord ε (F.data a) (F.height a) (other, bit))
              (nativeHeightFourChord ε (F.data a) (F.height a) (!other, bit))),
              q.val.energy = Real.pi) ∧
          (∀ (other b c : Bool),
            Finite (IsolatedStrip (nativeHeightFourChord ε (F.data a) (F.height a) (other, b))
              (nativeHeightFourChord ε (F.data a) (F.height a) (!other, c)))) ∧
          (∀ (input output : HamiltonianChord (F.data a) (nativeLabels false) (nativeLabels true)),
            IsolatedStrip input output →
              trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm input) =
                trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm output) + 1) ∧
          (∀ (input middle output : HamiltonianChord (F.data a) globalTrine globalEquators)
            (q₀ : IsolatedStrip middle output) (q₁ : IsolatedStrip input middle),
            ∃ (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ)
              (S₀ : TrineHeightIsolatedPairSplice L R)
              (I : TrineHeightGluingInverseFamily L R S₀.chart S₀.planes),
              L.directional_radius = δ ∧ R.directional_radius = δ ∧
              ∃ K > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ᶠ ℓ : ℝ in atTop,
                Nonempty (TrineHeightGluingCorrectionData L R S₀.chart S₀.planes I rate K ρ ℓ)) ∧
          ∃ (rigid : ∀ (input output : HamiltonianChord (F.data a)
              (nativeLabels false) (nativeLabels true)), Fintype (IsolatedStrip input output)),
            letI := rigid
            ∀ (K : Type) [Field K] [CharP K 2] (lambda : Fin 3 → Kˣ) (σ : K ≃+* K),
              (∀ i, Units.map σ.toMonoidHom (lambda i) = lambda (trineSwapIndex i)) →
              nativeHeightFiniteMatrix ε (F.data a) (F.height a) lambda *
                nativeHeightFiniteMatrix ε (F.data a) (F.height a) lambda = 0 →
              ∀ (input output : HamiltonianChord (F.data a)
                  (nativeLabels false) (nativeLabels true)),
                (∑ q : IsolatedStrip input output, (nativeModuliWeight lambda q.val : K)) = 0 := by
  classical
  obtain ⟨κ₀,hκ₀,hMiddleCap,rate,hRate,hCorrection⟩ :=
    exists_trineHeight_family_uniform_isolatedPairWeakCorrection_withMiddle ε hε hπ
  obtain ⟨κ₁,hκ₁,hDegree⟩ := exists_prescribedHeight_family_uniform_isolated_parity ε hε hπ
  obtain ⟨δ,hδ,hSmall,F,a,gap,hPair,hParity,hRegular,hIsolated,hAdd,hFinite,
      hNativeFinite,hEnergy,hCross⟩ :=
    exists_trineKleinHilbertHeight_accepted_whole_finite ε hε hπ (lt_min hβ (lt_min hκ₀ hκ₁))
  have hδAll := hSmall.trans_le (min_le_right β (min κ₀ κ₁))
  have hNativeDegree := nativeHeightIsolated_parity_of_global
    (trineHeightChordDegree ε hε hπ (F.height a))
    (hDegree (F.data a) (F.height a) (F.roundEnds a) δ hδ
      (hδAll.trans_le (min_le_right _ _)) hIsolated)
  refine ⟨rate,hRate,δ,hδ,hSmall.trans_le (min_le_left _ _),κ₀,
    hδAll.trans_le (min_le_left _ _),hMiddleCap,F,a,gap,
    hPair,hParity,hRegular,hIsolated,hAdd,hFinite,hNativeFinite,hEnergy,hCross,hNativeDegree,?_,?_⟩
  · intro input middle output q₀ q₁
    obtain ⟨L,R,S,I,hL,hR,_,K,hK,ρ,hρ,hCorrections⟩ :=
      hCorrection (F.data a) (F.height a) (F.roundEnds a) δ hδ
        (hδAll.trans_le (min_le_left _ _)) hRegular input middle output q₀ q₁
    exact ⟨L,R,S,I,hL,hR,K,hK,ρ,hρ,hCorrections⟩
  · let rigid (input output : HamiltonianChord (F.data a)
        (nativeLabels false) (nativeLabels true)) : Fintype (IsolatedStrip input output) :=
      @Fintype.ofFinite _ (hNativeFinite input output)
    refine ⟨rigid,?_⟩
    let := rigid
    intro K _ _ lambda σ hσ hSquare input output
    exact nativeHeightFinite_count_eq_zero ε (F.data a) (F.height a)
      (F.antipode a) (F.swap a) hε hπ hNativeDegree lambda σ hσ hSquare input output


private theorem exists_trineKleinHilbertHeight_accepted_whole_uniformGluing_retainingMiddleCap
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) {β : ℝ} (hβ : 0 < β) :
    ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < β ∧
      ∃ κG : ℝ, δ < κG ∧ OriginalTrineMiddleCap ε κG ∧
      ∃ (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters),
        ∃ gap : HamiltonianChord (F.data a) globalTrine globalEquators → ℝ,
          PairRegularityAcceptance (F.data a) ambientForm_nondegenerate
            (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data a) 0) gap ∧
          PairIndexParityAcceptance (F.data a) (trineArcBrane false) (trineArcBrane true) 4 δ
            (trineHeightChordDegree ε hε hπ (F.height a)) ∧
          (∀ (input output : HamiltonianChord (F.data a) globalTrine globalEquators)
            (u : Strip (F.data a) input output),
            u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ)) ∧
          TrineHeightIsolatedRegularity (D := F.data a) δ ∧
          TrineSpatialFiniteChainIndexAdditivity (F.data a) δ ∧
          (∀ (input output : HamiltonianChord (F.data a) globalTrine globalEquators),
            Finite (IsolatedStrip input output)) ∧
          (∀ (input output : HamiltonianChord (F.data a) (nativeLabels false) (nativeLabels true)),
            Finite (IsolatedStrip input output)) ∧
          (∀ (other bit : Bool)
            (q : IsolatedStrip (nativeHeightFourChord ε (F.data a) (F.height a) (other, bit))
              (nativeHeightFourChord ε (F.data a) (F.height a) (!other, bit))),
              q.val.energy = Real.pi) ∧
          (∀ (other b c : Bool),
            Finite (IsolatedStrip (nativeHeightFourChord ε (F.data a) (F.height a) (other, b))
              (nativeHeightFourChord ε (F.data a) (F.height a) (!other, c)))) ∧
          (∀ (input output : HamiltonianChord (F.data a) (nativeLabels false) (nativeLabels true)),
            IsolatedStrip input output →
              trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm input) =
                trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm output) + 1) ∧
          Nonempty (TrineHeightClassGluingFiniteFamilyData (F.data a) δ rate) ∧
          ∃ (rigid : ∀ (input output : HamiltonianChord (F.data a)
              (nativeLabels false) (nativeLabels true)), Fintype (IsolatedStrip input output)),
            letI := rigid
            ∀ (K : Type) [Field K] [CharP K 2] (lambda : Fin 3 → Kˣ) (σ : K ≃+* K),
              (∀ i, Units.map σ.toMonoidHom (lambda i) = lambda (trineSwapIndex i)) →
              nativeHeightFiniteMatrix ε (F.data a) (F.height a) lambda *
                nativeHeightFiniteMatrix ε (F.data a) (F.height a) lambda = 0 →
              ∀ (input output : HamiltonianChord (F.data a)
                  (nativeLabels false) (nativeLabels true)),
                (∑ q : IsolatedStrip input output, (nativeModuliWeight lambda q.val : K)) = 0 := by
  classical
  obtain ⟨rate,hRate,δ,hδ,hSmall,κG,hδG,hCap,F,a,gap,hPair,hParity,hRegular,hIsolated,hAdd,hFinite,
      hNativeFinite,hEnergy,hCross,hDegree,hWeak,hVertex⟩ :=
    exists_trineKleinHilbertHeight_accepted_whole_finite_weakCorrections_retainingMiddleCap ε hε hπ hβ
  let : Finite (HamiltonianChord (F.data a) globalTrine globalEquators) :=
    Finite.of_equiv (Bool × Bool) (prescribedHeightChordEquiv (F.data a) ε (F.height a) hε hπ)
  let : Finite (TrineHeightBrokenConfigurations (F.data a)) :=
    trineHeightBrokenConfigurations_finite hFinite
  have hBranches (b : TrineHeightBrokenConfigurations (F.data a)) :
      Nonempty (TrineHeightGluingBranchData δ rate b) := by
    obtain ⟨L,R,S,I,hL,hR,K,hK,ρ,hρ,hCorrections⟩ :=
      hWeak b.1 b.2.2.1 b.2.1 b.2.2.2.1 b.2.2.2.2
    exact ⟨{
      left := L
      right := R
      splice := S
      inverse := I
      left_radius_eq := hL
      right_radius_eq := hR
      error_constant := K
      error_pos := hK
      source_radius := ρ
      source_pos := hρ
      eventual_corrections := hCorrections }⟩
  obtain ⟨A⟩ := exists_trineHeightGluingFiniteFamilyData hRate
    (fun b ↦ Classical.choice (hBranches b))
  obtain ⟨R⟩ := exists_trineHeightRegularGluingFiniteFamilyData A hδ.le hRate
  have hFamily := exists_trineHeightClassGluingFiniteFamilyData R hδ.le
  exact ⟨rate,hRate,δ,hδ,hSmall,κG,hδG,hCap,F,a,gap,hPair,hParity,hRegular,hIsolated,hAdd,hFinite,
    hNativeFinite,hEnergy,hCross,hDegree,hFamily,hVertex⟩


private theorem exists_trineKleinHilbertHeight_accepted_whole_nativeGluing_retainingMiddleCap
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) {β : ℝ} (hβ : 0 < β) :
    ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < β ∧
      ∃ κG : ℝ, δ < κG ∧ OriginalTrineMiddleCap ε κG ∧
      ∃ (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters),
        ∃ gap : HamiltonianChord (F.data a) globalTrine globalEquators → ℝ,
          PairRegularityAcceptance (F.data a) ambientForm_nondegenerate
            (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data a) 0) gap ∧
          PairIndexParityAcceptance (F.data a) (trineArcBrane false) (trineArcBrane true) 4 δ
            (trineHeightChordDegree ε hε hπ (F.height a)) ∧
          (∀ (input output : HamiltonianChord (F.data a) globalTrine globalEquators)
            (u : Strip (F.data a) input output),
            u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ)) ∧
          TrineHeightIsolatedRegularity (D := F.data a) δ ∧
          TrineSpatialFiniteChainIndexAdditivity (F.data a) δ ∧
          (∀ (input output : HamiltonianChord (F.data a) globalTrine globalEquators),
            Finite (IsolatedStrip input output)) ∧
          (∀ (input output : HamiltonianChord (F.data a) (nativeLabels false) (nativeLabels true)),
            Finite (IsolatedStrip input output)) ∧
          (∀ (other bit : Bool)
            (q : IsolatedStrip (nativeHeightFourChord ε (F.data a) (F.height a) (other, bit))
              (nativeHeightFourChord ε (F.data a) (F.height a) (!other, bit))),
              q.val.energy = Real.pi) ∧
          (∀ (other b c : Bool),
            Finite (IsolatedStrip (nativeHeightFourChord ε (F.data a) (F.height a) (other, b))
              (nativeHeightFourChord ε (F.data a) (F.height a) (!other, c)))) ∧
          (∀ (input output : HamiltonianChord (F.data a) (nativeLabels false) (nativeLabels true)),
            IsolatedStrip input output →
              trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm input) =
                trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm output) + 1) ∧
          Nonempty (TrineHeightNativeGluingFiniteFamilyData (F.data a) δ rate) ∧
          ∃ (rigid : ∀ (input output : HamiltonianChord (F.data a)
              (nativeLabels false) (nativeLabels true)), Fintype (IsolatedStrip input output)),
            letI := rigid
            ∀ (K : Type) [Field K] [CharP K 2] (lambda : Fin 3 → Kˣ) (σ : K ≃+* K),
              (∀ i, Units.map σ.toMonoidHom (lambda i) = lambda (trineSwapIndex i)) →
              nativeHeightFiniteMatrix ε (F.data a) (F.height a) lambda *
                nativeHeightFiniteMatrix ε (F.data a) (F.height a) lambda = 0 →
              ∀ (input output : HamiltonianChord (F.data a)
                  (nativeLabels false) (nativeLabels true)),
                (∑ q : IsolatedStrip input output, (nativeModuliWeight lambda q.val : K)) = 0 := by
  classical
  obtain ⟨κ,hκ,hNative⟩ := exists_trineHeight_family_uniform_gluingNativeIndexAcceptance ε hε hπ
  obtain ⟨rate,hRate,δ,hδ,hSmall,κG,hδG,hCap,F,a,gap,hPair,hParity,hRegular,hIsolated,hAdd,hFinite,
      hNativeFinite,hEnergy,hCross,hDegree,hFamily,hVertex⟩ :=
    exists_trineKleinHilbertHeight_accepted_whole_uniformGluing_retainingMiddleCap ε hε hπ (lt_min hβ hκ)
  let : Finite (HamiltonianChord (F.data a) globalTrine globalEquators) :=
    Finite.of_equiv (Bool × Bool) (prescribedHeightChordEquiv (F.data a) ε (F.height a) hε hπ)
  let : Finite (TrineHeightBrokenConfigurations (F.data a)) :=
    trineHeightBrokenConfigurations_finite hFinite
  obtain ⟨A⟩ := hFamily
  have hNativeFamily : Nonempty (TrineHeightNativeGluingFiniteFamilyData (F.data a) δ rate) := by
    apply exists_trineHeightNativeGluingFiniteFamilyData A ε hε hπ (F.height a) hRate
    intro input middle output q₀ q₁ L R g hg hClass
    exact hNative (F.data a) (F.height a) (F.roundEnds a) δ hδ
      (hSmall.trans_le (min_le_right β κ)) hRegular hAdd L R g hg hClass
  exact ⟨rate,hRate,δ,hδ,hSmall.trans_le (min_le_left β κ),κG,hδG,hCap,F,a,gap,hPair,hParity,
    hRegular,hIsolated,hAdd,hFinite,hNativeFinite,hEnergy,hCross,hDegree,hNativeFamily,hVertex⟩


private theorem exists_trineKleinHilbertHeight_accepted_whole_nativeCurves_retainingMiddleCap
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) {β : ℝ} (hβ : 0 < β) :
    ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < β ∧
      ∃ κG : ℝ, δ < κG ∧ OriginalTrineMiddleCap ε κG ∧
      ∃ (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters),
        ∃ gap : HamiltonianChord (F.data a) globalTrine globalEquators → ℝ,
          PairRegularityAcceptance (F.data a) ambientForm_nondegenerate
            (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data a) 0) gap ∧
          PairIndexParityAcceptance (F.data a) (trineArcBrane false) (trineArcBrane true) 4 δ
            (trineHeightChordDegree ε hε hπ (F.height a)) ∧
          (∀ (input output : HamiltonianChord (F.data a) globalTrine globalEquators)
            (u : Strip (F.data a) input output),
            u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ)) ∧
          TrineHeightIsolatedRegularity (D := F.data a) δ ∧
          TrineSpatialFiniteChainIndexAdditivity (F.data a) δ ∧
          (∀ (input output : HamiltonianChord (F.data a) globalTrine globalEquators),
            Finite (IsolatedStrip input output)) ∧
          (∀ (input output : HamiltonianChord (F.data a) (nativeLabels false) (nativeLabels true)),
            Finite (IsolatedStrip input output)) ∧
          (∀ (other bit : Bool)
            (q : IsolatedStrip (nativeHeightFourChord ε (F.data a) (F.height a) (other, bit))
              (nativeHeightFourChord ε (F.data a) (F.height a) (!other, bit))),
              q.val.energy = Real.pi) ∧
          (∀ (other b c : Bool),
            Finite (IsolatedStrip (nativeHeightFourChord ε (F.data a) (F.height a) (other, b))
              (nativeHeightFourChord ε (F.data a) (F.height a) (!other, c)))) ∧
          (∀ (input output : HamiltonianChord (F.data a) (nativeLabels false) (nativeLabels true)),
            IsolatedStrip input output →
              trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm input) =
                trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm output) + 1) ∧
          Nonempty (TrineHeightNativeCurveGluingFiniteFamilyData (F.data a) δ rate) ∧
          ∃ (rigid : ∀ (input output : HamiltonianChord (F.data a)
              (nativeLabels false) (nativeLabels true)), Fintype (IsolatedStrip input output)),
            letI := rigid
            ∀ (K : Type) [Field K] [CharP K 2] (lambda : Fin 3 → Kˣ) (σ : K ≃+* K),
              (∀ i, Units.map σ.toMonoidHom (lambda i) = lambda (trineSwapIndex i)) →
              nativeHeightFiniteMatrix ε (F.data a) (F.height a) lambda *
                nativeHeightFiniteMatrix ε (F.data a) (F.height a) lambda = 0 →
              ∀ (input output : HamiltonianChord (F.data a)
                  (nativeLabels false) (nativeLabels true)),
                (∑ q : IsolatedStrip input output, (nativeModuliWeight lambda q.val : K)) = 0 := by
  obtain ⟨rate,hRate,δ,hδ,hSmall,κG,hδG,hCap,F,a,gap,hPair,hParity,hRegular,hIsolated,hAdd,hFinite,
      hNativeFinite,hEnergy,hCross,hDegree,⟨A⟩,hVertex⟩ :=
    exists_trineKleinHilbertHeight_accepted_whole_nativeGluing_retainingMiddleCap ε hε hπ hβ
  exact ⟨rate,hRate,δ,hδ,hSmall,κG,hδG,hCap,F,a,gap,hPair,hParity,hRegular,hIsolated,hAdd,hFinite,
    hNativeFinite,hEnergy,hCross,hDegree,⟨A.withNativeCurves⟩,hVertex⟩


theorem exists_trineKleinHilbertHeight_accepted_whole_sourceGluing_retainingMiddleCap
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) {β : ℝ} (hβ : 0 < β) :
    ∃ rate > (0 : ℝ), ∃ δ > (0 : ℝ), δ < β ∧
      ∃ κG : ℝ, δ < κG ∧ OriginalTrineMiddleCap ε κG ∧
      ∃ (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters),
        ∃ gap : HamiltonianChord (F.data a) globalTrine globalEquators → ℝ,
          PairRegularityAcceptance (F.data a) ambientForm_nondegenerate
            (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data a) 0) gap ∧
          PairIndexParityAcceptance (F.data a) (trineArcBrane false) (trineArcBrane true) 4 δ
            (trineHeightChordDegree ε hε hπ (F.height a)) ∧
          (∀ (input output : HamiltonianChord (F.data a) globalTrine globalEquators)
            (u : Strip (F.data a) input output),
            u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ)) ∧
          TrineHeightIsolatedRegularity (D := F.data a) δ ∧
          TrineSpatialFiniteChainIndexAdditivity (F.data a) δ ∧
          (∀ (input output : HamiltonianChord (F.data a) globalTrine globalEquators),
            Finite (IsolatedStrip input output)) ∧
          (∀ (input output : HamiltonianChord (F.data a) (nativeLabels false) (nativeLabels true)),
            Finite (IsolatedStrip input output)) ∧
          (∀ (other bit : Bool)
            (q : IsolatedStrip (nativeHeightFourChord ε (F.data a) (F.height a) (other, bit))
              (nativeHeightFourChord ε (F.data a) (F.height a) (!other, bit))),
              q.val.energy = Real.pi) ∧
          (∀ (other b c : Bool),
            Finite (IsolatedStrip (nativeHeightFourChord ε (F.data a) (F.height a) (other, b))
              (nativeHeightFourChord ε (F.data a) (F.height a) (!other, c)))) ∧
          (∀ (input output : HamiltonianChord (F.data a) (nativeLabels false) (nativeLabels true)),
            IsolatedStrip input output →
              trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm input) =
                trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm output) + 1) ∧
          Nonempty (TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate) ∧
          ∃ (rigid : ∀ (input output : HamiltonianChord (F.data a)
              (nativeLabels false) (nativeLabels true)), Fintype (IsolatedStrip input output)),
            letI := rigid
            ∀ (K : Type) [Field K] [CharP K 2] (lambda : Fin 3 → Kˣ) (σ : K ≃+* K),
              (∀ i, Units.map σ.toMonoidHom (lambda i) = lambda (trineSwapIndex i)) →
              nativeHeightFiniteMatrix ε (F.data a) (F.height a) lambda *
                nativeHeightFiniteMatrix ε (F.data a) (F.height a) lambda = 0 →
              ∀ (input output : HamiltonianChord (F.data a)
                  (nativeLabels false) (nativeLabels true)),
                (∑ q : IsolatedStrip input output, (nativeModuliWeight lambda q.val : K)) = 0 := by
  obtain ⟨rate,hRate,δ,hδ,hSmall,κG,hδG,hCap,F,a,gap,hPair,hParity,hRegular,hIsolated,hAdd,hFinite,
      hNativeFinite,hEnergy,hCross,hDegree,⟨A⟩,hVertex⟩ :=
    exists_trineKleinHilbertHeight_accepted_whole_nativeCurves_retainingMiddleCap ε hε hπ hβ
  let : Finite (HamiltonianChord (F.data a) globalTrine globalEquators) :=
    Finite.of_equiv (Bool × Bool) (prescribedHeightChordEquiv (F.data a) ε (F.height a) hε hπ)
  let : Finite (TrineHeightBrokenConfigurations (F.data a)) :=
    trineHeightBrokenConfigurations_finite hFinite
  obtain ⟨S,_⟩ := A.exists_sourceData ε hε hπ (F.height a) (F.roundEnds a)
  exact ⟨rate,hRate,δ,hδ,hSmall,κG,hδG,hCap,F,a,gap,hPair,hParity,hRegular,hIsolated,hAdd,hFinite,
    hNativeFinite,hEnergy,hCross,hDegree,⟨S⟩,hVertex⟩


end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
