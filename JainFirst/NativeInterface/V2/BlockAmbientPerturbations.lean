module

public import JainFirst.NativeInterface.V2.BlockAmbientSourceTime
public import JainFirst.Floer.ConsecutiveBlockStructures
import all JainFirst.Floer.ConsecutiveBlockStructures
import all JainFirst.Floer.ConsecutiveBlockHamiltonians
import all JainFirst.Floer.AffineNeckHamiltonian
import all JainFirst.Floer.UnaryStripPerturbations

/-! Finite physical Hamiltonian and structure readbacks on the open block source. -/

open Bundle Complex Filter Function Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.UnaryStrip MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

section Hamiltonian

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {n : ℕ}
  (P : O → O → StripData form) (X : Fin (n+1) → O)

/-- For each actual block, record its angular time and the exact scalar
coefficient of its Hamiltonian in the chosen real direction. -/
def blockDirectionalHamiltonianFeatures (d : Domain n) (z v : ℂ) : ConsecutiveMarkBlock n → ℝ × ℝ :=
  fun B ↦ (affineNeckTime d B.first z,
    blockMask (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) *
      fderiv ℝ (affineNeckTime d B.first) z v)

/-- Evaluate the actual time-dependent pair Hamiltonians on the finite source features. -/
def blockFeatureHamiltonian (c : ConsecutiveMarkBlock n → ℝ × ℝ) (x : M) : ℝ :=
  ∑ B, (c B).2 * (blockPairData P X B).hamiltonian ((c B).1,x)

theorem blockFeatureHamiltonian_eq_form (d : Domain n) (z v : ℂ) (x : M) :
    blockFeatureHamiltonian P X (blockDirectionalHamiltonianFeatures d z v) x =
      blockHamiltonianForm P X d z x v := by
  simp only [blockFeatureHamiltonian, blockDirectionalHamiltonianFeatures, blockHamiltonianForm,
    sum_apply, smul_apply, affineNeckCovector, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro B _
  ring

local notation "C" => (ConsecutiveMarkBlock n → ℝ × ℝ)

theorem blockFeatureHamiltonian_contMDiff :
    ContMDiff (𝓘(ℝ,C).prod I) 𝓘(ℝ) ∞ (Function.uncurry (blockFeatureHamiltonian P X)) := by
  unfold Function.uncurry blockFeatureHamiltonian
  apply contMDiff_finsetSum
  intro B _
  let r : C × M → ℝ × ℝ := fun q ↦ q.1 B
  have hR : ContMDiff (𝓘(ℝ,C).prod I) 𝓘(ℝ,ℝ × ℝ) ∞ r :=
    (contDiff_apply ℝ (fun _ : ConsecutiveMarkBlock n ↦ ℝ × ℝ) B).contMDiff.comp contMDiff_fst
  have ht : ContMDiff (𝓘(ℝ,C).prod I) 𝓘(ℝ) ∞ (fun q : C × M ↦ (q.1 B).1) :=
    contDiff_fst.contMDiff.comp hR
  have hc : ContMDiff (𝓘(ℝ,C).prod I) 𝓘(ℝ) ∞ (fun q : C × M ↦ (q.1 B).2) :=
    contDiff_snd.contMDiff.comp hR
  exact hc.mul ((blockPairData P X B).hamiltonian.contMDiff.comp (ht.prodMk contMDiff_snd))

variable [FiniteDimensional ℝ E]

/-- The directional Hamiltonian vectors depend smoothly on the finite features
and the actual target manifold point. -/
theorem blockFeatureHamiltonianVectorField_contMDiff (hform : form.IsNondegenerate) :
    ContMDiff (𝓘(ℝ,C).prod I) I.tangent ∞
      (fun q : C × M ↦ (⟨q.2, form.hamiltonianVectorField (blockFeatureHamiltonian P X q.1) q.2⟩ :
        TangentBundle I M)) :=
  hform.contMDiff_hamiltonianVectorField_uncurry (n := ∞) (by simp) (by
    simpa using blockFeatureHamiltonian_contMDiff P X)

end Hamiltonian

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {n : ℕ} {d : A → Domain n}

theorem blockDirectionalHamiltonianFeatures_contDiffAt {q : A × ℂ} {v : ℂ}
    (hd : ContDiffAt ℝ ∞ (fun p ↦ (d p).angle) q.1) (hq : BlockAmbientSource (d q.1) q.2) :
    ContDiffAt ℝ ∞ (fun w : (A × ℂ) × ℂ ↦ blockDirectionalHamiltonianFeatures
      (d w.1.1) w.1.2 w.2) (q,v) := by
  apply contDiffAt_pi.mpr
  intro B
  have hθ := blockAmbientSource_time_contDiffAt hd hq B.first
  have hmask := blockAmbientSource_mask_contDiffAt (d := d ∘ Prod.fst)
    (hd.comp q (f := Prod.fst) contDiffAt_fst) contDiffAt_snd hq B
  have hD := blockAmbientSource_timeDifferential_contDiffAt hd hq B.first
  exact (hθ.comp (q,v) contDiffAt_fst).prodMk
    ((hmask.comp (q,v) contDiffAt_fst).mul ((hD.comp (q,v) contDiffAt_fst).clm_apply contDiffAt_snd))

section Structure

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}

private theorem blockAmbientWeight_contDiffAt {q : A × ℂ}
    (hd : ContDiffAt ℝ ∞ (fun p ↦ (d p).angle) q.1)
    (hq : BlockAmbientSource (d q.1) q.2) (i : Option (ConsecutiveMarkBlock n)) :
    ContDiffAt ℝ ∞ (fun w : A × ℂ ↦ blockStructureWeight (d w.1) w.2 i) q := by
  have hAngle := hd.comp q (f := Prod.fst) contDiffAt_fst
  have hMask := fun B ↦ blockAmbientSource_mask_contDiffAt (d := d ∘ Prod.fst)
    hAngle contDiffAt_snd hq B
  have hGood : ∀ᶠ w : A × ℂ in 𝓝 q, goodBlockPoint (d w.1) w.2 :=
    (blockAmbientSource_eventually (d := d ∘ Prod.fst) hAngle contDiffAt_snd hq).mono
      (fun _ hw j ↦ hw.ne_mark j)
  let g (w : A × ℂ) (B : ConsecutiveMarkBlock n) :=
    blockMask (finiteCoordinate (d w.1)) B (outputHalfPlaneCoordinate (d w.1) w.2)
  have hs : ContDiffAt ℝ ∞ (fun w : A × ℂ ↦ i.elim (1 - ∑ B, g w B) (g w)) q := by
    cases i with
    | none => exact contDiffAt_const.sub (ContDiffAt.sum fun B _ ↦ hMask B)
    | some B => exact hMask B
  refine hs.congr_of_eventuallyEq ?_
  filter_upwards [hGood] with w hw
  simp only [blockStructureWeight, ite_eq_left hw, g]

/-- The literal block endomorphism is jointly smooth on the open ambient
block guard. This includes neighborhoods of unpunctured boundary points. -/
theorem blockAmbientStructure_contMDiffAt (P : O → O → StripData form)
    (X : Fin (n+1) → O) (hJ : form.Compatible J₀) {q : A × ℂ} (x : M)
    (hd : ContDiffAt ℝ ∞ (fun p ↦ (d p).angle) q.1) (hq : BlockAmbientSource (d q.1) q.2) :
    ContMDiffAt (𝓘(ℝ,A × ℂ).prod I) (I.prod 𝓘(ℝ,E →L[ℝ] E)) ∞
      (fun w : (A × ℂ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
        w.2 ((blockStructure P X hJ (d w.1.1) w.1.2).toEndomorphism w.2)) (q,x) := by
  let Q := 𝓘(ℝ,A × ℂ).prod I
  have hFst : ContMDiffAt Q 𝓘(ℝ,A × ℂ) ∞ (Prod.fst : (A × ℂ) × M → A × ℂ) (q,x) := contMDiffAt_fst
  have hSnd : ContMDiffAt Q I ∞ (Prod.snd : (A × ℂ) × M → M) (q,x) := contMDiffAt_snd
  unfold blockStructure
  refine compatibleStructureBlend_contMDiffAt hJ
    (fun i (w : (A × ℂ) × M) ↦ blockStructureCandidate (J₀ := J₀) P X (d w.1.1) w.1.2 i)
    (fun i w ↦ blockStructureCandidate_compatible P X hJ (d w.1.1) w.1.2 i)
    (fun i w ↦ blockStructureWeight (d w.1.1) w.1.2 i)
    (fun i w ↦ blockStructureWeight_nonneg (d w.1.1) w.1.2 i)
    (fun w ↦ blockStructureWeight_sum (d w.1.1) w.1.2) hSnd (fun i ↦ ?_) (fun i ↦ ?_)
  · exact (blockAmbientWeight_contDiffAt hd hq i).contMDiffAt.comp (q,x) hFst
  · cases i with
    | none => exact (J₀.toEndomorphism.contMDiff x).comp (q,x) hSnd
    | some B =>
      have ht := (blockAmbientSource_time_contDiffAt hd hq B.first).contMDiffAt
      simpa only [blockStructureCandidate, Option.elim_some, freezeSmooth_endomorphism, Function.comp_def]
        using ((blockPairData P X B).complexStructure.contMDiff_tangentEndomorphism.contMDiffAt.comp (q,x)
          ((ht.comp (q,x) hFst).prodMk hSnd))

end Structure
end JainFirst.NativeInterface.V2
