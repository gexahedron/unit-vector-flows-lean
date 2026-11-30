module

public import JainFirst.Floer.ConsecutiveBlockBodyStructures
public import JainFirst.Floer.SignedProjectiveBlockStructures
import all JainFirst.Floer.SignedProjectiveBlockCovectorModels
import all JainFirst.Floer.AffineSourceNeckCovectors
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.Floer.AffinePreparedPairStructures
import all JainFirst.Floer.SimplexMaskStructures

/-! A genuine compatible signed field on the moving angular and body block models. -/

open Bundle Complex Filter Function Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.UnaryStrip MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {A E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (h₀ : form.Compatible J₀)
  (D : ι → StripData form) (B : ι → ConsecutiveMarkBlock n) (Q : κ → ConsecutiveMarkBlock n)
  (J : ℂ → SmoothAlmostComplexStructure I M) (hJ : ∀ q, form.Compatible (J q))
  (u : A → Fin n → ℂ) (F : A × ℂ → ℂ)

def signedBodyStructureCandidate (p : A × ℂ) (i : ι ⊕ κ) : SmoothAlmostComplexStructure I M :=
  i.elim (fun j ↦ (D j).complexStructure.freezeSmooth
      (affineSourceTime F (fun a ↦ projectiveBlockCenter (u a) (B j)) p))
    (fun j ↦ J (projectiveBlockCoreCoordinate (u p.1) (Q j) (F p)))

omit [FiniteDimensional ℝ E] [Fintype ι] [Fintype κ] in
include hJ in
theorem signedBodyStructureCandidate_compatible (p : A × ℂ) (i : ι ⊕ κ) :
    form.Compatible (signedBodyStructureCandidate D B Q J u F p i) := by
  cases i with
  | inl i => exact AffineEndRadii.freeze_compatible _ _
  | inr i => exact hJ _

def signedBodyStructureMask (p : A × ℂ) (i : ι ⊕ κ) : ℝ :=
  i.elim (fun j ↦ projectiveBlockMask (u p.1) (B j) (F p))
    (fun j ↦ projectiveBlockBodyWeight (u p.1) (Q j) (F p))

omit [Fintype ι] [Fintype κ] in
theorem signedBodyStructureMask_mem_Icc (p : A × ℂ) (i : ι ⊕ κ) :
    signedBodyStructureMask B Q u F p i ∈ Icc 0 1 := by
  cases i with
  | inl i => exact projectiveBlockMask_mem_Icc _ _ _
  | inr i => exact projectiveBlockBodyWeight_mem_Icc _ _ _

/-- The finite angular and body models use compatible interpolation throughout the signed neighborhood. -/
def signedBodyStructure (p : A × ℂ) : SmoothAlmostComplexStructure I M :=
  simplexMaskStructure h₀ (signedBodyStructureCandidate D B Q J u F p)
    (signedBodyStructureCandidate_compatible D B Q J hJ u F p) (signedBodyStructureMask B Q u F p)
    (signedBodyStructureMask_mem_Icc B Q u F p)

theorem signedBodyStructure_compatible (p : A × ℂ) :
    form.Compatible (signedBodyStructure h₀ D B Q J hJ u F p) := by
  unfold signedBodyStructure
  exact simplexMaskStructure_compatible _ _ _ _ _

section Smooth

variable [NormedAddCommGroup A] [NormedSpace ℝ A]
  (hJs : ContMDiff (𝓘(ℝ,ℂ).prod I) (I.prod 𝓘(ℝ,E →L[ℝ] E)) ∞
    (fun p : ℂ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2 ((J p.1).toEndomorphism p.2)))

def signedBodyStructureGuards (p : A × ℂ) : Prop :=
  (∀ i, SignedProjectiveBlockRegular u F (B i) p) ∧
    ∀ j, u p.1 (Q j).first ≠ u p.1 (Q j).last ∧
      ∀ l, (Q j).IsNeighbor l → u p.1 (Q j).first ≠ u p.1 l

include hJs in
theorem signedBodyStructure_contMDiffAt {p : A × ℂ}
    (hu : ContDiffAt ℝ ∞ u p.1) (hF : ContDiffAt ℝ ∞ F p)
    (hReg : signedBodyStructureGuards B Q u F p) (x : M) :
    ContMDiffAt (𝓘(ℝ,A × ℂ).prod I) (I.prod 𝓘(ℝ,E →L[ℝ] E)) ∞
      (fun q : (A × ℂ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2
        ((signedBodyStructure h₀ D B Q J hJ u F q.1).toEndomorphism q.2)) (p,x) := by
  let e (q : A × ℂ) := (u q.1,F q)
  have he : ContDiffAt ℝ ∞ e p := (hu.comp p (f := Prod.fst) contDiffAt_fst).prodMk hF
  unfold signedBodyStructure
  refine simplexMaskStructure_family_contMDiffAt h₀
    (fun i q ↦ signedBodyStructureCandidate D B Q J u F q i)
    (fun i q ↦ signedBodyStructureCandidate_compatible D B Q J hJ u F q i)
    (signedBodyStructureMask B Q u F) (signedBodyStructureMask_mem_Icc B Q u F)
    (fun i ↦ ?_) (fun i ↦ ?_)
  · cases i with
    | inl i =>
      have h := hReg.1 i
      exact (projectiveBlockMask_contDiffAt (B i) (p := e p) h.radial_ne h.last_ne_output h.neighbor_ne).comp p he
    | inr i =>
      exact (projectiveBlockBodyWeight_contDiffAt (Q i) (p := e p) (hReg.2 i).1 (hReg.2 i).2).comp p he
  · cases i with
    | inl i =>
      have h := hReg.1 i
      have hc : ContDiffAt ℝ ∞ (fun a ↦ projectiveBlockCenter (u a) (B i)) p.1 :=
        (projectiveBlockCenter_contDiffAt (B i) h.first_ne_output).comp p.1 (f := u) hu
      have ht := (affineSourceTime_contDiffAt_of_slitPlane hF hc h.branch).contMDiffAt
      simpa only [signedBodyStructureCandidate,Sum.elim_inl,freezeSmooth_endomorphism,Function.comp_def] using
        ((D i).complexStructure.contMDiff_tangentEndomorphism.contMDiffAt.comp (p,x)
          ((ht.comp (p,x) contMDiffAt_fst).prodMk contMDiffAt_snd))
    | inr i =>
      have hCore := ((projectiveBlockCoreCoordinate_contDiffAt (Q i) (p := e p) (hReg.2 i).1).comp p he).contMDiffAt
      exact hJs.contMDiffAt.comp (p,x) ((hCore.comp (p,x) contMDiffAt_fst).prodMk contMDiffAt_snd)

omit [NormedSpace ℝ A] in
theorem signedBodyStructureGuards_eventually {p : A × ℂ}
    (hu : ContinuousAt u p.1) (hF : ContinuousAt F p)
    (hReg : signedBodyStructureGuards B Q u F p) :
    ∀ᶠ q in 𝓝 p, signedBodyStructureGuards B Q u F q := by
  have hMark (j : Fin n) : ContinuousAt (fun q : A × ℂ ↦ u q.1 j) p :=
    (continuous_apply j).continuousAt.comp (hu.comp continuousAt_fst)
  refine (eventually_all.2 fun i ↦ (hReg.1 i).eventually hu hF).and (eventually_all.2 fun j ↦ ?_)
  refine (((hMark (Q j).first).sub (hMark (Q j).last)).eventually_ne
    (sub_ne_zero.mpr (hReg.2 j).1)).mono (fun _ h ↦ sub_ne_zero.mp h) |>.and (eventually_all.2 fun l ↦ ?_)
  by_cases hl : (Q j).IsNeighbor l
  · exact (((hMark (Q j).first).sub (hMark l)).eventually_ne (sub_ne_zero.mpr ((hReg.2 j).2 l hl))).mono
      (fun _ h _ ↦ sub_ne_zero.mp h)
  · exact Eventually.of_forall fun _ h ↦ (hl h).elim

include hJs in
/-- The same signed neighborhood has joint smoothness at every target point. -/
theorem signedBodyStructure_exists_open_smooth {U : Set A} {V : Set (A × ℂ)} {p : A × ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hu : ContDiffOn ℝ ∞ u U) (hF : ContDiffOn ℝ ∞ F V)
    (hpU : p.1 ∈ U) (hpV : p ∈ V) (hReg : signedBodyStructureGuards B Q u F p) :
    ∃ W : Set (A × ℂ), IsOpen W ∧ p ∈ W ∧ W ⊆ V ∧ MapsTo Prod.fst W U ∧
      ContMDiffOn (𝓘(ℝ,A × ℂ).prod I) (I.prod 𝓘(ℝ,E →L[ℝ] E)) ∞
        (fun q : (A × ℂ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2
          ((signedBodyStructure h₀ D B Q J hJ u F q.1).toEndomorphism q.2)) (W ×ˢ univ) := by
  have ht := signedBodyStructureGuards_eventually B Q u F
    ((hu p.1 hpU).contDiffAt (hU.mem_nhds hpU)).continuousAt
    ((hF p hpV).contDiffAt (hV.mem_nhds hpV)).continuousAt hReg
  have hW : {q | q ∈ V ∧ q.1 ∈ U ∧ signedBodyStructureGuards B Q u F q} ∈ 𝓝 p := by
    filter_upwards [hV.mem_nhds hpV,(hU.preimage continuous_fst).mem_nhds hpU,ht] with q hqV hqU hq
    exact ⟨hqV,hqU,hq⟩
  obtain ⟨W,hWV,hO,hpW⟩ := mem_nhds_iff.mp hW
  refine ⟨W,hO,hpW,fun _ h ↦ (hWV h).1,fun _ h ↦ (hWV h).2.1,?_⟩
  intro q hq
  obtain ⟨hqV,hqU,hqR⟩ := hWV hq.1
  exact (signedBodyStructure_contMDiffAt h₀ D B Q J hJ u F hJs
    ((hu _ hqU).contDiffAt (hU.mem_nhds hqU))
    ((hF _ hqV).contDiffAt (hV.mem_nhds hqV)) hqR q.2).contMDiffWithinAt

end Smooth

/-- Readback depends only on the nonzero weights. This gives the exact parent readback
and the exact component readback under the two embeddings of angular and body indices. -/
theorem signedBodyStructure_eq_of_readback {O : Type} {m : ℕ}
    (P : O → O → StripData form) (X : Fin (m+1) → O) (d : PolygonDomain m) {z : ℂ} (hz : z ∈ d.surface)
    (p : A × ℂ) (e : (ι ⊕ κ) ↪ (ConsecutiveMarkBlock m ⊕ ConsecutiveMarkBlock m))
    (hMask : ∀ i, signedBodyStructureMask B Q u F p i = blockBodyStructureMask d z (e i))
    (hCandidate : ∀ i, signedBodyStructureCandidate D B Q J u F p i =
      blockBodyStructureCandidate P X J d z (e i))
    (hZero : ∀ i, i ∉ range e → blockBodyStructureMask d z i = 0) :
    signedBodyStructure h₀ D B Q J hJ u F p = blockBodyStructure P X h₀ J hJ d z := by
  classical
  have hSep (i j : ι ⊕ κ) (hij : i ≠ j) (hi : signedBodyStructureMask B Q u F p i ≠ 0) :
      signedBodyStructureMask B Q u F p j = 0 := by
    rw [hMask i] at hi
    rw [hMask j]
    exact blockBodyStructureMask_disjoint d hz _ _ (e.injective.ne hij) hi
  apply compatibleStructure_eq_of_cayley_eq h₀ (signedBodyStructure_compatible h₀ D B Q J hJ u F p)
    (blockBodyStructure_compatible P X h₀ J hJ d z)
  intro x
  have hS := simplexMaskStructure_cayley_of_disjoint h₀
    (signedBodyStructureCandidate D B Q J u F p) (signedBodyStructureCandidate_compatible D B Q J hJ u F p)
    (signedBodyStructureMask B Q u F p) (signedBodyStructureMask_mem_Icc B Q u F p) hSep x
  change (J₀.almostComplexStructureAt x).cayley
    ((signedBodyStructure h₀ D B Q J hJ u F p).almostComplexStructureAt x) = _ at hS
  rw [hS,blockBodyStructure_cayley P X h₀ J hJ d hz x]
  let f (i : ConsecutiveMarkBlock m ⊕ ConsecutiveMarkBlock m) := blockBodyStructureMask d z i •
    (J₀.almostComplexStructureAt x).cayley
      ((blockBodyStructureCandidate P X J d z i).almostComplexStructureAt x)
  simp only [hMask,hCandidate]
  change ∑ i, f (e i) = ∑ i, f i
  symm
  calc
    ∑ i, f i = ∑ i ∈ Finset.univ.image e, f i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hi' : i ∉ range e := fun ⟨j,hj⟩ ↦ hi (Finset.mem_image.2 ⟨j,Finset.mem_univ _,hj⟩)
      simp only [f,hZero i hi',zero_smul]
    _ = _ := Finset.sum_image e.injective.injOn

end JainFirst.NativeInterface.V2

