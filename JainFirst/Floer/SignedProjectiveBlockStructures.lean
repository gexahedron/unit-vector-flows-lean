module

public import JainFirst.Floer.ConsecutiveBlockStructures
public import JainFirst.Floer.ProjectiveBlockStructures
public import JainFirst.Floer.SignedProjectiveBlockCovectorModels
import all JainFirst.Floer.SignedProjectiveBlockCovectorModels
import all JainFirst.Floer.AffineSourceNeckCovectors
import all JainFirst.Floer.AffinePreparedPairStructures
import all JainFirst.Floer.UnaryStripPerturbations
import Mathlib.Order.Filter.Finite

/-! Compatible block structures on an actual signed half-plane source model. -/

open Bundle Complex Filter Function Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.UnaryStrip MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {A E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  {n : ℕ} {ι : Type} [Fintype ι] (h₀ : form.Compatible J₀)
  (D : ι → StripData form) (B : ι → ConsecutiveMarkBlock n)
  (u : A → Fin n → ℂ) (F : A × ℂ → ℂ)

/-- The actual signed local structure uses the same projective masks, true strip time, and
compatible pair paths as the geometric interpolation. -/
def signedProjectiveBlockStructure (p : A × ℂ) : SmoothAlmostComplexStructure I M :=
  simplexMaskStructure h₀ (fun i ↦ (D i).complexStructure.freezeSmooth
      (affineSourceTime F (fun a ↦ projectiveBlockCenter (u a) (B i)) p))
    (fun _ ↦ MarkedAffineSplice.AffineEndRadii.freeze_compatible _ _)
    (fun i ↦ projectiveBlockMask (u p.1) (B i) (F p)) (fun _ ↦ projectiveBlockMask_mem_Icc _ _ _)

theorem signedProjectiveBlockStructure_compatible (p : A × ℂ) :
    form.Compatible (signedProjectiveBlockStructure h₀ D B u F p) := by
  unfold signedProjectiveBlockStructure
  exact simplexMaskStructure_compatible _ _ _ _ _

section Smooth

variable [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Joint smoothness at a signed point holds on its genuine logarithm branch. -/
theorem signedProjectiveBlockStructure_contMDiffAt {p : A × ℂ}
    (hu : ContDiffAt ℝ ∞ u p.1) (hF : ContDiffAt ℝ ∞ F p)
    (hReg : ∀ i, SignedProjectiveBlockRegular u F (B i) p) (x : M) :
    ContMDiffAt (𝓘(ℝ,A × ℂ).prod I) (I.prod 𝓘(ℝ,E →L[ℝ] E)) ∞
      (fun q : (A × ℂ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2
        ((signedProjectiveBlockStructure h₀ D B u F q.1).toEndomorphism q.2)) (p,x) := by
  unfold signedProjectiveBlockStructure
  refine simplexMaskStructure_family_contMDiffAt h₀
    (fun i q ↦ (D i).complexStructure.freezeSmooth (affineSourceTime F (fun a ↦ projectiveBlockCenter (u a) (B i)) q))
    (fun _ _ ↦ MarkedAffineSplice.AffineEndRadii.freeze_compatible _ _)
    (fun q i ↦ projectiveBlockMask (u q.1) (B i) (F q)) (fun _ _ ↦ projectiveBlockMask_mem_Icc _ _ _)
    (fun i ↦ ?_) (fun i ↦ ?_)
  · let e (q : A × ℂ) := (u q.1,F q)
    have he : ContDiffAt ℝ ∞ e p := (hu.comp p (f := Prod.fst) contDiffAt_fst).prodMk hF
    exact (projectiveBlockMask_contDiffAt (B i) (p := e p) (hReg i).radial_ne
      (hReg i).last_ne_output (hReg i).neighbor_ne).comp p (f := e) he
  · have hc : ContDiffAt ℝ ∞ (fun a ↦ projectiveBlockCenter (u a) (B i)) p.1 :=
      (projectiveBlockCenter_contDiffAt (B i) (hReg i).first_ne_output).comp p.1 (f := u) hu
    have ht := (affineSourceTime_contDiffAt_of_slitPlane hF hc (hReg i).branch).contMDiffAt
    simpa only [freezeSmooth_endomorphism, Function.comp_def] using
      ((D i).complexStructure.contMDiff_tangentEndomorphism.contMDiffAt.comp (p,x)
        ((ht.comp (p,x) contMDiffAt_fst).prodMk contMDiffAt_snd))

/-- A single open signed neighborhood works at all target points. -/
theorem signedProjectiveBlockStructure_exists_open_smooth {S : Set (A × ℂ)} {U : Set A}
    (hS : IsOpen S) (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F S) (hu : ContDiffOn ℝ ∞ u U)
    {p : A × ℂ} (hp : p ∈ S) (hpU : p.1 ∈ U) (hReg : ∀ i, SignedProjectiveBlockRegular u F (B i) p) :
    ∃ V : Set (A × ℂ), IsOpen V ∧ p ∈ V ∧ V ⊆ S ∧ MapsTo Prod.fst V U ∧
      ContMDiffOn (𝓘(ℝ,A × ℂ).prod I) (I.prod 𝓘(ℝ,E →L[ℝ] E)) ∞
        (fun q : (A × ℂ) × M ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) q.2
          ((signedProjectiveBlockStructure h₀ D B u F q.1).toEndomorphism q.2)) (V ×ˢ univ) := by
  let G : Set (A × ℂ) := {q | q ∈ S ∧ q.1 ∈ U ∧ ∀ i, SignedProjectiveBlockRegular u F (B i) q}
  have hG : G ∈ 𝓝 p := by
    filter_upwards [hS.mem_nhds hp,(hU.preimage continuous_fst).mem_nhds hpU,eventually_all.2 fun i ↦
      (hReg i).eventually ((hu p.1 hpU).contDiffAt (hU.mem_nhds hpU)).continuousAt
        ((hF p hp).contDiffAt (hS.mem_nhds hp)).continuousAt] with q hq hqU hqG
    exact ⟨hq,hqU,hqG⟩
  obtain ⟨V,hVG,hV,hpV⟩ := mem_nhds_iff.mp hG
  refine ⟨V,hV,hpV,fun _ h ↦ (hVG h).1,fun _ h ↦ (hVG h).2.1,?_⟩
  intro q hq
  obtain ⟨hS',hU',hR⟩ := hVG hq.1
  exact (signedProjectiveBlockStructure_contMDiffAt h₀ D B u F
    ((hu q.1.1 hU').contDiffAt (hU.mem_nhds hU')) ((hF q.1 hS').contDiffAt (hS.mem_nhds hS')) hR q.2).contMDiffWithinAt

end Smooth

/-- Exact readback when the signed summands exhaust the actual mask support. The index mapping
can identify the expanded parent blocks or the observed component blocks at the corner. -/
theorem signedProjectiveBlockStructure_eq_of_readback {O : Type} {m : ℕ}
    (P : O → O → StripData form) (X : Fin (m + 1) → O) (d : PolygonDomain m) {z : ℂ} (hz : z ∈ d.surface)
    (p : A × ℂ) (e : ι ↪ ConsecutiveMarkBlock m)
    (hMask : ∀ i, projectiveBlockMask (u p.1) (B i) (F p) =
      blockMask (finiteCoordinate d) (e i) (outputHalfPlaneCoordinate d z))
    (hCandidate : ∀ i, (D i).complexStructure.freezeSmooth
      (affineSourceTime F (fun a ↦ projectiveBlockCenter (u a) (B i)) p) =
      (blockPairData P X (e i)).complexStructure.freezeSmooth (affineNeckTime d (e i).first z))
    (hZero : ∀ C : ConsecutiveMarkBlock m, C ∉ range e →
      blockMask (finiteCoordinate d) C (outputHalfPlaneCoordinate d z) = 0) :
    signedProjectiveBlockStructure h₀ D B u F p = blockStructure P X h₀ d z := by
  classical
  let mask (i : ι) := projectiveBlockMask (u p.1) (B i) (F p)
  let J (i : ι) := (D i).complexStructure.freezeSmooth
    (affineSourceTime F (fun a ↦ projectiveBlockCenter (u a) (B i)) p)
  have hJ (i : ι) : form.Compatible (J i) := MarkedAffineSplice.AffineEndRadii.freeze_compatible _ _
  have hSep (i j : ι) (hij : i ≠ j) (hi : mask i ≠ 0) : mask j = 0 := by
    change projectiveBlockMask (u p.1) (B i) (F p) ≠ 0 at hi
    change projectiveBlockMask (u p.1) (B j) (F p) = 0
    rw [hMask i] at hi
    rw [hMask j]
    exact blockMask_eq_zero_of_ne_active (coordinate_strictMono d)
      (fun j ↦ outputHalfPlaneCoordinate_ne_mark d hz j) (e.injective.ne hij) hi
  apply compatibleStructure_eq_of_cayley_eq h₀ (signedProjectiveBlockStructure_compatible _ _ _ _ _ _)
    (blockStructure_compatible _ _ _ _ _)
  intro x
  have hC := simplexMaskStructure_cayley_of_disjoint h₀ J hJ mask
    (fun i ↦ projectiveBlockMask_mem_Icc _ _ _) hSep x
  change (J₀.almostComplexStructureAt x).cayley
    ((signedProjectiveBlockStructure h₀ D B u F p).almostComplexStructureAt x) = _ at hC
  rw [hC, blockStructure_cayley P X h₀ d hz x]
  let f (C : ConsecutiveMarkBlock m) := blockMask (finiteCoordinate d) C (outputHalfPlaneCoordinate d z) •
    (J₀.almostComplexStructureAt x).cayley (((blockPairData P X C).complexStructure.freezeSmooth
      (affineNeckTime d C.first z)).almostComplexStructureAt x)
  simp only [mask,J,hMask,hCandidate]
  change ∑ i, f (e i) = ∑ C, f C
  symm
  calc
    ∑ C, f C = ∑ C ∈ Finset.univ.image e, f C := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro C _ hC'
      have hC'' : C ∉ range e := fun ⟨i,hi⟩ ↦ hC' (Finset.mem_image.2 ⟨i,Finset.mem_univ _,hi⟩)
      simp only [f,hZero C hC'',zero_smul]
    _ = _ := Finset.sum_image e.injective.injOn

/-- On a genuine positive fibre, exact affine marks and vanishing unmatched blocks read back the
literal parent compatible structure. No spatial derivative is needed for this structure field. -/
theorem signedProjectiveBlockStructure_eq_positive {O : Type}
    (P : O → O → StripData form) (X : Fin (n + 1) → O) (d : PolygonDomain n) {z : ℂ} (hz : z ∈ d.surface)
    (p : A × ℂ) (e : ι ↪ ConsecutiveMarkBlock n) (he : ∀ i, B i = e i)
    (hD : ∀ i, D i = blockPairData P X (e i)) (y : Fin n → ℝ) (hy : StrictMono y)
    (huReal : ∀ j, u p.1 j = realBoundaryPoint (y j)) {a b : ℝ} (ha : 0 < a)
    (hFrame : outputHalfPlaneCoordinate d z = (a : ℂ) * F p + (b : ℂ))
    (hCenter : ∀ j, finiteCoordinate d j = a * y j + b)
    (hZero : ∀ C : ConsecutiveMarkBlock n, C ∉ range e → blockMask y C (F p) = 0) :
    signedProjectiveBlockStructure h₀ D B u F p = blockStructure P X h₀ d z := by
  have hNo (j : Fin n) : F p ≠ (y j : ℂ) := by
    intro heq
    apply outputHalfPlaneCoordinate_ne_mark d hz j
    rw [hFrame,heq,hCenter j]
    push_cast
    rfl
  have hMasks (C : ConsecutiveMarkBlock n) :
      blockMask (finiteCoordinate d) C (outputHalfPlaneCoordinate d z) = blockMask y C (F p) := by
    rw [show finiteCoordinate d = fun j ↦ a * y j + b from funext hCenter,hFrame]
    exact blockMask_affine _ _ _ ha _
  refine signedProjectiveBlockStructure_eq_of_readback h₀ D B u F P X d hz p e ?_ ?_ ?_
  · intro i
    rw [he i, hMasks, funext huReal]
    exact projectiveBlockMask_real y (e i) (F p) hy (hNo (e i).first)
  · intro i
    rw [hD i,affineSourceTime,he i,projectiveBlockCenter_of_first (huReal (e i).first)]
    rw [affineNeckTime_eq_stripLog_of_posAffine d (e i).first z (F p) ha hFrame (hCenter (e i).first)]
  · intro C hC
    rw [hMasks]
    exact hZero C hC

end JainFirst.NativeInterface.V2

