module

public import JainFirst.Floer.ConsecutiveBlockBodyStructures
public import JainFirst.Floer.ConsecutiveBlockCoreCalculus
import all JainFirst.Floer.ConsecutiveBlockCoreMasks
import all JainFirst.Floer.ConsecutiveBlockBodySupport
import all JainFirst.Floer.ConsecutiveBlockBodyStructures
import all JainFirst.Floer.AffineMovingPreparedStructures
import all JainFirst.Floer.AffineHarmonicNormalization
import all JainFirst.Floer.AffineSourceNeckCovectors
import all JainFirst.Floer.SimplexMaskStructures
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts

/-! Joint smoothness and exact representative invariance for the perturbed entire block bodies. -/

open Bundle Complex Function Set TauCeti
open scoped ContDiff Manifold

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.UnaryStrip MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  {n : ℕ} (P : O → O → StripData form) (X : Fin (n+1) → O) (h₀ : form.Compatible J₀)

local notation "Index" => ConsecutiveMarkBlock n ⊕ ConsecutiveMarkBlock n

set_option maxHeartbeats 1600000 in
/-- Both the source body and the compatible profile may vary smoothly in the same parameters. -/
theorem blockBodyStructure_family_smooth
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {d : A → PolygonDomain n} {U : Set A} (hU : IsOpen U)
    (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U)
    (J : A → ℂ → SmoothAlmostComplexStructure I M) (hJ : ∀ a z, form.Compatible (J a z))
    (hJs : ContMDiff (𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)) (I.prod 𝓘(ℝ,E →L[ℝ] E)) ∞
      (fun p : A × ℂ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2.2 ((J p.1 p.2.1).toEndomorphism p.2.2))) :
    ContMDiffOn (𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)) (I.prod 𝓘(ℝ,E →L[ℝ] E)) ∞
      (fun p : A × ℂ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2.2
        ((blockBodyStructure P X h₀ (J p.1) (hJ p.1) (d p.1) p.2.1).toEndomorphism p.2.2))
      {p | p.1 ∈ U ∧ p.2.1 ∈ (d p.1).surface} := by
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  let Q := 𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)
  let read (q : A × ℂ × M) : A × ℂ := (q.1,q.2.1)
  have hRead : ContMDiff Q 𝓘(ℝ,A × ℂ) ∞ read :=
    contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd)
  have hAngle : ContDiffAt ℝ ∞ (fun a : A × ℂ ↦ (d a.1).angle) (read p) :=
    ((hd p.1 hp.1).contDiffAt (hU.mem_nhds hp.1)).comp (read p) (f := Prod.fst) contDiffAt_fst
  have hM : ContMDiffAt Q I ∞ (fun q : A × ℂ × M ↦ q.2.2) p :=
    (contMDiff_snd.comp contMDiff_snd).contMDiffAt
  let F (q : A × ℂ) := (finiteCoordinate (d q.1),outputHalfPlaneCoordinate (d q.1) q.2)
  have hF : ContDiffAt ℝ ∞ F (read p) :=
    (contDiffAt_pi.mpr fun j ↦ contDiffAt_finiteCoordinate hAngle j).prodMk
      (contDiffAt_outputHalfPlaneCoordinate hAngle contDiffAt_snd hp.2)
  have hx : StrictMono (F (read p)).1 := coordinate_strictMono _
  let a (q : A × ℂ) (i : Index) := blockBodyStructureMask (d q.1) q.2 i
  have hCore (B : ConsecutiveMarkBlock n) : ContDiffAt ℝ ∞
      (fun q : A × ℂ ↦ blockCoreCoordinate (F q).1 B (F q).2) (read p) :=
    (blockCoreCoordinate_contDiffAt B (p := F (read p)) hx).comp _ hF
  have hMask (i : Index) : ContDiffAt ℝ ∞ (fun q ↦ a q i) (read p) := by
    cases i with
    | inl B =>
      exact (blockMask_contDiffAt B (p := F (read p)) hx
        (outputHalfPlaneCoordinate_ne_mark _ hp.2 B.first)).comp _ hF
    | inr B =>
      exact ((blockExteriorWeight_contDiffAt B (p := F (read p)) hx).comp _ hF).mul
        (blockCoreBump_contDiff.contDiffAt.comp _ (hCore B))
  unfold blockBodyStructure simplexMaskStructure
  refine compatibleStructureBlend_contMDiffAt (ι := Option Index) h₀
    (fun i (q : A × ℂ × M) ↦ i.elim J₀ (blockBodyStructureCandidate P X (J q.1) (d q.1) q.2.1))
    (fun i q ↦ by cases i with
      | none => exact h₀
      | some j => exact blockBodyStructureCandidate_compatible P X (J q.1) (hJ q.1) (d q.1) q.2.1 j)
    (fun i q ↦ simplexMaskWeight (a (read q)) i)
    (fun i q ↦ simplexMaskWeight_nonneg _ (fun j ↦ (blockBodyStructureMask_mem_Icc _ _ j).1)
      (fun j ↦ (blockBodyStructureMask_mem_Icc _ _ j).2) i)
    (fun q ↦ simplexMaskWeight_sum (a (read q))) hM (fun i ↦ ?_) (fun i ↦ ?_)
  · exact (simplexMaskWeight_contDiffAt a hMask i).contMDiffAt.comp p hRead.contMDiffAt
  · rcases i with _ | (B | B)
    · exact (J₀.toEndomorphism.contMDiff p.2.2).comp p hM
    · have ht := (affineNeckTime_contDiffAt_comp (d := d ∘ Prod.fst) (z := Prod.snd)
        hAngle contDiffAt_snd hp.2 B.first).contMDiffAt.comp p hRead.contMDiffAt
      simpa only [blockBodyStructureCandidate,Option.elim_some,Sum.elim_inl,freezeSmooth_endomorphism,
        Function.comp_def,read] using
        ((blockPairData P X B).complexStructure.contMDiff_tangentEndomorphism.contMDiffAt.comp p (ht.prodMk hM))
    · let r (q : A × ℂ × M) : A × ℂ × M :=
        (q.1,blockCoreCoordinate (F (read q)).1 B (F (read q)).2,q.2.2)
      have hr : ContMDiffAt Q Q ∞ r p :=
        contMDiffAt_fst.prodMk (((hCore B).contMDiffAt.comp p hRead.contMDiffAt).prodMk hM)
      exact hJs.contMDiffAt.comp p hr

variable (J : ℂ → SmoothAlmostComplexStructure I M) (hJ : ∀ q, form.Compatible (J q))
  (d : PolygonDomain n)

theorem blockBodyStructure_boundary
    (hP : ∀ a b t, t = 0 ∨ t = 1 → (P a b).complexStructure.freezeSmooth t = J₀)
    {z : ℂ} (hz : z ∈ d.surface) (hb : z ∈ discBoundary) :
    blockBodyStructure P X h₀ J hJ d z = J₀ := by
  have hN : ‖(outputFrame d).toFun z‖ = 1 :=
    mem_sphere_zero_iff_norm.mp ((outputFrame d).boundary hb)
  have hIm : (outputHalfPlaneCoordinate d z).im = 0 := by
    simpa [outputHalfPlaneCoordinate,inverseCayley,normSq_eq_norm_sq,hN,sub_eq_add_neg] using
      im_I_mul_sub_div_add (1 : ℂ) (-((outputFrame d).toFun z))
  exact (blockBodyStructure_eq_base_on_real P X h₀ J hJ d hz hIm.le).trans
    (blockStructure_boundary P X h₀ hP d hz hb)

/-- The very same marked reparametrization preserves the dimensionless body coordinate and the
prescribed angular time. -/
theorem blockBodyStructure_stableNormalizer (hn : 2 ≤ n) {z : ℂ} (hz : z ∈ d.surface) :
    blockBodyStructure P X h₀ J hJ (stableNormalizedDomain hn d).val ((stableNormalizer hn d).toFun z) =
      blockBodyStructure P X h₀ J hJ d z := by
  let D := (stableNormalizedDomain hn d).val
  let f := stableNormalizer hn d
  let A := stableNormalizationAffine d hn
  let w := outputHalfPlaneCoordinate d z
  have hZ : f.toFun z ∈ D.surface := PolygonDomain.mapsTo_surface_of_punctures f
    (stableNormalizer_puncture hn d) hz
  have hX : finiteCoordinate D = fun i ↦ A.scale * finiteCoordinate d i + A.offset :=
    funext (stableNormalizationAffine_finiteCoordinate d hn)
  have hW : outputHalfPlaneCoordinate D (f.toFun z) = (A.scale : ℂ) * w + (A.offset : ℂ) :=
    stableNormalizer_outputHalfPlaneCoordinate_affine d hn hz
  have hMask (i : Index) : blockBodyStructureMask D (f.toFun z) i = blockBodyStructureMask d z i := by
    cases i with
    | inl B =>
      simp only [blockBodyStructureMask,Sum.elim_inl]
      rw [hX,hW,blockMask_affine _ _ _ A.scale_pos]
    | inr B =>
      simp only [blockBodyStructureMask,Sum.elim_inr,blockBodyWeight]
      rw [hX,hW,blockExteriorWeight_affine _ _ _ A.scale_pos,blockCoreCoordinate_affine _ _ _ A.scale_pos]
  have hJ' (i : Index) :
      blockBodyStructureCandidate P X J D (f.toFun z) i = blockBodyStructureCandidate P X J d z i := by
    cases i with
    | inl B =>
      simp only [blockBodyStructureCandidate,Sum.elim_inl]
      rw [affineNeckTime_eq_stripLog_of_posAffine D B.first (f.toFun z) w A.scale_pos hW
        (congrFun hX B.first),affineNeckTime_coordinate]
    | inr B =>
      simp only [blockBodyStructureCandidate,Sum.elim_inr]
      rw [hX,hW,blockCoreCoordinate_affine _ _ _ A.scale_pos]
  apply compatibleStructure_eq_of_cayley_eq h₀
    (blockBodyStructure_compatible P X h₀ J hJ D _) (blockBodyStructure_compatible P X h₀ J hJ d z)
  intro x
  rw [blockBodyStructure_cayley P X h₀ J hJ D hZ x,blockBodyStructure_cayley P X h₀ J hJ d hz x]
  exact Finset.sum_congr rfl (fun i _ ↦ by rw [hMask i,hJ' i])

end JainFirst.NativeInterface.V2

