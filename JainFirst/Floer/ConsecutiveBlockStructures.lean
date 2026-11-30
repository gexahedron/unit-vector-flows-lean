module

public import JainFirst.Floer.ConsecutiveBlockHamiltonians
public import JainFirst.NativeInterface.V2.ConsecutiveBlockSeparation
public import JainFirst.Floer.CompatibleStructureGluing
public import JainFirst.StripCayleyAtlas
import all JainFirst.StripCayleyAtlas
import all JainFirst.Floer.ConsecutiveBlockHamiltonians
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CayleyPath
import all JainFirst.Floer.AffinePreparedPairStructures
import all JainFirst.Floer.AffineNeckHamiltonian
import all JainFirst.Floer.UnaryStripPerturbations
import Mathlib.Order.Filter.Finite

/-! The compatible structure paired with the actual consecutive-block Hamiltonian. -/

open Bundle Complex Filter Function Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.UnaryStrip MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}
  {n : ℕ}

private def goodBlockPoint (d : PolygonDomain n) (z : ℂ) : Prop :=
  ∀ i : Fin n, outputHalfPlaneCoordinate d z ≠ (finiteCoordinate d i : ℂ)

private theorem goodBlockPoint_of_surface (d : PolygonDomain n) {z : ℂ} (hz : z ∈ d.surface) :
    goodBlockPoint d z := fun i ↦ outputHalfPlaneCoordinate_ne_mark d hz i

private abbrev maskAt (d : PolygonDomain n) (z : ℂ) (B : ConsecutiveMarkBlock n) : ℝ :=
  blockMask (finiteCoordinate d) B (outputHalfPlaneCoordinate d z)

private def blockStructureWeight (d : PolygonDomain n) (z : ℂ)
    (i : Option (ConsecutiveMarkBlock n)) : ℝ := by
  classical
  exact if goodBlockPoint d z then i.elim (1 - ∑ B, maskAt d z B) (maskAt d z) else i.elim 1 (fun _ ↦ 0)

private theorem blockStructureWeight_sum (d : PolygonDomain n) (z : ℂ) :
    ∑ i, blockStructureWeight d z i = 1 := by
  classical
  by_cases h : goodBlockPoint d z
  · simp only [Fintype.sum_option, blockStructureWeight, ite_eq_left h, Option.elim_none,
      Option.elim_some, sub_add_cancel]
  · simp [Fintype.sum_option, blockStructureWeight, h]

private theorem blockStructureWeight_nonneg (d : PolygonDomain n) (z : ℂ)
    (i : Option (ConsecutiveMarkBlock n)) : 0 ≤ blockStructureWeight d z i := by
  classical
  by_cases h : goodBlockPoint d z
  · cases i with
    | none =>
      simpa only [blockStructureWeight, ite_eq_left h, Option.elim_none, sub_nonneg] using
        blockMask_sum_le_one (coordinate_strictMono d) h
    | some B =>
      simpa only [blockStructureWeight, ite_eq_left h, Option.elim_some] using
        blockMask_nonneg (finiteCoordinate d) B (outputHalfPlaneCoordinate d z)
  · cases i <;> simp [blockStructureWeight, h]

private def blockStructureCandidate (P : O → O → StripData form) (X : Fin (n + 1) → O)
    (d : PolygonDomain n) (z : ℂ) (i : Option (ConsecutiveMarkBlock n)) : SmoothAlmostComplexStructure I M :=
  i.elim J₀ (fun B ↦ (blockPairData P X B).complexStructure.freezeSmooth (affineNeckTime d B.first z))

omit [FiniteDimensional ℝ E] in
private theorem blockStructureCandidate_compatible (P : O → O → StripData form) (X : Fin (n + 1) → O)
    (h₀ : form.Compatible J₀) (d : PolygonDomain n) (z : ℂ) (i : Option (ConsecutiveMarkBlock n)) :
    form.Compatible (blockStructureCandidate (J₀ := J₀) P X d z i) := by
  cases i with
  | none => exact h₀
  | some B =>
    change form.Compatible ((blockPairData P X B).complexStructure.freezeSmooth (affineNeckTime d B.first z))
    exact MarkedAffineSplice.AffineEndRadii.freeze_compatible _ _

/-- The actual masked compatible field with the chosen ordered pair structures. -/
def blockStructure (P : O → O → StripData form) (X : Fin (n + 1) → O) (h₀ : form.Compatible J₀)
    (d : PolygonDomain n) (z : ℂ) : SmoothAlmostComplexStructure I M :=
  compatibleStructureBlend h₀ (blockStructureCandidate (J₀ := J₀) P X d z)
    (blockStructureCandidate_compatible P X h₀ d z) (blockStructureWeight d z)
    (blockStructureWeight_nonneg d z) (blockStructureWeight_sum d z)

theorem blockStructure_compatible (P : O → O → StripData form) (X : Fin (n + 1) → O)
    (h₀ : form.Compatible J₀) (d : PolygonDomain n) (z : ℂ) :
    form.Compatible (blockStructure P X h₀ d z) := by
  unfold blockStructure
  exact compatibleStructureBlend_compatible _ _ _ _ _ _

/-- The Cayley coordinate on the actual source surface is the finite masked sum. -/
theorem blockStructure_cayley (P : O → O → StripData form) (X : Fin (n + 1) → O)
    (h₀ : form.Compatible J₀) (d : PolygonDomain n) {z : ℂ} (hz : z ∈ d.surface) (x : M) :
    (J₀.almostComplexStructureAt x).cayley ((blockStructure P X h₀ d z).almostComplexStructureAt x) =
      ∑ B : ConsecutiveMarkBlock n, blockMask (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) •
        (J₀.almostComplexStructureAt x).cayley
        (((blockPairData P X B).complexStructure.freezeSmooth (affineNeckTime d B.first z)).almostComplexStructureAt x) := by
  rw [blockStructure, compatibleStructureBlend_cayley, Fintype.sum_option]
  simp only [blockStructureWeight, ite_eq_left (goodBlockPoint_of_surface d hz), blockStructureCandidate,
    Option.elim_none, Option.elim_some, AlmostComplexStructure.cayley_self, smul_zero, zero_add]

set_option maxHeartbeats 800000 in
/-- The weights give the actual finite sum of block Cayley operators. The reference contributes
zero in its own coordinates. -/
theorem blockStructure_toEndomorphism (P : O → O → StripData form) (X : Fin (n + 1) → O)
    (h₀ : form.Compatible J₀) (d : PolygonDomain n) {z : ℂ} (hz : z ∈ d.surface) (x : M) :
    let C := ∑ B : ConsecutiveMarkBlock n, blockMask (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) •
      cayleyFormula (J₀.toEndomorphism x)
      (((blockPairData P X B).complexStructure.freezeSmooth (affineNeckTime d B.first z)).toEndomorphism x)
    (blockStructure P X h₀ d z).toEndomorphism x = UREG.inverseCayleyFormula (J₀.toEndomorphism x) C ∧
      IsUnit (1 - C) := by
  let A := J₀.toEndomorphism x
  have hA : A * A = -1 := J₀.square_neg x
  have hself : cayleyFormula A A = 0 := by
    rw [cayleyFormula_def, hA, add_neg_cancel, zero_mul, neg_zero]
  let J := blockStructure P X h₀ d z
  have hj := (blockStructure_compatible P X h₀ d z).compatibleAt x
  have h := h₀.toContinuousLinearMap_eq_of_cayley_eq_sum x hj.tames
    (compatibleStructureBlend_cayley h₀ (blockStructureCandidate (J₀ := J₀) P X d z)
      (blockStructureCandidate_compatible P X h₀ d z) (blockStructureWeight d z)
      (blockStructureWeight_nonneg d z) (blockStructureWeight_sum d z) x)
  have he : LinearMap.toContinuousLinearMap (J.almostComplexStructureAt x).toLinearMap = J.toEndomorphism x :=
    ContinuousLinearMap.coe_injective (J.almostComplexStructureAt_toLinearMap x)
  change LinearMap.toContinuousLinearMap (J.almostComplexStructureAt x).toLinearMap = _ ∧ _ at h
  rw [he] at h
  simpa only [Fintype.sum_option, blockStructureWeight, ite_eq_left (goodBlockPoint_of_surface d hz),
    blockStructureCandidate, Option.elim_none, Option.elim_some, show cayleyFormula (J₀.toEndomorphism x)
      (J₀.toEndomorphism x) = 0 from hself, smul_zero, zero_add, UREG.inverseCayleyFormula, J] using h

/-- At unit block weight the actual field is that ordered pair at its transverse neck time. -/
theorem blockStructure_eq_neck (P : O → O → StripData form) (X : Fin (n + 1) → O)
    (h₀ : form.Compatible J₀) (d : PolygonDomain n) {z : ℂ} (hz : z ∈ d.surface)
    (B : ConsecutiveMarkBlock n)
    (hB : blockMask (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) = 1) :
    blockStructure P X h₀ d z = (blockPairData P X B).complexStructure.freezeSmooth (affineNeckTime d B.first z) := by
  classical
  change maskAt d z B = 1 at hB
  have h := goodBlockPoint_of_surface d hz
  have hne : maskAt d z B ≠ 0 := by rw [hB]; exact one_ne_zero
  have hZ (C : ConsecutiveMarkBlock n) (hCB : C ≠ B) : maskAt d z C = 0 :=
    blockMask_eq_zero_of_ne_active (coordinate_strictMono d) h hCB.symm hne
  have hSum : ∑ C, maskAt d z C = 1 := by
    rw [Finset.sum_eq_single B (fun C _ hC ↦ hZ C hC) (by simp)]
    exact hB
  unfold blockStructure
  change compatibleStructureBlend _ _ _ _ _ _ = blockStructureCandidate (J₀ := J₀) P X d z (some B)
  refine compatibleStructureBlend_eq_single _ _ _ _ _ _ (some B) ?_ ?_
  · simp only [blockStructureWeight, ite_eq_left h, Option.elim_some, hB]
  · intro j hj
    cases j with
    | none => simp only [blockStructureWeight, ite_eq_left h, Option.elim_none, hSum, sub_self]
    | some C =>
      simpa only [blockStructureWeight, ite_eq_left h, Option.elim_some] using hZ C (fun hCB ↦ hj (congrArg some hCB))

private theorem blockStructureWeight_contDiffAt {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {d : A → PolygonDomain n} {z : A → ℂ} {a : A}
    (hd : ContDiffAt ℝ ∞ (fun p ↦ (d p).angle) a) (hz : ContDiffAt ℝ ∞ z a) (hS : z a ∈ (d a).surface)
    (i : Option (ConsecutiveMarkBlock n)) : ContDiffAt ℝ ∞ (fun p ↦ blockStructureWeight (d p) (z p) i) a := by
  let F (p : A) := (finiteCoordinate (d p), outputHalfPlaneCoordinate (d p) (z p))
  have hF : ContDiffAt ℝ ∞ F a :=
    (contDiffAt_pi.mpr fun j ↦ contDiffAt_finiteCoordinate hd j).prodMk
      (contDiffAt_outputHalfPlaneCoordinate hd hz hS)
  have hGood : ∀ᶠ p in 𝓝 a, goodBlockPoint (d p) (z p) := by
    apply Filter.eventually_all.2
    intro j
    have hW := (contDiffAt_outputHalfPlaneCoordinate hd hz hS).continuousAt
    have hX := Complex.ofRealCLM.continuous.continuousAt.comp (contDiffAt_finiteCoordinate hd j).continuousAt
    exact (hW.sub hX).eventually_ne (sub_ne_zero.mpr (goodBlockPoint_of_surface (d a) hS j)) |>.mono
      (fun p hp ↦ sub_ne_zero.mp hp)
  have hMask (B : ConsecutiveMarkBlock n) : ContDiffAt ℝ ∞ (fun p ↦ maskAt (d p) (z p) B) a :=
    (blockMask_contDiffAt B (p := F a) (coordinate_strictMono (d a))
      (goodBlockPoint_of_surface (d a) hS B.first)).comp a hF
  have hSmooth : ContDiffAt ℝ ∞
      (fun p ↦ i.elim (1 - ∑ B, maskAt (d p) (z p) B) (maskAt (d p) (z p))) a := by
    cases i with
    | none => exact contDiffAt_const.sub (ContDiffAt.sum fun B _ ↦ hMask B)
    | some B => exact hMask B
  apply hSmooth.congr_of_eventuallyEq
  filter_upwards [hGood] with p hp
  simp only [blockStructureWeight, ite_eq_left hp]

/-- Joint smoothness of the literal masked structure along arbitrary smooth marked-domain families. -/
theorem blockStructure_family_smooth (P : O → O → StripData form) (X : Fin (n + 1) → O)
    (h₀ : form.Compatible J₀) {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {d : A → PolygonDomain n} {U : Set A} (hU : IsOpen U)
    (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U) :
    ContMDiffOn (𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)) (I.prod 𝓘(ℝ,E →L[ℝ] E)) ∞
      (fun p : A × ℂ × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x)
        p.2.2 ((blockStructure P X h₀ (d p.1) p.2.1).toEndomorphism p.2.2))
      {p | p.1 ∈ U ∧ p.2.1 ∈ (d p.1).surface} := by
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  let Q := 𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)
  let read (q : A × ℂ × M) : A × ℂ := (q.1,q.2.1)
  have hRead : ContMDiff Q 𝓘(ℝ,A × ℂ) ∞ read :=
    contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd)
  have hAngle : ContDiffAt ℝ ∞ (fun a : A × ℂ ↦ (d a.1).angle) (read p) :=
    ContDiffAt.comp (read p) (g := fun a : A ↦ (d a).angle) (f := Prod.fst)
      ((hd p.1 hp.1).contDiffAt (hU.mem_nhds hp.1)) contDiffAt_fst
  have hM : ContMDiffAt Q I ∞ (fun q : A × ℂ × M ↦ q.2.2) p :=
    contMDiff_snd.comp contMDiff_snd |>.contMDiffAt
  unfold blockStructure
  refine compatibleStructureBlend_contMDiffAt h₀
    (fun i (q : A × ℂ × M) ↦ blockStructureCandidate (J₀ := J₀) P X (d q.1) q.2.1 i)
    (fun i q ↦ blockStructureCandidate_compatible P X h₀ (d q.1) q.2.1 i)
    (fun i q ↦ blockStructureWeight (d q.1) q.2.1 i)
    (fun i q ↦ blockStructureWeight_nonneg (d q.1) q.2.1 i)
    (fun q ↦ blockStructureWeight_sum (d q.1) q.2.1) hM (fun i ↦ ?_) (fun i ↦ ?_)
  · have hs := (blockStructureWeight_contDiffAt (d := d ∘ Prod.fst) (z := Prod.snd) hAngle contDiffAt_snd hp.2 i).contMDiffAt
    exact hs.comp p hRead.contMDiffAt
  · cases i with
    | none => exact (J₀.toEndomorphism.contMDiff p.2.2).comp p hM
    | some B =>
      have ht := (affineNeckTime_contDiffAt_comp (d := d ∘ Prod.fst) (z := Prod.snd)
        hAngle contDiffAt_snd hp.2 B.first).contMDiffAt
      have hTime : ContMDiffAt Q 𝓘(ℝ) ∞ (fun q : A × ℂ × M ↦ affineNeckTime (d q.1) B.first q.2.1) p :=
        ht.comp p hRead.contMDiffAt
      simpa only [blockStructureCandidate, Option.elim_some, freezeSmooth_endomorphism, Function.comp_def]
        using ((blockPairData P X B).complexStructure.contMDiff_tangentEndomorphism.contMDiffAt.comp p
          (hTime.prodMk hM))

/-- Common pair endpoint structures give the chosen reference on the whole punctured boundary. -/
theorem blockStructure_boundary (P : O → O → StripData form) (X : Fin (n + 1) → O)
    (h₀ : form.Compatible J₀)
    (hP : ∀ a b t, t = 0 ∨ t = 1 → (P a b).complexStructure.freezeSmooth t = J₀)
    (d : PolygonDomain n) {z : ℂ} (hz : z ∈ d.surface) (hb : z ∈ discBoundary) :
    blockStructure P X h₀ d z = J₀ := by
  unfold blockStructure
  apply compatibleStructureBlend_eq_of_support _ _ _ _ _ _ h₀
  intro i _
  cases i with
  | none => rfl
  | some B =>
    change (blockPairData P X B).complexStructure.freezeSmooth (affineNeckTime d B.first z) = J₀
    unfold blockPairData
    exact hP _ _ _ (unaryTime_boundary _ (surface_subset_affineNeck d _ hz) hb)

/-- The reference is retained near any chord graph where the chosen pair paths are fixed. -/
theorem blockStructure_endomorphism_eq_ref (P : O → O → StripData form) (X : Fin (n + 1) → O)
    (h₀ : form.Compatible J₀) (d : PolygonDomain n) {z : ℂ} (hz : z ∈ d.surface) (x : M)
    (hP : ∀ B : ConsecutiveMarkBlock n, blockMask (finiteCoordinate d) B (outputHalfPlaneCoordinate d z) ≠ 0 →
      ∀ t ∈ Icc (0 : ℝ) 1,
      (blockPairData P X B).complexStructure.tangentEndomorphism (t,x) = J₀.toEndomorphism x) :
    (blockStructure P X h₀ d z).toEndomorphism x = J₀.toEndomorphism x := by
  unfold blockStructure
  apply compatibleStructureBlend_endomorphism_eq_ref
  intro i hi
  cases i with
  | none => rfl
  | some B =>
    rw [blockStructureCandidate, Option.elim_some, freezeSmooth_endomorphism]
    apply hP B _ _ (unaryStripCoordinate_mem _ (surface_subset_affineNeck d _ hz))
    simpa only [blockStructureWeight, ite_eq_left (goodBlockPoint_of_surface d hz), Option.elim_some] using hi

/-- The same actual masked structure is read on an arbitrary representative and its marked
stable normalizer. Both the mask and the strip time are transported by the same automorphism. -/
theorem blockStructure_stableNormalizer (P : O → O → StripData form) (X : Fin (n + 1) → O)
    (h₀ : form.Compatible J₀) (d : PolygonDomain n) (hn : 2 ≤ n) {z : ℂ} (hz : z ∈ d.surface) :
    blockStructure P X h₀ (stableNormalizedDomain hn d).val ((stableNormalizer hn d).toFun z) =
      blockStructure P X h₀ d z := by
  let D := (stableNormalizedDomain hn d).val
  let f := stableNormalizer hn d
  let A := stableNormalizationAffine d hn
  have hZ : f.toFun z ∈ D.surface := PolygonDomain.mapsTo_surface_of_punctures f
    (stableNormalizer_puncture hn d) hz
  have hMask (B : ConsecutiveMarkBlock n) : maskAt D (f.toFun z) B = maskAt d z B := by
    have hCoordinates : finiteCoordinate D = fun i ↦ A.scale * finiteCoordinate d i + A.offset :=
      funext (stableNormalizationAffine_finiteCoordinate d hn)
    change blockMask (finiteCoordinate D) B (outputHalfPlaneCoordinate D (f.toFun z)) = _
    rw [hCoordinates, stableNormalizer_outputHalfPlaneCoordinate_affine d hn hz]
    exact blockMask_affine _ _ _ A.scale_pos _
  have hWeight : blockStructureWeight D (f.toFun z) = blockStructureWeight d z := by
    funext i
    cases i <;> simp only [blockStructureWeight, ite_eq_left (goodBlockPoint_of_surface D hZ),
      ite_eq_left (goodBlockPoint_of_surface d hz), Option.elim_none, Option.elim_some, hMask]
  have hStructure (i : Option (ConsecutiveMarkBlock n)) :
      blockStructureCandidate (J₀ := J₀) P X D (f.toFun z) i = blockStructureCandidate (J₀ := J₀) P X d z i := by
    cases i with
    | none => rfl
    | some B =>
      have hf : ∀ i : Fin 2, f.toFun ((affineNeckDomain d B.first).puncture i) =
          (affineNeckDomain D B.first).puncture i := by
        intro i
        fin_cases i
        · change f.toFun ((affineNeckDomain d B.first).puncture 0) = (affineNeckDomain D B.first).puncture 0
          rw [affineNeckDomain_output, affineNeckDomain_output]
          exact stableNormalizer_puncture hn d 0
        · change f.toFun ((affineNeckDomain d B.first).puncture 1) = (affineNeckDomain D B.first).puncture 1
          rw [affineNeckDomain_input, affineNeckDomain_input]
          exact stableNormalizer_puncture hn d B.first.succ
      simp only [blockStructureCandidate, Option.elim_some, affineNeckTime]
      rw [unaryTime_automorphism _ _ _ hf (surface_subset_affineNeck d _ hz)]
  change blockStructure P X h₀ D (f.toFun z) = blockStructure P X h₀ d z
  refine compatibleStructure_eq_of_cayley_eq h₀ (blockStructure_compatible P X h₀ D _)
    (blockStructure_compatible P X h₀ d z) fun x ↦ ?_
  simp only [blockStructure, compatibleStructureBlend_cayley, hWeight, hStructure]

end JainFirst.NativeInterface.V2

