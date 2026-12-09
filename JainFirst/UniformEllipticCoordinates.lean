module

public import JainFirst.HigherConvergenceCharts
import TauCeti.Geometry.Manifold.SmoothEmbedding.Extension

/-!
# Retraction coordinates for converging boundary charts

A fixed smooth embedding has a local smooth retraction. Composing this retraction with
converging target charts gives coordinate maps on an open subset of the embedding space.
Both coordinate directions converge in C², so their differentials converge jointly along
any continuously converging family of values. No derivatives of the curves occur here.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.HigherConvergence

variable {E H M V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A smooth retraction realizes both directions of a converging chart family in the
embedding space. The common coordinate windows and their C³ convergence are precisely
those supplied by `exists_converging_adaptedCharts`, after discarding a finite prefix. -/
theorem exists_retraction_coordinates {e : M → W}
    (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e) (p : M)
    (ψ₀ : PartialDiffeomorph I 𝓘(ℝ, V) M V 3)
    (ψ : ℕ → PartialDiffeomorph I 𝓘(ℝ, V) M V 3)
    {S : Set E} {T : Set V} (hS : IsOpen S)
    (hpS : extChartAt I p p ∈ S) (hSχ : S ⊆ (extChartAt I p).target)
    (hSm : ∀ n, MapsTo (extChartAt I p).symm S (ψ n).source)
    (hSm₀ : MapsTo (extChartAt I p).symm S ψ₀.source)
    (hsrc : ∀ n, (ψ n).source ⊆ (extChartAt I p).source)
    (hsrc₀ : ψ₀.source ⊆ (extChartAt I p).source)
    (hT : IsOpen T) (hpT : ψ₀ p ∈ T)
    (hTψ : ∀ n, T ⊆ (ψ n).target) (hTψ₀ : T ⊆ ψ₀.target)
    (ha : ∀ y ∈ T, TendstoContDiffAt ℝ 3 (fun n ↦ extChartAt I p ∘ (ψ n).symm)
      (extChartAt I p ∘ ψ₀.symm) atTop y)
    (hb : ∀ y ∈ S, TendstoContDiffAt ℝ 3 (fun n ↦ ψ n ∘ (extChartAt I p).symm)
      (ψ₀ ∘ (extChartAt I p).symm) atTop y) :
    ∃ (Q : Set W) (q : ℕ → W → V) (q₀ : W → V), IsOpen Q ∧ e p ∈ Q ∧
      (∀ n, ContDiffOn ℝ 2 (q n) Q) ∧ ContDiffOn ℝ 2 q₀ Q ∧
      (∀ n, ContDiffOn ℝ 2 (e ∘ (ψ n).symm) T) ∧
      (∀ n, ∀ y, e y ∈ Q → y ∈ (ψ n).source ∧ q n (e y) = ψ n y) ∧
      q₀ (e p) = ψ₀ p ∧ TendstoContDiffAt ℝ 2 q q₀ atTop (e p) ∧
      TendstoContDiffAt ℝ 2 (fun n ↦ e ∘ (ψ n).symm) (e ∘ ψ₀.symm) atTop (ψ₀ p) := by
  let χ := extChartAt I p
  obtain ⟨R, hR, hpR, r, hr, hre⟩ :=
    (he'.isImmersionAt p).exists_contMDiffOn_retraction he
  have hχ : ContMDiffOn I 𝓘(ℝ, E) ∞ χ χ.source := by
    simpa only [χ, extChartAt_source] using (contMDiffOn_extChartAt (I := I) (x := p))
  have hχs : ContMDiffOn 𝓘(ℝ, E) I ∞ χ.symm χ.target :=
    contMDiffOn_extChartAt_symm p
  let R' := R ∩ r ⁻¹' χ.source
  have hR' : IsOpen R' := hr.continuousOn.isOpen_inter_preimage hR
    (isOpen_extChartAt_source p)
  have hpR' : e p ∈ R' := ⟨hpR, by
    rw [mem_preimage, hre p hpR]
    exact mem_extChartAt_source p⟩
  let c := χ ∘ r
  have hc : ContDiffOn ℝ 3 c R' := contMDiffOn_iff_contDiffOn.mp
    ((hχ.comp (hr.mono inter_subset_left) (fun _ hz ↦ hz.2)).of_le (by simp))
  have hcp : c (e p) = χ p := congrArg χ (hre p hpR)
  let Q := R' ∩ c ⁻¹' S
  have hQ : IsOpen Q := hc.continuousOn.isOpen_inter_preimage hR' hS
  have hpQ : e p ∈ Q := ⟨hpR', by simpa only [mem_preimage, hcp] using hpS⟩
  let a (n : ℕ) := χ ∘ (ψ n).symm
  let a₀ := χ ∘ ψ₀.symm
  let b (n : ℕ) := ψ n ∘ χ.symm
  let b₀ := ψ₀ ∘ χ.symm
  have hbsm (n : ℕ) : ContDiffOn ℝ 3 (b n) S := contMDiffOn_iff_contDiffOn.mp
    ((ψ n).contMDiffOn.comp ((hχs.of_le (by simp)).mono hSχ) (hSm n))
  have hbsm₀ : ContDiffOn ℝ 3 b₀ S := contMDiffOn_iff_contDiffOn.mp
    (ψ₀.contMDiffOn.comp ((hχs.of_le (by simp)).mono hSχ) hSm₀)
  have hasm (n : ℕ) : ContDiffOn ℝ 3 (a n) T := contMDiffOn_iff_contDiffOn.mp
    ((hχ.of_le (by simp)).comp ((ψ n).symm.contMDiffOn.mono (hTψ n))
      (fun y hy ↦ hsrc n ((ψ n).symm.map_source (hTψ n hy))))
  have hasm₀ : ContDiffOn ℝ 3 a₀ T := contMDiffOn_iff_contDiffOn.mp
    ((hχ.of_le (by simp)).comp (ψ₀.symm.contMDiffOn.mono hTψ₀)
      (fun y hy ↦ hsrc₀ (ψ₀.symm.map_source (hTψ₀ hy))))
  let q (n : ℕ) := b n ∘ c
  let q₀ := b₀ ∘ c
  have hq (n : ℕ) : ContDiffOn ℝ 2 (q n) Q :=
    ((hbsm n).comp (hc.mono inter_subset_left) (fun _ hz ↦ hz.2)).of_le (by norm_num)
  have hq₀ : ContDiffOn ℝ 2 q₀ Q :=
    (hbsm₀.comp (hc.mono inter_subset_left) (fun _ hz ↦ hz.2)).of_le (by norm_num)
  have hqc (n : ℕ) (y : M) (hy : e y ∈ Q) :
      y ∈ (ψ n).source ∧ q n (e y) = ψ n y := by
    have hyχ : y ∈ χ.source := by simpa only [mem_preimage, hre y hy.1.1] using hy.1.2
    have hyS : χ y ∈ S := by simpa only [mem_preimage, c, comp_apply, hre y hy.1.1] using hy.2
    have heq : χ.symm (c (e y)) = y := by
      rw [show c (e y) = χ y from congrArg χ (hre y hy.1.1), χ.left_inv hyχ]
    exact ⟨by
      have h := hSm n hyS
      change χ.symm (χ y) ∈ (ψ n).source at h
      rwa [χ.left_inv hyχ] at h,
      congrArg (ψ n) heq⟩
  have hqcp : q₀ (e p) = ψ₀ p := by
    change ψ₀ (χ.symm (c (e p))) = ψ₀ p
    rw [hcp, χ.left_inv (mem_extChartAt_source p)]
  have hc₀ : ContDiffAt ℝ 2 c (e p) :=
    ((hc.mono inter_subset_left).contDiffAt (hQ.mem_nhds hpQ)).of_le (by norm_num)
  have hb₀ : ContDiffAt ℝ 2 b₀ (c (e p)) := by
    rw [hcp]
    exact (hbsm₀.contDiffAt (hS.mem_nhds hpS)).of_le (by norm_num)
  have hqb : TendstoContDiffAt ℝ 2 b b₀ atTop (c (e p)) := by
    rw [hcp]
    exact (hb _ hpS).of_le (by decide)
  have hqconv : TendstoContDiffAt ℝ 2 q q₀ atTop (e p) := hqb.comp
    hc₀.tendstoContDiffAt_const
    (by
      filter_upwards [tendsto_snd.eventually (hQ.mem_nhds hpQ)] with z hz
      exact ((hbsm z.1).contDiffAt (hS.mem_nhds hz.2)).of_le (by norm_num))
    (by
      filter_upwards [tendsto_snd.eventually (hQ.mem_nhds hpQ)] with z hz
      exact ((hc.mono inter_subset_left).contDiffAt (hQ.mem_nhds hz)).of_le (by norm_num))
    hb₀ hc₀
  let d := e ∘ χ.symm
  have hd : ContDiffOn ℝ 3 d χ.target := contMDiffOn_iff_contDiffOn.mp
    ((he'.contMDiff.of_le (by simp)).comp_contMDiffOn (hχs.of_le (by simp)))
  have ham (n : ℕ) : MapsTo (a n) T χ.target := fun y hy ↦
    χ.map_source (hsrc n ((ψ n).symm.map_source (hTψ n hy)))
  have ham₀ : MapsTo a₀ T χ.target := fun y hy ↦
    χ.map_source (hsrc₀ (ψ₀.symm.map_source (hTψ₀ hy)))
  have hdp : ContDiffAt ℝ 2 d (a₀ (ψ₀ p)) :=
    (hd.contDiffAt ((isOpen_extChartAt_target p).mem_nhds (ham₀ hpT))).of_le (by norm_num)
  have hap : ContDiffAt ℝ 2 a₀ (ψ₀ p) :=
    (hasm₀.contDiffAt (hT.mem_nhds hpT)).of_le (by norm_num)
  have hbconv : TendstoContDiffAt ℝ 2 (fun n ↦ d ∘ a n) (d ∘ a₀) atTop (ψ₀ p) :=
    hdp.tendstoContDiffAt_const.comp ((ha _ hpT).of_le (by decide))
      (by
        filter_upwards [tendsto_snd.eventually (hT.mem_nhds hpT)] with z hz
        exact (hd.contDiffAt ((isOpen_extChartAt_target p).mem_nhds (ham z.1 hz))).of_le
          (by norm_num))
      (by
        filter_upwards [tendsto_snd.eventually (hT.mem_nhds hpT)] with z hz
        exact ((hasm z.1).contDiffAt (hT.mem_nhds hz)).of_le (by norm_num)) hdp hap
  have hdb (n : ℕ) : EqOn (d ∘ a n) (e ∘ (ψ n).symm) T := fun y hy ↦
    congrArg e (χ.left_inv (hsrc n ((ψ n).symm.map_source (hTψ n hy))))
  have hdb₀ : EqOn (d ∘ a₀) (e ∘ ψ₀.symm) T := fun y hy ↦
    congrArg e (χ.left_inv (hsrc₀ (ψ₀.symm.map_source (hTψ₀ hy))))
  exact ⟨Q, q, q₀, hQ, hpQ, hq, hq₀,
    fun n ↦ (((hd.comp (hasm n) (ham n)).of_le (by norm_num)).congr (hdb n).symm),
    hqc, hqcp, hqconv,
    hbconv.congr_of_eqOn (hT.mem_nhds hpT) (Eventually.of_forall hdb) hdb₀⟩

end JainFirst.HigherConvergence
