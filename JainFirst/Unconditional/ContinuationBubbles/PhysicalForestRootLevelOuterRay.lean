module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentOuterRay
public import JainFirst.Unconditional.ContinuationBubbles.SelectedWindowsCore
public import JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingAffine
import all JainFirst.StripCompactnessRescaling
import all JainFirst.Floer.Strip

/-! Shrinking outer rays of the *filled native ordered levels*. The
samples are on the literal original strips, translated by the selected
level shift once. The proof uses uniform convergence only on closed
annuli separated from every selected concentration point. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationCentralEquationPassage ContinuationRemovable StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

/-- There is a common slowly shrinking cut for all listed widths (including
signed scales), with the original selected centre error negligible at that
cut. The selected native limits away from the finite set have only to
agree with the filled level there. This does not assume convergence
at the original concentration points. -/
theorem exists_native_filled_level_outer_neck_ray
    (u : ℕ → ContinuationStrip D lower upper input output) (reverse : Bool)
    {σ : ℕ → ℕ} {a : ℕ → ℝ} {Z : Finset R2} {v w : R2 → M}
    (hVal : TendstoLocallyUniformlyOn (selectedBubbleWindowMap u σ a) v atTop
      (closedStrip \ (Z : Set R2)))
    (hw : ContinuousOn w closedStrip) (hEq : EqOn w v (closedStrip \ (Z : Set R2)))
    {p : R2} (hp : p ∈ Z) (hZS : (Z : Set R2) ⊆ closedStrip)
    {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 (LInv p)))
    (hcS : ∀ n, c n ∈ complexStrip)
    {ι : Type} [Fintype ι] (width : ι → ℕ → ℝ)
    (hWidth : ∀ i, Tendsto (width i) atTop (𝓝 0)) :
    ∃ (τ : ℕ → ℕ) (ρ : ℕ → ℝ), StrictMono τ ∧
      (∀ n, 0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧
      Tendsto (fun n ↦ dist (c (τ n)) (LInv p) / ρ n) atTop (𝓝 0) ∧
      (∀ i, Tendsto (fun n ↦ |width i (τ n)| / ρ n) atTop (𝓝 0)) ∧
      (∀ n (t : ℝ), L (c (τ n) + ((if reverse then -(ρ n*t) else ρ n*t : ℝ) : ℂ)) + (a (τ n),0) ∈ closedStrip) ∧
      ∀ t ∈ Ioc (0 : ℝ) 1,
        Tendsto (fun n ↦ stripMap (u (σ (τ n))).map
          (L (c (τ n) + ((if reverse then -(ρ n*t) else ρ n*t : ℝ) : ℂ)) + (a (τ n),0))) atTop (𝓝 (w p)) := by
  classical
  let A := boundarySourceLinear reverse
  let q := A.symm p
  let B := A ⁻¹' closedStrip
  let c' (n : ℕ) := A.symm (L (c n))
  have hq : A q = p := A.apply_symm_apply p
  have hc' : Tendsto c' atTop (𝓝 q) := by
    have hcL : Tendsto (fun n ↦ L (c n)) atTop (𝓝 p) := by
      exact (Complex.equivRealProdCLM.continuous.tendsto' _ _
        (Complex.equivRealProdCLM.apply_symm_apply p)).comp hc
    exact (A.symm.continuous.tendsto p).comp hcL
  have hB : IsClosed B := (isClosed_Icc.preimage continuous_snd : IsClosed closedStrip).preimage A.continuous
  have hRay (n : ℕ) (t : ℝ) :
      A (c' n + (t : ℂ)) = L (c n + ((if reverse then -t else t : ℝ) : ℂ)) := by
    have hC : A (c' n) = L (c n) := A.apply_symm_apply _
    have hT : A (t : ℂ) = L ((if reverse then -t else t : ℝ) : ℂ) := by
      cases reverse <;> simp [A,boundarySourceLinear_apply,Complex.equivRealProdCLM_apply]
    rw [A.map_add,Complex.equivRealProdCLM.map_add,hC,hT]
  have hOriginalSide (n : ℕ) (t : ℝ) : L (c n + (t : ℂ)) ∈ closedStrip := by
    have h := hcS n
    change (c n).im ∈ Icc (0 : ℝ) 1 at h
    change (c n + (t : ℂ)).im ∈ Icc (0 : ℝ) 1
    simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using h
  have hSide (n : ℕ) (t : ℝ) : c' n + (t : ℂ) ∈ B := by
    change A (c' n + (t : ℂ)) ∈ closedStrip
    rw [hRay]
    exact hOriginalSide n _
  let O := A ⁻¹' (((Z.erase p : Finset R2) : Set R2)ᶜ)
  have hO : IsOpen O := ((Z.erase p).finite_toSet.isClosed.isOpen_compl).preimage A.continuous
  have hqO : q ∈ O := by
    change A q ∉ Z.erase p
    rw [hq]
    exact fun h ↦ (Finset.mem_erase.1 h).1 rfl
  obtain ⟨d,hd,hdo⟩ := Metric.mem_nhds_iff.1 (hO.mem_nhds hqO)
  have hActual : MapsTo A ((B ∩ ball q d) \ {q}) (closedStrip \ (Z : Set R2)) := by
    intro z hz
    refine ⟨hz.1.1,?_⟩
    intro hzZ
    have hnz : z ≠ q := fun he ↦ hz.2 (mem_singleton_iff.2 he)
    have hpz : A z ≠ p := fun he ↦ hnz (A.injective (he.trans hq.symm))
    exact hdo hz.1.2 (Finset.mem_erase.2 ⟨hpz,hzZ⟩)
  have hAL : Tendsto A (𝓝[B] q) (𝓝[closedStrip] p) := by
    exact tendsto_nhdsWithin_iff.2
      ⟨(A.continuous.tendsto' q p hq).mono_left nhdsWithin_le_nhds,
        self_mem_nhdsWithin (s := B) (a := q)⟩
  have hwq : ContinuousWithinAt (w ∘ A) B q := by
    change Tendsto (w ∘ A) (𝓝[B] q) (𝓝 (w (A q)))
    rw [hq]
    exact (hw p (hZS hp)).tendsto.comp hAL
  have hVal' : TendstoLocallyUniformlyOn
      (fun n ↦ selectedBubbleWindowMap u σ a n ∘ A) (w ∘ A) atTop
      ((B ∩ ball q d) \ {q}) :=
    (hVal.comp A hActual A.continuous.continuousOn).congr_right
      (fun z hz ↦ (hEq (hActual hz)).symm)
  let m (n : ℕ) : ℝ := ∑ i, |width i n|
  let e (n : ℕ) : ℝ := (m n + dist (c n) (LInv p)) + 1 / ((n : ℝ) + 1)
  have hm (n : ℕ) : 0 ≤ m n := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have he (n : ℕ) : 0 < e n := by
    dsimp only [e]
    exact add_pos_of_nonneg_of_pos (add_nonneg (hm n) dist_nonneg) (by positivity)
  have hm₀ : Tendsto m atTop (𝓝 0) := by
    simpa only [m,abs_zero,Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ (fun i _ ↦ (hWidth i).abs))
  have hdc₀ : Tendsto (fun n ↦ dist (c n) (LInv p)) atTop (𝓝 0) := by
    simpa only [dist_self] using hc.dist (tendsto_const_nhds (x := LInv p))
  have he₀ : Tendsto e atTop (𝓝 0) := by
    simpa only [e,add_zero] using (hm₀.add hdc₀).add tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨τ,ρ,hτ,hρ,hρ₀,hRatio,hOut⟩ :=
    exists_compact_neck_outer_ray_refinement hB hd hwq hVal' hc' he he₀ hSide
  have hden (f : ℕ → ℝ) (hf₀ : ∀ n, 0 ≤ f n) (hf : ∀ n, f n ≤ e n) :
      Tendsto (fun n ↦ f (τ n) / ρ n) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ div_nonneg (hf₀ (τ n)) (hρ n).le)
      (fun n ↦ div_le_div_of_nonneg_right (hf (τ n)) (hρ n).le) hRatio
  have hdist (n : ℕ) : dist (c n) (LInv p) ≤ e n := by
    have hd' := le_add_of_nonneg_left (a := dist (c n) (LInv p)) (hm n)
    exact hd'.trans (le_add_of_nonneg_right (by positivity))
  have hwidth (i : ι) (n : ℕ) : |width i n| ≤ e n := by
    have hi : |width i n| ≤ m n :=
      Finset.single_le_sum (f := fun j ↦ |width j n|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    exact hi.trans ((le_add_of_nonneg_right dist_nonneg).trans
      (le_add_of_nonneg_right (by positivity)))
  refine ⟨τ,ρ,hτ,hρ,hρ₀,hden _ (fun _ ↦ dist_nonneg) hdist,
    fun i ↦ hden _ (fun _ ↦ abs_nonneg _) (hwidth i),?_,?_⟩
  · intro n t
    have hh := hOriginalSide (τ n) (if reverse then -(ρ n*t) else (ρ n*t))
    change (L (c (τ n) + ((if reverse then -(ρ n*t) else ρ n*t : ℝ) : ℂ))).2 ∈ Icc (0 : ℝ) 1 at hh
    change (_ + (a (τ n),0) : R2).2 ∈ Icc (0 : ℝ) 1
    simpa only [Prod.snd_add,add_zero] using hh
  · intro t ht
    simpa only [Function.comp_apply,selectedBubbleWindowMap_eq,hq,hRay] using hOut t ht

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_native_filled_level_outer_neck_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_native_filled_level_outer_neck_ray
