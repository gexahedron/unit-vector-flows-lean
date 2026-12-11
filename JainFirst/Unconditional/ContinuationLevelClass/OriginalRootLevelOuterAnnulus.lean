module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalRootOuterAnnulus
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestRootLevelOuterRaySelected
import all JainFirst.StripCompactnessRescaling
import all JainFirst.Floer.Strip

/-! The selected original level keeps its outer annulus and filled value
on one clock. Fixed signed rays and arbitrary later probes outside the
retained smaller hole are read from the same original strip sequence. -/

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

/-- The filled original level supplies both its old signed outer rays and
all later moving probes above a strictly smaller retained hole. -/
theorem exists_native_filled_level_outer_neck_annulus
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
    ∃ (τ : ℕ → ℕ) (ρ κ : ℕ → ℝ), StrictMono τ ∧
      (∀ n, 0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧
      (∀ n, 0 < κ n) ∧ Tendsto κ atTop (𝓝 0) ∧
      Tendsto (fun n ↦ κ n / ρ n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ dist (c (τ n)) (LInv p) / ρ n) atTop (𝓝 0) ∧
      (∀ i, Tendsto (fun n ↦ |width i (τ n)| / ρ n) atTop (𝓝 0)) ∧
      (∀ n (t : ℝ), L (c (τ n) + ((if reverse then -(ρ n*t) else ρ n*t : ℝ) : ℂ)) +
        (a (τ n),0) ∈ closedStrip) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1,
        Tendsto (fun n ↦ stripMap (u (σ (τ n))).map
          (L (c (τ n) + ((if reverse then -(ρ n*t) else ρ n*t : ℝ) : ℂ)) +
            (a (τ n),0))) atTop (𝓝 (w p))) ∧
      ∀ (ν : ℕ → ℕ), StrictMono ν → ∀ (z : ℕ → ℂ),
        Tendsto z atTop (𝓝 (LInv p)) →
        (∀ᶠ n in atTop, z n ∈ complexStrip) →
        (∀ᶠ n in atTop, κ (ν n) ≤ dist (z n) (LInv p)) →
        Tendsto (fun n ↦ stripMap (u (σ (τ (ν n)))).map
          (L (z n) + (a (τ (ν n)),0))) atTop (𝓝 (w p)) := by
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
  have hOriginalSide (n : ℕ) (t : ℝ) : L (c n + (t : ℂ)) ∈ closedStrip := by
    have h := hcS n
    change (c n).im ∈ Icc (0 : ℝ) 1 at h
    change (c n + (t : ℂ)).im ∈ Icc (0 : ℝ) 1
    simpa only [Complex.add_im,Complex.ofReal_im,add_zero] using h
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
  obtain ⟨τ,ρ,κ,hτ,hρ,hρ₀,hκ,hκ₀,hκρ,hCentre,hRatio,hClose⟩ :=
    exists_compact_neck_outer_annulus_refinement hB hd hVal' hc' he he₀
  have hInv (z : ℂ) : A.symm (L z) = if reverse then -z else z := by
    apply A.injective
    rw [A.apply_symm_apply]
    cases reverse <;> simp [A,boundarySourceLinear_apply,Complex.equivRealProdCLM_apply]
  have hAq : q = A.symm (L (LInv p)) := by
    simp only [q,Complex.equivRealProdCLM.apply_symm_apply]
  have hADist (z : ℂ) : dist (A.symm (L z)) q = dist z (LInv p) := by
    rw [hAq,hInv,hInv]
    cases reverse <;> simp
  have hCentreSmall (n : ℕ) : dist (c (τ n)) (LInv p) < κ n := by
    calc
      _ = dist (c' (τ n)) q := (hADist _).symm
      _ < κ n := hCentre n
  have hMoving : ∀ (ν : ℕ → ℕ), StrictMono ν → ∀ (z : ℕ → ℂ),
      Tendsto z atTop (𝓝 (LInv p)) →
      (∀ᶠ n in atTop, z n ∈ complexStrip) →
      (∀ᶠ n in atTop, κ (ν n) ≤ dist (z n) (LInv p)) →
      Tendsto (fun n ↦ stripMap (u (σ (τ (ν n)))).map
        (L (z n) + (a (τ (ν n)),0))) atTop (𝓝 (w p)) := by
    intro ν hν z hz hzS hOutside
    let z' (n : ℕ) := A.symm (L (z n))
    have hz' : Tendsto z' atTop (𝓝 q) := by
      have hzL : Tendsto (fun n ↦ L (z n)) atTop (𝓝 p) :=
        (Complex.equivRealProdCLM.continuous.tendsto' _ _
          (Complex.equivRealProdCLM.apply_symm_apply p)).comp hz
      exact (A.symm.continuous.tendsto p).comp hzL
    have hzB : ∀ᶠ n in atTop, z' n ∈ B := by
      filter_upwards [hzS] with n hn
      change A (A.symm (L (z n))) ∈ closedStrip
      rw [A.apply_symm_apply]
      exact hn
    have hOutside' : ∀ᶠ n in atTop, κ (ν n) ≤ dist (z' n) q := by
      simpa only [z',hADist] using hOutside
    have hv := compact_neck_outer_annulus_probe_tendsto
      (u := fun n ↦ selectedBubbleWindowMap u σ a n ∘ A) (τ := τ)
      hd hwq hClose hν hz' hzB hOutside'
    simpa only [z',Function.comp_def,A.apply_symm_apply,hq,selectedBubbleWindowMap_eq] using hv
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
  refine ⟨τ,ρ,κ,hτ,hρ,hρ₀,hκ,hκ₀,hκρ,hden _ (fun _ ↦ dist_nonneg) hdist,
    (fun i ↦ hden _ (fun _ ↦ abs_nonneg _) (hwidth i)),?_,?_,hMoving⟩
  · intro n t
    have hh := hOriginalSide (τ n) (if reverse then -(ρ n*t) else (ρ n*t))
    change (L (c (τ n) + ((if reverse then -(ρ n*t) else ρ n*t : ℝ) : ℂ))).2 ∈ Icc (0 : ℝ) 1 at hh
    change (_ + (a (τ n),0) : R2).2 ∈ Icc (0 : ℝ) 1
    simpa only [Prod.snd_add,add_zero] using hh
  · intro t ht
    let b (n : ℕ) := if reverse then -(ρ n*t) else ρ n*t
    let z (n : ℕ) := c (τ n) + (b n : ℂ)
    have hb : Tendsto b atTop (𝓝 (0 : ℝ)) := by
      cases reverse
      · simpa [b] using hρ₀.mul_const t
      · simpa [b] using (hρ₀.mul_const t).neg
    have hbc : Tendsto (fun n ↦ (b n : ℂ)) atTop (𝓝 (0 : ℂ)) := by
      simpa only [Function.comp_def,Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto _).comp hb
    have hz : Tendsto z atTop (𝓝 (LInv p)) := by
      simpa only [z,Function.comp_apply,add_zero] using (hc.comp hτ.tendsto_atTop).add hbc
    have hzS : ∀ᶠ n in atTop, z n ∈ complexStrip :=
      Eventually.of_forall fun n ↦ hOriginalSide (τ n) (b n)
    have hzt (n : ℕ) : dist (z n) (c (τ n)) = ρ n*t := by
      simp only [z,dist_eq_norm,add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs]
      cases reverse <;> simp [b,abs_of_pos (mul_pos (hρ n) ht.1)]
    have hOutside : ∀ᶠ n in atTop, κ n ≤ dist (z n) (LInv p) := by
      filter_upwards [hκρ.eventually (Iio_mem_nhds (half_pos ht.1))] with n hn
      have hk := (div_lt_iff₀ (hρ n)).1 hn
      have htri := dist_triangle (z n) (LInv p) (c (τ n))
      rw [hzt,dist_comm (LInv p) (c (τ n))] at htri
      exact le_of_lt (by nlinarith [hCentreSmall n])
    exact hMoving (fun n ↦ n) strictMono_id z hz hzS hOutside


/-- The selected original level and its fixed removable filling retain one
outer annulus on the literal original clock. The eventual preliminary
strip restriction is shared by the rays, widths and later probes. -/
theorem NativeSelectedBubbleWindows.exists_filled_root_level_outer_neck_annulus
    {u : ℕ → ContinuationStrip D lower upper input output}
    {σ : ℕ → ℕ} {a : ℕ → ℝ} {δ : ℝ} {K : Set M} {Z : Finset R2} {v w : R2 → M}
    (hW : NativeSelectedBubbleWindows u σ a δ K Z v)
    {D' : ContinuationData form} {lo hi : ℝ → Set M}
    (hFilled : NativePunctureRemovalOutcome D' lo hi K Z v w)
    {p : R2} (hp : p ∈ Z) (edge : Option Bool)
    (hEdge : ∀ top, edge = some top → p.2 = if top then 1 else 0)
    {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 (LInv p)))
    (hcS : ∀ᶠ n in atTop, c n ∈ complexStrip)
    {ι : Type} [Fintype ι] (width : ι → ℕ → ℝ)
    (hWidth : ∀ i, Tendsto (width i) atTop (𝓝 0)) :
    let b := fun n ↦ compactRootLocalAnchor edge (c n)
    let top := edge.getD false
    ∃ (τ : ℕ → ℕ) (ρ κ : ℕ → ℝ), StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
      (∀ n, 0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧
      (∀ n, 0 < κ n) ∧ Tendsto κ atTop (𝓝 0) ∧
      Tendsto (fun n ↦ κ n / ρ n) atTop (𝓝 0) ∧
      (∀ l : Filter ℝ, Tendsto a atTop l → Tendsto (a ∘ τ) atTop l) ∧
      Tendsto (fun n ↦ dist (b (τ n)) (LInv p) / ρ n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ dist (c (τ n)) (b (τ n)) / ρ n) atTop (𝓝 0) ∧
      (∀ i, Tendsto (fun n ↦ |width i (τ n)| / ρ n) atTop (𝓝 0)) ∧
      w p ∈ K ∧
      (∀ n (t : ℝ), L (b (τ n) + ((if top then -(ρ n*t) else ρ n*t : ℝ) : ℂ)) +
          (a (τ n),0) ∈ closedStrip) ∧
      (∀ t ∈ Ioc (0 : ℝ) 1,
        Tendsto (fun n ↦ stripMap (u (σ (τ n))).map
          (L (b (τ n) + ((if top then -(ρ n*t) else ρ n*t : ℝ) : ℂ)) +
            (a (τ n),0))) atTop (𝓝 (w p))) ∧
      ∀ (ν : ℕ → ℕ), StrictMono ν → ∀ (z : ℕ → ℂ),
        Tendsto z atTop (𝓝 (LInv p)) →
        (∀ᶠ n in atTop, z n ∈ complexStrip) →
        (∀ᶠ n in atTop, κ (ν n) ≤ dist (z n) (LInv p)) →
        Tendsto (fun n ↦ stripMap (u (σ (τ (ν n)))).map
          (L (z n) + (a (τ (ν n)),0))) atTop (𝓝 (w p)) := by
  dsimp only
  obtain ⟨N,hN⟩ := eventually_atTop.1 hcS
  let ν (n : ℕ) := n + N
  have hν : StrictMono ν := fun _ _ hab ↦ Nat.add_lt_add_right hab _
  have hCν (n : ℕ) : c (ν n) ∈ complexStrip := hN _ (Nat.le_add_left _ _)
  let b := fun n ↦ compactRootLocalAnchor edge (c n)
  have hb : Tendsto b atTop (𝓝 (LInv p)) := compactRootLocalAnchor_tendsto edge hc hEdge
  have hbS (n : ℕ) : (b ∘ ν) n ∈ complexStrip := by
    cases edge with
    | none => exact hCν n
    | some top =>
      cases top <;> simp [b,Function.comp_apply,complexStrip,compactRootLocalAnchor,descendantBoundaryAnchor]
  let d : Option ι → ℕ → ℝ
    | none => fun n ↦ dist (c n) (b n)
    | some i => width i
  have hd : ∀ i, Tendsto (d i) atTop (𝓝 0) := by
    intro i
    cases i with
    | none => simpa only [d,dist_self] using hc.dist hb
    | some i => exact hWidth i
  have hWν := hW.refine hν
  obtain ⟨τ,ρ,κ,hτ,hρ,hρ₀,hκ,hκ₀,hκρ,hCentre,hWidths,hIn,hOut,hOuter⟩ :=
    exists_native_filled_level_outer_neck_annulus u (edge.getD false)
      hWν.values_off hFilled.smooth.continuousOn hFilled.eq_off hp
      hW.punctures_in_strip (hb.comp hν.tendsto_atTop) hbS (fun i ↦ d i ∘ ν)
      (fun i ↦ (hd i).comp hν.tendsto_atTop)
  have hντ : StrictMono (ν ∘ τ) := hν.comp hτ
  refine ⟨ν ∘ τ,ρ,κ,hντ,hW.strict.comp hντ,hρ,hρ₀,hκ,hκ₀,hκρ,
    (fun _ ha ↦ ha.comp hντ.tendsto_atTop),hCentre,?_,(fun i ↦ hWidths (some i)),
    hFilled.confined (hW.punctures_in_strip hp),hIn,hOut,?_⟩
  · simpa only [d,Function.comp_apply,abs_of_nonneg dist_nonneg] using hWidths none
  · simpa only [Function.comp_apply] using hOuter

/-- The same retained annulus with the exact native upper/lower source
parameter and all its original moving probes. -/
theorem NativeSelectedBubbleWindows.exists_filled_root_level_boundary_outer_neck_annulus
    {u : ℕ → ContinuationStrip D lower upper input output}
    {σ : ℕ → ℕ} {a : ℕ → ℝ} {δ : ℝ} {K : Set M} {Z : Finset R2} {v w : R2 → M}
    (hW : NativeSelectedBubbleWindows u σ a δ K Z v)
    {D' : ContinuationData form} {lo hi : ℝ → Set M}
    (hFilled : NativePunctureRemovalOutcome D' lo hi K Z v w)
    {p : R2} (hp : p ∈ Z) (top : Bool) (hEdge : p.2 = if top then 1 else 0)
    {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 (LInv p)))
    (hcS : ∀ᶠ n in atTop, c n ∈ complexStrip)
    {ι : Type} [Fintype ι] (width : ι → ℕ → ℝ)
    (hWidth : ∀ i, Tendsto (width i) atTop (𝓝 0)) :
    ∃ (τ : ℕ → ℕ) (ρ κ : ℕ → ℝ), StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
      (∀ n, 0 < ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧
      (∀ n, 0 < κ n) ∧ Tendsto κ atTop (𝓝 0) ∧
      Tendsto (fun n ↦ κ n / ρ n) atTop (𝓝 0) ∧
      (∀ l : Filter ℝ, Tendsto a atTop l → Tendsto (a ∘ τ) atTop l) ∧
      Tendsto (compactSignedNeckCenter top p ∘ c ∘ τ) atTop (𝓝 0) ∧
      (∀ n, (compactSignedNeckCenter top p (c (τ n))).im = 0) ∧
      Tendsto (fun n ↦ dist (compactRootLocalAnchor (some top) (c (τ n))) (LInv p) / ρ n)
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ dist (c (τ n)) (compactRootLocalAnchor (some top) (c (τ n))) / ρ n)
        atTop (𝓝 0) ∧
      (∀ i, Tendsto (fun n ↦ |width i (τ n)| / ρ n) atTop (𝓝 0)) ∧ w p ∈ K ∧
      (∀ t ∈ Ioc (0 : ℝ) 1,
        Tendsto (fun n ↦ selectedBubbleWindowMap u (σ ∘ τ) (a ∘ τ) n
          (boundarySourceAffine top p (compactSignedNeckCenter top p (c (τ n)) +
            (ρ n*t : ℝ)))) atTop (𝓝 (w p))) ∧
      ∀ (ν : ℕ → ℕ), StrictMono ν → ∀ (z : ℕ → ℂ),
        Tendsto z atTop (𝓝 (LInv p)) →
        (∀ᶠ n in atTop, z n ∈ complexStrip) →
        (∀ᶠ n in atTop, κ (ν n) ≤ dist (z n) (LInv p)) →
        Tendsto (fun n ↦ stripMap (u (σ (τ (ν n)))).map
          (L (z n) + (a (τ (ν n)),0))) atTop (𝓝 (w p)) := by
  obtain ⟨τ,ρ,κ,hτ,hστ,hρ,hρ₀,hκ,hκ₀,hκρ,hShift,hCentre,hClearance,hWidth',hK,_hIn,hOut,hOuter⟩ :=
    hW.exists_filled_root_level_outer_neck_annulus hFilled hp (some top)
      (fun t ht ↦ by cases (Option.some.inj ht); exact hEdge) hc hcS width hWidth
  have hC := (compactSignedNeckCenter_tendsto top hc).comp hτ.tendsto_atTop
  refine ⟨τ,ρ,κ,hτ,hστ,hρ,hρ₀,hκ,hκ₀,hκρ,hShift,hC,
    (fun n ↦ compactSignedNeckCenter_real _ _ _),hCentre,hClearance,hWidth',hK,?_,hOuter⟩
  intro t ht
  simpa only [Option.getD_some,native_root_level_signed_ray_eq_boundarySourceAffine top p hEdge,
    selectedBubbleWindowMap_eq,Function.comp_apply] using hOut t ht

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_native_filled_level_outer_neck_annulus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_native_filled_level_outer_neck_annulus

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_filled_root_level_outer_neck_annulus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_filled_root_level_outer_neck_annulus

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_filled_root_level_boundary_outer_neck_annulus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeSelectedBubbleWindows.exists_filled_root_level_boundary_outer_neck_annulus
