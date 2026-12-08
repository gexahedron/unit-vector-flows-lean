module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckResidualUniformAttachment
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckResidualUniformDiagonal
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckResidualUniformExhaustion

/-! One uniform genuine physical charge survives the slow diagonal over
all deeper signed neck cuts. The parent exterior anchor is obtained from
the actual same-sequence parent ray, not supplied independently at each cut. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable ContinuationCentralSmallEnergy StableExtraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8700000

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ,R2) I

/-- The diagonal charge argument only needs the original rays where
the real packed maps are defined. Upper and lower cuts can therefore
be chosen after the parent and child finite exceptional sets are known. -/
theorem native_boundary_attachment_or_strict_diagonal_probe_on_actual_rays
    (hf : form.IsNondegenerate) (D : ContinuationData form)
    (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))
    {Ω : SmoothTwoForm IG (R2 × M)} (hω : Ω.IsSymplectic)
    (U : Opens (R2 × M))
    (hT : (U : Set (R2 × M)) ⊆ graphTameLocus Ω
      (SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D)))
    {j : N → R2 × M} (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j)
    (hLC : IsClosed (range j)) {e : R2 × M → W} (he : IsSmoothEmbedding IG 𝓘(ℝ,W) ∞ e)
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    (hUK : G.symm '' (A ×ˢ K) ⊆ U)
    (upper : Bool) {s : R2} (hs : s.2 = if upper then 1 else 0) (hsA : s ∈ A)
    {p : M} (hp : p ∈ K) (hpL : G.symm (s,p) ∈ range j) :
    let L := boundarySourceAffine upper s
    ∃ δ > 0, ∀ {v : ℕ → R2 → M} {c : ℕ → ℂ} {ε ρ : ℕ → ℝ},
      Tendsto c atTop (𝓝 0) → (∀ i, 0 < ε i) → (∀ i, 0 < ρ i) →
      Tendsto ε atTop (𝓝 0) → Tendsto ρ atTop (𝓝 0) →
      Tendsto (fun i ↦ ε i / ρ i) atTop (𝓝 0) → (∀ i, (c i).im = 0) →
      (∀ a b : ℝ, 0 < a → 0 < b →
      (∀ᶠ i in atTop,
        let T := boundaryNeckHalfAnnulus (c i) (ε i*a/4) (4*(ρ i*b))
        ∃ V : Set R2, IsOpen V ∧ V ⊆ A ∧ ContMDiffOn IR I ∞ (v i) (closedStrip ∩ V) ∧
        MapsTo (v i) (closedStrip ∩ V) K ∧ T ⊆ ball (0 : ℂ) 1 ∧ MapsTo L T V ∧
        (∀ q ∈ openStrip ∩ V, LocalContinuationEquation D (v i) q) ∧
        (∀ q ∈ V, q.2 = s.2 → G.symm (q,v i q) ∈ range j) ∧
        IntegrableOn (localContinuationDensity D (v i) ∘ L) T)) →
      ∀ {parent child : ℝ → M} {q : M},
      MapsTo parent univ K → MapsTo child univ K → q ∈ K →
      Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 p) → Tendsto child atTop (𝓝 q) →
      ∀ {rParent rChild : ℝ}, 0 < rParent →
      (∀ t ∈ Ioo 0 rParent, Tendsto (fun i ↦ v i (L (c i + ((ρ i*t : ℝ) : ℂ)))) atTop (𝓝 (parent t))) →
      (∀ R ≥ rChild, Tendsto (fun i ↦ v i (L (c i + ((ε i*R : ℝ) : ℂ)))) atTop (𝓝 (child R))) →
      p = q ∨ ∃ b₀ > (0 : ℝ), ∃ (σ : ℕ → ℕ) (z : ℕ → ℂ),
        StrictMono σ ∧ Tendsto z atTop (𝓝 0) ∧
        let d (i : ℕ) := ‖z i-c (σ i)‖
        (∀ i, 0 < d i) ∧ Tendsto d atTop (𝓝 0) ∧
        Tendsto (fun i ↦ ε (σ i)/d i) atTop (𝓝 0) ∧
        Tendsto (fun i ↦ d i/ρ (σ i)) atTop (𝓝 0) ∧
        (∀ Q : Set ℂ, IsCompact Q → Q ⊆ boundaryHalfPlane \ {0} →
          ∀ᶠ i in atTop, MapsTo (planeRescale (c (σ i)) (d i)) Q
            (boundaryNeckHalfAnnulus (c (σ i)) (ε (σ i)*(2*((i:ℝ)+1))/4)
              (4*(ρ (σ i)*(b₀/(2*((i:ℝ)+1))))))) ∧
        ∀ i, z i ∈ boundaryHalfPlane ∧
          (δ ≤ ∫ w in boundaryNeckProbe (c (σ i)) (z i),localContinuationDensity D (v (σ i)) (L w)) ∧
          let a := 2*((i:ℝ)+1)
          let b := b₀/(2*((i:ℝ)+1))
          let T := boundaryNeckHalfAnnulus (c (σ i)) (ε (σ i)*a/4) (4*(ρ (σ i)*b))
          ∃ V : Set R2, IsOpen V ∧ V ⊆ A ∧ ContMDiffOn IR I ∞ (v (σ i)) (closedStrip ∩ V) ∧
            MapsTo (v (σ i)) (closedStrip ∩ V) K ∧ T ⊆ ball (0 : ℂ) 1 ∧ MapsTo L T V ∧
            (∀ q ∈ openStrip ∩ V, LocalContinuationEquation D (v (σ i)) q) ∧
            (∀ q ∈ V, q.2 = s.2 → G.symm (q,v (σ i) q) ∈ range j) ∧
            IntegrableOn (localContinuationDensity D (v (σ i)) ∘ L) T := by
  let L := boundarySourceAffine upper s
  obtain ⟨η,hη,δ,hδ,hAlt⟩ := exists_native_boundary_attachment_or_uniform_charged_probe
    hf D G hω U hT hL hLC he hA hK hUK upper hs hsA hp hpL
  refine ⟨δ,hδ,?_⟩
  intro v c ε ρ hc hε hρ hε₀ hρ₀ hRatio hcR hWide parent child q
    hPK hCK hq hParent hChild rParent rChild hrParent hOut hIn
  by_cases hpq : p = q
  · exact Or.inl hpq
  right
  let read (x : R2 × M) := e (G.symm x)
  have hRead : Continuous read := he.contMDiff.continuous.comp G.symm.contMDiff.continuous
  have hParF := ((hRead.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp hParent).eventually
    (ball_mem_nhds (read (s,p)) hη)
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhdsWithin_iff.1 hParF
  let b₀ := min r rParent / 2
  have hb₀ : 0 < b₀ := half_pos (lt_min hr hrParent)
  have hb₀r : b₀ < r := by dsimp [b₀]; linarith [min_le_left r rParent]
  have hb₀P : b₀ < rParent := by dsimp [b₀]; linarith [min_le_right r rParent]
  have hPar (t : ℝ) (ht : 0 < t) (htb : t ≤ b₀) :
      dist (read (s,parent t)) (read (s,p)) < η := by
    have hBt : t ∈ ball (0 : ℝ) r := by
      rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos ht]
      exact htb.trans_lt hb₀r
    exact hrV ⟨hBt,ht⟩
  have hAnc (t : ℝ) (ht : 0 < t) (htb : t ≤ b₀) :
      ∀ᶠ i in atTop, dist (read (L (c i + ((ρ i*t : ℝ) : ℂ)),
        v i (L (c i + ((ρ i*t : ℝ) : ℂ))))) (read (s,p)) < η := by
    have hdist : Tendsto (fun i ↦ ρ i*t) atTop (𝓝 0) := by
      simpa only [zero_mul] using hρ₀.mul_const t
    have hdistC : Tendsto (fun i ↦ ((ρ i*t : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp hdist
    have hSource : Tendsto (fun i ↦ L (c i + ((ρ i*t : ℝ) : ℂ))) atTop (𝓝 s) := by
      have hh : Tendsto (fun i ↦ c i + ((ρ i*t : ℝ) : ℂ)) atTop (𝓝 0) := by
        simpa only [add_zero] using hc.add hdistC
      simpa only [L,boundarySourceAffine_zero,Function.comp_def] using
        (boundarySourceAffine_smooth upper s).continuous.continuousAt.tendsto.comp hh
    have hF := hRead.continuousAt.tendsto.comp (hSource.prodMk_nhds (hOut t ⟨ht,htb.trans_lt hb₀P⟩))
    exact hF.eventually (isOpen_ball.mem_nhds (hPar t ht htb))
  have hSquare (k : ℕ) : (k:ℝ)+1 ≤ ((k:ℝ)+1)^2 := by
    have hk : 0 ≤ (k:ℝ) := by positivity
    nlinarith only [hk,sq_nonneg (k:ℝ)]
  have hFreq (k : ℕ) : ∃ᶠ i in atTop,
      ∃ z ∈ boundaryNeckHalfAnnulus (c i) (((k : ℝ)+1)^2*ε i) (b₀*ρ i/((k : ℝ)+1)^2),
        δ ≤ ∫ w in boundaryNeckProbe (c i) z,localContinuationDensity D (v i) (L w) := by
    let N := ((k:ℝ)+1)^2
    let a := 2*N+max rChild 0
    let b := b₀/(2*N)
    have hN : 0 < N := by dsimp [N]; positivity
    have hN₁ : 1 ≤ N := (le_add_of_nonneg_left (by positivity : 0 ≤ (k:ℝ))).trans (hSquare k)
    have ha : 0 < a := by dsimp [a]; positivity
    have hb : 0 < b := div_pos hb₀ (mul_pos two_pos hN)
    have hbLe : 2*b ≤ b₀ := by
      change 2*(b₀/(2*N)) ≤ b₀
      have hh : 2*(b₀/(2*N)) = b₀/N := by field_simp [hN.ne']
      rw [hh]
      exact (div_le_iff₀ hN).2 (by nlinarith only [mul_nonneg hb₀.le (sub_nonneg.mpr hN₁)])
    have hAn : ∀ᶠ i in atTop, ∀ t ∈ ({b,2*b} : Set ℝ), let z := L (c i + ((ρ i*t : ℝ) : ℂ));
        dist (e (G.symm (z,v i z))) (e (G.symm (s,p))) < η := by
      filter_upwards [hAnc b hb (by linarith),hAnc (2*b) (by positivity) hbLe] with i hi hi'
      intro t ht
      simp only [mem_insert_iff,mem_singleton_iff] at ht
      rcases ht with rfl|rfl
      · exact hi
      · exact hi'
    have hRA : rChild ≤ 2*a := by
      dsimp [a]
      linarith [le_max_left rChild (0:ℝ),le_max_right rChild (0:ℝ)]
    rcases hAlt hc hε hρ hε₀ hρ₀ hRatio hcR ha hb (hWide a b ha hb) hAn hPK hCK hq hParent hChild
      (fun t ht ↦ hOut t ⟨ht.1,by linarith [ht.2,hbLe,hb₀P]⟩)
      (fun R hR ↦ hIn R (hRA.trans hR)) with hEq|⟨σ,hσ,z,hz⟩
    · exact (hpq hEq).elim
    apply frequently_atTop'.2
    intro M
    obtain ⟨i,hi⟩ := (hσ.tendsto_atTop.eventually_gt_atTop M).exists
    refine ⟨σ i,hi,z i,?_,(hz i).2⟩
    have hlo : ((k:ℝ)+1)^2*ε (σ i) ≤ ε (σ i)*a/2 := by
      change N*ε (σ i) ≤ ε (σ i)*(2*N+max rChild 0)/2
      nlinarith only [mul_nonneg (hε (σ i)).le (le_max_right rChild (0:ℝ))]
    have hhi : 2*(ρ (σ i)*b) = b₀*ρ (σ i)/((k:ℝ)+1)^2 := by
      change 2*(ρ (σ i)*(b₀/(2*N))) = b₀*ρ (σ i)/N
      field_simp [hN.ne']
    rw [← hhi]
    exact ⟨(hz i).1.1,hlo.trans (hz i).1.2.1,(hz i).1.2.2⟩
  let R (k i : ℕ) : Prop :=
    let a := 2*((k:ℝ)+1)
    let b := b₀/(2*((k:ℝ)+1))
    let T := boundaryNeckHalfAnnulus (c i) (ε i*a/4) (4*(ρ i*b))
    ∃ V : Set R2, IsOpen V ∧ V ⊆ A ∧ ContMDiffOn IR I ∞ (v i) (closedStrip ∩ V) ∧
      MapsTo (v i) (closedStrip ∩ V) K ∧ T ⊆ ball (0 : ℂ) 1 ∧ MapsTo L T V ∧
      (∀ q ∈ openStrip ∩ V, LocalContinuationEquation D (v i) q) ∧
      (∀ q ∈ V, q.2 = s.2 → G.symm (q,v i q) ∈ range j) ∧
      IntegrableOn (localContinuationDensity D (v i) ∘ L) T
  have hR (k : ℕ) : ∀ᶠ i in atTop, R k i := hWide _ _ (by positivity) (by positivity)
  obtain ⟨σ,z,hσ,hz,hd,hd₀,hI,hO,hm⟩ :=
    exists_strict_diagonal_intermediate_boundary_neck_probe_with_radius_bounds hε hρ hρ₀ hc hb₀
      (a := fun k ↦ ((k:ℝ)+1)^2) hSquare hR hFreq
  refine ⟨b₀,hb₀,σ,z,hσ,hz,hd,hd₀,hI,hO,?_,fun i ↦ ⟨(hm i).2.1,(hm i).2.2.2.2,(hm i).1⟩⟩
  intro Q hQ hQH
  exact boundary_comparable_exhaustion_of_squared_radius_cuts (fun i ↦ hcR (σ i))
    (fun i ↦ hε (σ i)) (fun i ↦ hρ (σ i)) hd hb₀
    (fun i ↦ (hm i).2.2.1) (fun i ↦ (hm i).2.2.2.1) hQ hQH

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_boundary_attachment_or_strict_diagonal_probe_on_actual_rays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_boundary_attachment_or_strict_diagonal_probe_on_actual_rays
