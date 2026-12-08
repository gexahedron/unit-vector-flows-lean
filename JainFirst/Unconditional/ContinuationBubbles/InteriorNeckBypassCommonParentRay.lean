module

public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadActualMapMaximalReadback
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentRayReadout

/-! Literal drifting-parent sampling from the actual original raw chart
readback, including an actual nonzero fractional outer width. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ}

local notation "L" => Complex.equivRealProdCLM

/-- A fixed outer ray based at the actual drifting child centre is read
on the genuine raw signed parent chart, with normalized coordinate
z+a·t for the actual limiting outer-to-signed-parent scale ratio a.
Only the true good relative chart window is used. -/
theorem NativePhysicalAffineMapReadback.tendsto_original_fractional_parent_ray
    {c d : ℕ → ℂ} {ρ r : ℕ → ℝ} {S : Set ℂ} {Z : Finset ℂ} {v : ℂ → M}
    (h : NativePhysicalAffineMapReadback u σ d r v S Z)
    (hr : ∀ᶠ n in atTop, r n ≠ 0)
    {z : ℂ} {a t : ℝ}
    (hCenter : Tendsto (fun n ↦ (c n-d n)/(r n : ℂ)) atTop (𝓝 z))
    (hRatio : Tendsto (fun n ↦ ρ n/r n) atTop (𝓝 a))
    (hGood : z+((a*t : ℝ) : ℂ) ∈ S \ (Z : Set ℂ))
    (hStay : ∀ᶠ n in atTop,
      (c n-d n)/(r n : ℂ)+((((ρ n/r n)*t : ℝ)) : ℂ) ∈ S \ (Z : Set ℂ)) :
    Tendsto (fun n ↦ stripMap (u (σ n)).map (L (c n+((ρ n*t : ℝ) : ℂ))))
      atTop (𝓝 (v (z+((a*t : ℝ) : ℂ)))) := by
  let y (n : ℕ) := (c n-d n)/(r n : ℂ)+((((ρ n/r n)*t : ℝ)) : ℂ)
  have hy : Tendsto y atTop (𝓝 (z+((a*t : ℝ) : ℂ))) :=
    hCenter.add ((Complex.continuous_ofReal.tendsto _).comp (hRatio.mul_const t))
  have hyWithin : Tendsto y atTop (𝓝[S \ (Z : Set ℂ)] (z+((a*t : ℝ) : ℂ))) :=
    tendsto_nhdsWithin_iff.2 ⟨hy,hStay⟩
  have hJoint := HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn
    hGood h.values (h.smooth.continuousOn _ hGood)
  have hVal : Tendsto (fun n ↦ nativeOriginalPhysicalAffineMap u σ d r n (y n))
      atTop (𝓝 (v (z+((a*t : ℝ) : ℂ)))) :=
    hJoint.comp (tendsto_id.prodMk hyWithin)
  refine hVal.congr' ?_
  filter_upwards [hr] with n hn
  change stripMap (u (σ n)).map (L (planeRescale (d n) (r n)
    ((c n-d n)/(r n : ℂ)+((((ρ n/r n)*t : ℝ)) : ℂ)))) =
    stripMap (u (σ n)).map (L (c n+((ρ n*t : ℝ) : ℂ)))
  rw [planeRescale_at_drifting_center _ _ hn _]
  have hRadius : r n*((ρ n/r n)*t) = ρ n*t := by
    calc
      _ = ((ρ n/r n)*r n)*t := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hn]
  rw [hRadius]

/-- At the interior point of the actual parent source, one positive
physical ray can be used after puncturing: nonzero a avoids the mark
itself and small t avoids all other old holes. The endpoint remains
v(z), the existing filled mark, not a separately selected curve. -/
theorem NativePhysicalAffineMapReadback.exists_original_fractional_parent_ray_at_interior
    {c d : ℕ → ℂ} {ρ r : ℕ → ℝ} {S : Set ℂ} {Z : Finset ℂ} {v : ℂ → M}
    (h : NativePhysicalAffineMapReadback u σ d r v S Z)
    (hr : ∀ᶠ n in atTop, r n ≠ 0)
    {z : ℂ} {a : ℝ} (hA : a ≠ 0)
    (hz : z ∈ interior S) (hMark : ContinuousWithinAt v S z)
    (hCenter : Tendsto (fun n ↦ (c n-d n)/(r n : ℂ)) atTop (𝓝 z))
    (hRatio : Tendsto (fun n ↦ ρ n/r n) atTop (𝓝 a)) :
    Tendsto (fun t : ℝ ↦ v (z+((a*t : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 (v z)) ∧
    ∃ b > 0, ∀ t ∈ Ioo (0 : ℝ) b,
      Tendsto (fun n ↦ stripMap (u (σ n)).map (L (c n+((ρ n*t : ℝ) : ℂ))))
        atTop (𝓝 (v (z+((a*t : ℝ) : ℂ)))) := by
  let f (t : ℝ) := z+((a*t : ℝ) : ℂ)
  let U := interior S ∩ ((↑(Z.erase z) : Set ℂ)ᶜ)
  have hU : IsOpen U := isOpen_interior.inter (Z.erase z).finite_toSet.isClosed.isOpen_compl
  have hzU : z ∈ U := ⟨hz,Finset.notMem_erase _ _⟩
  have hfCont : Continuous f := by
    show Continuous (fun t : ℝ ↦ z+((a*t : ℝ) : ℂ))
    exact continuous_const.add (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
  have hF : Tendsto f (𝓝 0) (𝓝 z) := by
    have he : f 0 = z := by dsimp only [f]; rw [mul_zero,Complex.ofReal_zero,add_zero]
    rw [← he]
    exact hfCont.tendsto (0 : ℝ)
  have hNear : ∀ᶠ t in 𝓝 0, f t ∈ U := hF.eventually (hU.mem_nhds hzU)
  have hWithin : Tendsto f (𝓝[>] 0) (𝓝[S] z) :=
    tendsto_nhdsWithin_iff.2 ⟨hF.mono_left nhdsWithin_le_nhds,
      (hNear.mono fun _ hn ↦ interior_subset hn.1).filter_mono nhdsWithin_le_nhds⟩
  refine ⟨(show Tendsto v (𝓝[S] z) (𝓝 (v z)) from hMark).comp hWithin,?_⟩
  obtain ⟨b,hb,hbU⟩ := Metric.mem_nhds_iff.1 hNear
  refine ⟨b,hb,?_⟩
  intro t ht
  have hT : t ∈ ball (0 : ℝ) b := by simp [abs_of_pos ht.1,ht.2]
  have htU : f t ∈ U := hbU hT
  have hNe : f t ≠ z := by
    intro he
    have hn : ((a*t : ℝ) : ℂ) = 0 := by
      apply add_left_cancel (a := z)
      simpa only [f,add_zero] using he
    have hr' : a*t = 0 := by exact_mod_cast hn
    exact (mul_ne_zero hA ht.1.ne') hr'
  have htZ : f t ∉ Z := fun he ↦ htU.2 (Finset.mem_erase.2 ⟨hNe,he⟩)
  have hGood : f t ∈ S \ (Z : Set ℂ) := ⟨interior_subset htU.1,htZ⟩
  have hOpen : IsOpen (interior S \ (Z : Set ℂ)) :=
    isOpen_interior.sdiff Z.finite_toSet.isClosed
  have hTend : Tendsto (fun n ↦ (c n-d n)/(r n : ℂ)+((((ρ n/r n)*t : ℝ)) : ℂ))
      atTop (𝓝 (f t)) :=
    hCenter.add ((Complex.continuous_ofReal.tendsto _).comp (hRatio.mul_const t))
  exact h.tendsto_original_fractional_parent_ray hr hCenter hRatio hGood
    ((hTend.eventually (hOpen.mem_nhds ⟨htU.1,htZ⟩)).mono
      fun _ hh ↦ ⟨interior_subset hh.1,hh.2⟩)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativePhysicalAffineMapReadback.tendsto_original_fractional_parent_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativePhysicalAffineMapReadback.tendsto_original_fractional_parent_ray

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativePhysicalAffineMapReadback.exists_original_fractional_parent_ray_at_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativePhysicalAffineMapReadback.exists_original_fractional_parent_ray_at_interior
