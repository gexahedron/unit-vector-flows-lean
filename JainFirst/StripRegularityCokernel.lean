module

public import JainFirst.StripRegularPoints
public import JainFirst.StripCompatibleVariation
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Compatible strip variations detect continuous cokernel representatives

At a regular point, end convergence and uniqueness on the time slice localize a cutoff in
`(t, x)`. The compatible cutoff constructed in `StripCompatibleVariation` then pairs
positively with any nonzero continuous covector there. Its time support is in the open
band, so the integral is the actual band integral. Density of regular points detects a
continuous covector on the entire open band. No simplicity hypothesis is used.
-/

public noncomputable section

open Filter Function MeasureTheory Set Topology TauCeti

namespace JainFirst.UREG

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {σ : SymplecticForm V} {J : ℝ × V → AlmostComplexStructure V}
  {u w : ℝ × ℝ → V} {xm xp : ℝ → V} {T : Set ℝ} {n : ℕ∞}

omit [FiniteDimensional ℝ V] in
/-- Band density is density in the topology of the open strip itself, as needed for
integral representatives defined only on that strip. -/
theorem dense_regularPoints_on_band
    (h : univ ×ˢ T ⊆ closure (univ ×ˢ T ∩ regularPoints u xm xp)) :
    Dense {z : ↥(univ ×ˢ T : Set (ℝ × ℝ)) | z.1 ∈ regularPoints u xm xp} := by
  apply Subtype.dense_iff.2
  have heq : Subtype.val '' {z : ↥(univ ×ˢ T : Set (ℝ × ℝ)) |
      z.1 ∈ regularPoints u xm xp} = univ ×ˢ T ∩ regularPoints u xm xp := by
    ext z
    constructor
    · rintro ⟨⟨v, hv⟩, hvR, rfl⟩
      exact ⟨hv, hvR⟩
    · intro hz
      exact ⟨⟨z, hz.1⟩, hz.2, rfl⟩
  rwa [heq]

/-- Localization in the domain persists after restricting to any subspace, in particular
when integral representatives are defined on the open strip. -/
theorem comap_nhds_restrict_le {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} {s : Set A} {x : s} (h : (𝓝 (f x.1)).comap f ≤ 𝓝 x.1) :
    (𝓝 (f x.1)).comap (fun z : s ↦ f z.1) ≤ 𝓝 x := by
  rcases x with ⟨x, hx⟩
  simpa only [comap_comap, Function.comp_def, nhds_subtype_eq_comap] using
    (Filter.comap_mono (m := (Subtype.val : s → A)) h)

/-- A nonzero continuous covector at a regular strip point has positive pairing with a
compactly supported compatible time-dependent variation supported in any prescribed
neighbourhood of its target-time value, and supported in the open time interval. -/
theorem exists_stripVariation_integral_pos
    (hT : IsOpen T) (hJ : ContDiff ℝ n fun p ↦
      LinearMap.toContinuousLinearMap (J p).toLinearMap) (hJσ : ∀ p, σ.Invariant (J p))
    (hu : ContinuousOn u (univ ×ˢ T)) (hw : ContinuousOn w (univ ×ˢ T))
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContinuousOn η (univ ×ˢ T))
    (hxm : ContinuousOn xm T) (hxp : ContinuousOn xp T)
    (hm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot T)
    (hp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop T)
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ univ ×ˢ T) (hreg : z₀ ∈ regularPoints u xm xp)
    (hJ₀ : σ.Tames (J (z₀.2, u z₀))) (hw₀ : w z₀ ≠ 0) (hη₀ : η z₀ ≠ 0)
    {W : Set (ℝ × V)} (hW : W ∈ 𝓝 (z₀.2, u z₀)) :
    ∃ Y : ℝ × V → V →L[ℝ] V, ContDiff ℝ n Y ∧ HasCompactSupport Y ∧
      tsupport Y ⊆ W ∩ (T ×ˢ univ) ∧
      (∀ p, (Y p : Module.End ℝ V) ∈ σ.compatibleTangentSpace (J p)) ∧
      0 < ∫ z in univ ×ˢ T, η z (Y (z.2, u z) (w z)) := by
  rw [mem_regularPoints] at hreg
  have hB : IsOpen (univ ×ˢ T : Set (ℝ × ℝ)) := isOpen_univ.prod hT
  have hlim {l : Filter ℝ} {x : ℝ → V}
      (h : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l T) (hx : ContinuousOn x T) :
      Tendsto u (l ×ˢ 𝓝 z₀.2) (𝓝 (x z₀.2)) := by
    have h' : TendstoUniformlyOn (fun (p : ℝ × ℝ) t ↦ u (p.1, t)) x
        (l ×ˢ 𝓝 z₀.2) T := fun U hU ↦ tendsto_fst.eventually (h U hU)
    exact h'.tendsto_comp (hx.continuousWithinAt hz₀.2)
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_snd,
        tendsto_snd.eventually (hT.mem_nhds hz₀.2)⟩)
  have hinj := comap_nhds_le_nhds_of_forall_slice_eq_imp_eq
    (fun s ↦ hu.continuousAt (hB.mem_nhds ⟨mem_univ _, hz₀.2⟩))
    (hlim hm hxm) (hlim hp hxp) hreg.2.1 hreg.2.2.1 hreg.2.2.2
  have huc : ∀ᶠ z in 𝓝 z₀, ContinuousAt (fun z ↦ (z.2, u z)) z := by
    filter_upwards [hB.mem_nhds hz₀] with z hz
    exact continuousAt_snd.prodMk (hu.continuousAt (hB.mem_nhds hz))
  have hwc : ∀ᶠ z in 𝓝 z₀, ContinuousAt w z := by
    filter_upwards [hB.mem_nhds hz₀] with z hz
    exact hw.continuousAt (hB.mem_nhds hz)
  have hηc : ∀ᶠ z in 𝓝 z₀, ContinuousAt η z := by
    filter_upwards [hB.mem_nhds hz₀] with z hz
    exact hη.continuousAt (hB.mem_nhds hz)
  obtain ⟨Y, hY, hYc, hYW, hYJ, hpos⟩ :=
    exists_contDiff_mem_compatibleTangentSpace_integral_pos
      (μ := (volume : Measure (ℝ × ℝ))) (u := fun z ↦ (z.2, u z)) (w := w)
      hJ hJσ hJ₀ huc hwc hηc hinj hw₀ hη₀
      (inter_mem hW (prod_mem_nhds (hT.mem_nhds hz₀.2) univ_mem))
  refine ⟨Y, hY, hYc, hYW, hYJ, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero] <;> try exact hpos
  intro z hz
  have hzero : Y (z.2, u z) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
    hz ⟨mem_univ _, (hYW h).2.1⟩
  simp [hzero]

/-- Dense regular points force a continuous covector annihilating all compatible strip
variations to vanish. The hypotheses concern only ordinary maps, end limits, and density;
no Sobolev or universal-surjectivity theorem is assumed. -/
theorem eqOn_zero_of_stripVariations
    (hT : IsOpen T) (hJ : ContDiff ℝ n fun p ↦
      LinearMap.toContinuousLinearMap (J p).toLinearMap) (hJσ : ∀ p, σ.Invariant (J p))
    (hu : ContinuousOn u (univ ×ˢ T)) (hw : ContinuousOn w (univ ×ˢ T))
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContinuousOn η (univ ×ˢ T))
    (hxm : ContinuousOn xm T) (hxp : ContinuousOn xp T)
    (hm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot T)
    (hp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop T)
    (hdense : univ ×ˢ T ⊆ closure (univ ×ˢ T ∩ regularPoints u xm xp))
    (hJ₀ : ∀ z ∈ univ ×ˢ T ∩ regularPoints u xm xp, σ.Tames (J (z.2, u z)))
    (hw₀ : ∀ z ∈ univ ×ˢ T ∩ regularPoints u xm xp, w z ≠ 0)
    (hann : ∀ Y : ℝ × V → V →L[ℝ] V, ContDiff ℝ n Y → HasCompactSupport Y →
      tsupport Y ⊆ T ×ˢ univ →
      (∀ p, (Y p : Module.End ℝ V) ∈ σ.compatibleTangentSpace (J p)) →
      ∫ z in univ ×ˢ T, η z (Y (z.2, u z) (w z)) = 0) :
    EqOn η 0 (univ ×ˢ T) := by
  have hzero : EqOn η 0 (univ ×ˢ T ∩ regularPoints u xm xp) := by
    intro z hz
    by_contra hne
    obtain ⟨Y, hY, hYc, hYW, hYJ, hpos⟩ := exists_stripVariation_integral_pos hT hJ hJσ
      hu hw hη hxm hxp hm hp hz.1 hz.2 (hJ₀ z hz) (hw₀ z hz) hne (W := univ) univ_mem
    exact hpos.ne' (hann Y hY hYc (fun p hp ↦ (hYW hp).2) hYJ)
  exact (hzero.of_subset_closure hη continuousOn_const inter_subset_left hdense)

/-- For nonstationary time-dependent Floer strips, regular-point density and nonvanishing
of the perturbed time derivative are conclusions. A continuous covector annihilating all
compatible time-dependent strip variations vanishes, without a simplicity hypothesis. -/
theorem eqOn_zero_of_floer_stripVariations
    (hT : IsOpen T) (hTc : IsPreconnected T)
    (hJ : ContDiff ℝ n fun p ↦ LinearMap.toContinuousLinearMap (J p).toLinearMap)
    (hn : 1 ≤ n) (hJσ : ∀ p, σ.Invariant (J p))
    (hJ₀ : ∀ z ∈ univ ×ˢ T, σ.Tames (J (z.2, u z))) {H : ℝ → V → ℝ}
    (hH : ContDiff ℝ 2 (uncurry H)) (hu : ContDiffOn ℝ 2 u (univ ×ˢ T))
    (hF : ∀ z ∈ univ ×ˢ T, σ.floerOperator
      (fun z x ↦ LinearMap.toContinuousLinearMap (J (z.2, x)).toLinearMap)
      (fun _ _ ↦ 0) (fun z ↦ H z.2) u z = 0)
    (hne : ∃ z ∈ univ ×ˢ T, fderiv ℝ u z stdComplexLineReal ≠ 0)
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hη : ContinuousOn η (univ ×ˢ T))
    (hxm : ContinuousOn xm T) (hxp : ContinuousOn xp T)
    (hm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot T)
    (hp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop T)
    (hann : ∀ Y : ℝ × V → V →L[ℝ] V, ContDiff ℝ n Y →
      HasCompactSupport Y → tsupport Y ⊆ T ×ˢ univ →
      (∀ p, (Y p : Module.End ℝ V) ∈ σ.compatibleTangentSpace (J p)) →
      ∫ z in univ ×ˢ T, η z (Y (z.2, u z)
        (fderiv ℝ u z stdComplexLineImag - σ.hamiltonianVectorField (H z.2) (u z))) = 0) :
    EqOn η 0 (univ ×ˢ T) := by
  let j : ℝ → V → V →L[ℝ] V := fun t x ↦
    LinearMap.toContinuousLinearMap (J (t, x)).toLinearMap
  have hj : ContDiff ℝ 1 (fun p : ℝ × V ↦ j p.1 p.2) := hJ.of_le (mod_cast hn)
  have hjj : ∀ z ∈ univ ×ˢ T,
      j z.2 (u z) ∘L j z.2 (u z) = -ContinuousLinearMap.id ℝ V := by
    intro z _
    ext v
    exact (J (z.2, u z)).apply_apply v
  have hdense := subset_closure_inter_regularPoints hT hTc hj hjj
    hH hu hF hne hxm hxp (fun t ht ↦ hm.tendsto_at ht) (fun t ht ↦ hp.tendsto_at ht)
  have hB : IsOpen (univ ×ˢ T : Set (ℝ × ℝ)) := isOpen_univ.prod hT
  have hu1 : ContDiffOn ℝ 1 u (univ ×ˢ T) := hu.of_le one_le_two
  have hw : ContinuousOn (fun z ↦ fderiv ℝ u z stdComplexLineImag -
      σ.hamiltonianVectorField (H z.2) (u z)) (univ ×ˢ T) := by
    intro z hz
    have hzB := hB.mem_nhds hz
    have hKt : ContDiffAt ℝ 2 (uncurry fun z : ℝ × ℝ ↦ H z.2) (z, u z) :=
      (hH.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).contDiffAt
    have hX := (σ.contDiffAt_hamiltonianVectorField_uncurry (n := 1) hKt).continuousAt.comp
      (x := z) (continuousAt_id.prodMk (hu.continuousOn.continuousAt hzB))
    exact ((((hu1.continuousOn_fderiv_of_isOpen hB le_rfl).continuousAt hzB).clm_apply
      continuousAt_const).sub hX).continuousWithinAt
  apply eqOn_zero_of_stripVariations hT hJ hJσ hu.continuousOn hw hη hxm hxp hm hp hdense
    (fun z hz ↦ hJ₀ z hz.1) _ hann
  intro z hz hzero
  apply (mem_regularPoints.1 hz.2).1
  have h := hF z hz.1
  simpa [SymplecticForm.floerOperator_def, hzero] using h

end JainFirst.UREG
