module

public import JainFirst.HigherJetInverseFamily
public import JainFirst.HigherConvergenceCharts

/-!
# Common smooth Lagrangian-adapted charts

The adapted normal extensions and their inverses are smooth on common windows.
Every finite derivative converges on these same windows. The construction reuses
Tau Ceti's adapted-chart theorem, with its finite inverse-family input replaced by
`exists_smooth_adaptedNormalExtension_family`.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.HigherConvergence

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless] [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {ι : N → M} {α : Type*} {l : Filter α}
  {J₀ : ContMDiffAlmostComplexStructure I ⊤ M}
  {J : α → ContMDiffAlmostComplexStructure I ⊤ M}

/-- A smooth totally real embedding and a smoothly converging structure family have
smooth adapted charts with common source and target windows, on which both coordinate
directions converge in every finite order. The charts and windows precede the order. -/
theorem exists_smooth_totallyReal_adaptedChart_family
    (h : IsTotallyRealEmbedding I' I ∞ J₀.almostComplexStructureAt ι) (x₀ : N)
    (hconv : ∀ᶠ z in 𝓝 x₀, ∀ k : ℕ,
      TendstoContDiffAt ℝ k (fun i ↦ (J i).inChart (ι x₀)) (J₀.inChart (ι x₀)) l
        (extChartAt I (ι x₀) (ι z))) :
    ∃ (ψ₀ : OpenPartialHomeomorph M (F × F)) (ψ : α → OpenPartialHomeomorph M (F × F))
      (T : Set (F × F)) (S : Set E),
      ι x₀ ∈ ψ₀.source ∧ ψ₀.source ⊆ (extChartAt I (ι x₀)).source ∧
      IsAdaptedChart J₀ (range ι) ψ₀ ∧
      (∀ᶠ i in l, ι x₀ ∈ (ψ i).source ∧ (ψ i).source ⊆ (extChartAt I (ι x₀)).source ∧
        IsAdaptedChart (J i) (range ι) (ψ i) ∧ ψ i (ι x₀) = ψ₀ (ι x₀) ∧ T ⊆ (ψ i).target ∧
        MapsTo (extChartAt I (ι x₀)).symm S (ψ i).source) ∧
      IsOpen T ∧ ψ₀ (ι x₀) ∈ T ∧ T ⊆ ψ₀.target ∧
      (∀ k : ℕ, ∀ p ∈ T, TendstoContDiffAt ℝ k (fun i ↦ extChartAt I (ι x₀) ∘ (ψ i).symm)
        (extChartAt I (ι x₀) ∘ ψ₀.symm) l p) ∧
      IsOpen S ∧ extChartAt I (ι x₀) (ι x₀) ∈ S ∧ S ⊆ (extChartAt I (ι x₀)).target ∧
      MapsTo (extChartAt I (ι x₀)).symm S ψ₀.source ∧
      ∀ k : ℕ, ∀ z ∈ S, TendstoContDiffAt ℝ k (fun i ↦ ψ i ∘ (extChartAt I (ι x₀)).symm)
        (ψ₀ ∘ (extChartAt I (ι x₀)).symm) l z := by
  have hℓ' : (1 : ℕ∞) ≤ ⊤ := by simp
  have hk' : (∞ : ℕ∞ω) + 1 ≤ ∞ := by simp
  have hι : ContMDiff I' I ∞ ι := h.isSmoothEmbedding.contMDiff
  have hιd : MDifferentiableAt I' I ι x₀ := (hι x₀).mdifferentiableAt (by simp)
  set y := ι x₀
  set χ := extChartAt I y
  set φ := extChartAt I' x₀
  set γ := writtenInExtChartAt I' I x₀ ι
  obtain ⟨hU₁, hx₀U₁, hγ₁, hγΩ₁⟩ := isOpen_mem_contDiffOn_mapsTo_writtenInExtChartAt hι x₀
  -- The parameter domain, shrunk to where the structures converge.
  obtain ⟨N₀, hN₀conv, hN₀, hx₀N₀⟩ := eventually_nhds_iff.1 hconv
  set U := (φ.target ∩ φ.symm ⁻¹' (ι ⁻¹' χ.source)) ∩ φ.symm ⁻¹' N₀
  have hU : IsOpen U :=
    ((continuousOn_extChartAt_symm x₀).mono inter_subset_left).isOpen_inter_preimage hU₁ hN₀
  have hx₀U : φ x₀ ∈ U := ⟨hx₀U₁, by
    rw [mem_preimage, φ.left_inv (mem_extChartAt_source x₀)]
    exact hx₀N₀⟩
  have hγ : ContDiffOn ℝ ∞ γ U := hγ₁.mono inter_subset_left
  have hγΩ : MapsTo γ U χ.target := hγΩ₁.mono_left inter_subset_left
  have hΩ : IsOpen χ.target := isOpen_extChartAt_target y
  have hγx₀ : γ (φ x₀) = χ y := writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x₀)
  have hJ (i : α) : ContDiffOn ℝ ∞ ((J i).inChart y) χ.target := (J i).contDiffOn_inChart y
  have hJ₀ : ContDiffOn ℝ ∞ (J₀.inChart y) χ.target := J₀.contDiffOn_inChart y
  have hconv' (k : ℕ) (q : F) (hq : q ∈ U) :
      TendstoContDiffAt ℝ k (fun i ↦ (J i).inChart y) (J₀.inChart y) l (γ q) :=
    hN₀conv (φ.symm q) hq.2 k
  -- The model family of adapted charts.
  obtain ⟨e₀, e, T₀, hT₀, hγT₀, hT₀Ω, he₀, hp₀, hs, hT₀e₀, hc₀, hev, hlim⟩ :=
    exists_smooth_adaptedNormalExtension_family (J := fun i ↦ (J i).inChart y)
      hU hΩ hx₀U hγ hγΩ
      (Eventually.of_forall hJ) hJ₀ hconv' (J₀.inChart_inChart y (hγΩ hx₀U))
      (h.isMaximalTotallyRealMap.fderiv_writtenInExtChartAt_injective h.two_mul_finrank hιd)
      (h.isMaximalTotallyRealMap.isMaximalTotallyReal_range_fderiv_writtenInExtChartAt hιd)
  rw [hγx₀] at hγT₀
  have hs₁ : e₀.source ⊆ (φ.target ∩ φ.symm ⁻¹' (ι ⁻¹' χ.source)) ×ˢ univ :=
    hs.trans (prod_mono inter_subset_left subset_rfl)
  -- One open set `O` cuts the sources of all the charts down near `ι x₀`.
  obtain ⟨O, hO, hx₀O, hOe⟩ :=
    h.isSmoothEmbedding.isEmbedding.isInducing.exists_isOpen_extChartAt_zero_mem e₀.open_source hp₀
  -- The limit chart.
  obtain ⟨ψ₀, hψ₀, hψ₀symm, hψ₀src, hψ₀tgt, hx₀ψ₀, hψ₀x₀, hψ₀A⟩ :=
    exists_isAdaptedChart_of_coe_eq_adaptedNormalExtension h.isSmoothEmbedding.contMDiff hℓ' hk'
      he₀ hc₀ hs₁ hO hx₀O hOe
  -- The charts of the family, chosen wherever the model extension is available. At the other
  -- indices `ψ₀` is a placeholder: the conclusions only concern indices eventually along `l`,
  -- where `hev` makes the model extension available.
  have hex (i : α) : ∃ ψ' : OpenPartialHomeomorph M (F × F),
      (⇑(e i) = adaptedNormalExtension γ ((J i).inChart y) ∧ (e i).source = e₀.source ∧
        ContDiffOn ℝ ∞ (e i).symm (e i).target) →
      (∀ x, ψ' x = (e i).symm (χ x)) ∧ (∀ p, ψ'.symm p = χ.symm (e i p)) ∧
      (∀ x, x ∈ ψ'.source ↔ x ∈ χ.source ∧ χ x ∈ (e i).target ∧ x ∈ O) ∧
      (∀ p, p ∈ ψ'.target ↔ p ∈ (e i).source ∧ e i p ∈ χ.target ∧ χ.symm (e i p) ∈ O) ∧
      y ∈ ψ'.source ∧ ψ' y = (φ x₀, 0) ∧ IsAdaptedChart (J i) (range ι) ψ' := by
    by_cases hi : ⇑(e i) = adaptedNormalExtension γ ((J i).inChart y) ∧
      (e i).source = e₀.source ∧ ContDiffOn ℝ ∞ (e i).symm (e i).target
    · obtain ⟨hei, hsi, hci⟩ := hi
      obtain ⟨ψ', hψ'⟩ := exists_isAdaptedChart_of_coe_eq_adaptedNormalExtension
        h.isSmoothEmbedding.contMDiff hℓ' hk' hei hci (hsi ▸ hs₁) hO hx₀O
        (fun z hz ↦ hsi ▸ hOe z hz)
      exact ⟨ψ', fun _ ↦ hψ'⟩
    · exact ⟨ψ₀, fun h' ↦ (hi h').elim⟩
  choose ψ hψ using hex
  -- Eventually along `l` the charts come from the model extensions.
  have hψev := hev.mono fun i hi ↦ And.intro hi (hψ i ⟨hi.1, hi.2.1, hi.2.2.2⟩)
  -- The common target `T`: near `(φ x₀, 0)` the extensions eventually land in `χ (O)`.
  have hV : IsOpen (χ.target ∩ χ.symm ⁻¹' O) :=
    (continuousOn_extChartAt_symm y).isOpen_inter_preimage hΩ hO
  have hmem : χ y ∈ χ.target ∩ χ.symm ⁻¹' O :=
    ⟨mem_extChartAt_target y, by
      rw [mem_preimage, χ.left_inv (mem_extChartAt_source y)]
      exact hx₀O⟩
  obtain ⟨W, hW, hp₀W, hWV⟩ :=
    (tendstoContDiffAt_adaptedNormalExtension (p := (φ x₀, 0)) hU hΩ (hγ.of_le (by simp)) hγΩ
      (Eventually.of_forall fun i => (hJ i).of_le (by simp)) (hJ₀.of_le (by simp))
      hx₀U (hconv' 1 (φ x₀) hx₀U)).exists_isOpen_eventually_mapsTo
      (by rw [adaptedNormalExtension_zero, hγx₀]; exact hV.mem_nhds hmem)
  set T := W ∩ ψ₀.target
  have hT : IsOpen T := hW.inter ψ₀.open_target
  have hTψ₀ : T ⊆ ψ₀.target := inter_subset_right
  have hTe₀ : T ⊆ e₀.source := fun p hp ↦ ((hψ₀tgt p).1 hp.2).1
  -- The common forward domain `S`.
  set S := T₀ ∩ (χ.target ∩ χ.symm ⁻¹' O)
  have hS : IsOpen S := hT₀.inter hV
  have hSΩ : S ⊆ χ.target := fun z hz ↦ hz.2.1
  have hψT : ∀ᶠ i in l, T ⊆ (ψ i).target := by
    filter_upwards [hψev, hWV] with i hi hWi p hp
    obtain ⟨⟨hei, hsi, -, -⟩, -, -, -, hψtgt, -⟩ := hi
    have hq : e i p ∈ χ.target ∩ χ.symm ⁻¹' O := by
      rw [hei]
      exact hWi hp.1
    exact (hψtgt p).2 ⟨hsi ▸ hTe₀ hp, hq.1, hq.2⟩
  have hSψ : ∀ x ∈ χ.symm '' S, ∀ (e' : OpenPartialHomeomorph (F × F) E), T₀ ⊆ e'.target →
      x ∈ χ.source ∧ χ x ∈ e'.target ∧ x ∈ O := by
    rintro _ ⟨z, hz, rfl⟩ e' he'
    refine ⟨χ.map_target hz.2.1, ?_, hz.2.2⟩
    rw [χ.right_inv hz.2.1]
    exact he' hz.1
  refine ⟨ψ₀, ψ, T, S, hx₀ψ₀, fun x hx ↦ ((hψ₀src x).1 hx).1, hψ₀A, ?_, hT,
    ⟨by rw [hψ₀x₀]; exact hp₀W, ψ₀.map_source hx₀ψ₀⟩, hTψ₀, ?_, hS, ⟨hγT₀, hmem⟩, hSΩ,
    fun z hz ↦ (hψ₀src _).2 (hSψ _ (mem_image_of_mem _ hz) e₀ hT₀e₀), ?_⟩
  · filter_upwards [hψev, hψT] with i hi hTψi
    obtain ⟨⟨-, -, hTi, -⟩, -, -, hψsrc, -, hx₀ψ, hψx₀, hψA⟩ := hi
    exact ⟨hx₀ψ, fun x hx ↦ ((hψsrc x).1 hx).1, hψA, hψx₀.trans hψ₀x₀.symm, hTψi,
      fun z hz ↦ (hψsrc _).2 (hSψ _ (mem_image_of_mem _ hz) (e i) hTi)⟩
  · -- The inverse charts read in `χ` are the extensions on `T`.
    intro k p hp
    have hpU : p.1 ∈ U := (hs (hTe₀ hp)).1
    have hlimp := (tendstoContDiffAt_adaptedNormalExtension (p := p) hU hΩ (hγ.of_le (by simp)) hγΩ
      (Eventually.of_forall fun i => (hJ i).of_le (by simp)) (hJ₀.of_le (by simp))
      hpU (hconv' k p.1 hpU)).congr
      (hev.mono fun i hi ↦ hi.1.symm)
    rw [← he₀] at hlimp
    refine hlimp.congr_of_eqOn (hT.mem_nhds hp) ?_ fun q hq ↦ ?_
    · filter_upwards [hψev, hψT] with i hi hTψi q hq
      obtain ⟨-, -, hψsymm, -, hψtgt, -⟩ := hi
      rw [Function.comp_apply, hψsymm, χ.right_inv ((hψtgt q).1 (hTψi hq)).2.1]
    · rw [Function.comp_apply, hψ₀symm, χ.right_inv ((hψ₀tgt q).1 (hTψ₀ hq)).2.1]
  · -- The charts read in `χ` are the inverse extensions on the chart target.
    intro k z hz
    refine (hlim k z hz.1).congr_of_eqOn (hΩ.mem_nhds (hSΩ hz)) ?_ fun w hw ↦ ?_
    · filter_upwards [hψev] with i hi w hw
      obtain ⟨-, hψi, -⟩ := hi
      rw [Function.comp_apply, hψi, χ.right_inv hw]
    · rw [Function.comp_apply, hψ₀, χ.right_inv hw]


variable {form : SmoothTwoForm I M} {hω : form.IsNondegenerate} {i : N → M}

/-- A converging family of smooth tame structures has smooth Lagrangian-adapted charts
on common source and target windows. Both chart directions converge in every finite
order on those windows, which are fixed before the order is specified. -/
theorem exists_converging_smooth_adaptedCharts (hL : hω.IsLagrangianEmbedding I' i)
    {J : ℕ → SmoothAlmostComplexStructure I M} {J₀ : SmoothAlmostComplexStructure I M}
    (hJ₀ : form.Tames J₀) (x : N)
    (hconv : ∀ k : ℕ, ∀ z ∈ (extChartAt I (i x)).target,
      TendstoContDiffAt ℝ k (fun n ↦ (J n).inChart (i x)) (J₀.inChart (i x)) atTop z) :
    ∃ (ψ₀ : PartialDiffeomorph I 𝓘(ℝ, F × F) M (F × F) ∞)
      (ψ : ℕ → PartialDiffeomorph I 𝓘(ℝ, F × F) M (F × F) ∞)
      (S : Set E) (T : Set (F × F)),
      IsAdaptedChart (J₀.toContMDiff ⊤) (range i) ψ₀.toOpenPartialHomeomorph ∧
      i x ∈ ψ₀.source ∧ ψ₀.source ⊆ (extChartAt I (i x)).source ∧
      IsOpen S ∧ extChartAt I (i x) (i x) ∈ S ∧ S ⊆ (extChartAt I (i x)).target ∧
      MapsTo (extChartAt I (i x)).symm S ψ₀.source ∧
      IsOpen T ∧ ψ₀ (i x) ∈ T ∧ T ⊆ ψ₀.target ∧
      (∀ᶠ n in atTop, IsAdaptedChart ((J n).toContMDiff ⊤) (range i)
        (ψ n).toOpenPartialHomeomorph ∧ i x ∈ (ψ n).source ∧
        (ψ n).source ⊆ (extChartAt I (i x)).source ∧ ψ n (i x) = ψ₀ (i x) ∧
        T ⊆ (ψ n).target ∧ MapsTo (extChartAt I (i x)).symm S (ψ n).source) ∧
      (∀ k : ℕ, ∀ y ∈ T, TendstoContDiffAt ℝ k (fun n ↦ extChartAt I (i x) ∘ (ψ n).symm)
        (extChartAt I (i x) ∘ ψ₀.symm) atTop y) ∧
      ∀ k : ℕ, ∀ z ∈ S, TendstoContDiffAt ℝ k (fun n ↦ ψ n ∘ (extChartAt I (i x)).symm)
        (ψ₀ ∘ (extChartAt I (i x)).symm) atTop z := by
  classical
  let : Nonempty N := ⟨x⟩
  have hTR : IsTotallyRealEmbedding I' I ∞
      (J₀.toContMDiff ⊤).almostComplexStructureAt i :=
    hL.isTotallyRealEmbedding_of_tames fun y v hv ↦ by
      simpa only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
        ContMDiffAlmostComplexStructure.almostComplexStructureAt_apply,
        SmoothAlmostComplexStructure.toContMDiff_apply] using
        (SmoothTwoForm.tames_iff.mp hJ₀) (i y) v hv
  have hc : ∀ᶠ y in 𝓝 x, ∀ k : ℕ, TendstoContDiffAt ℝ k
      (fun n ↦ ((J n).toContMDiff ⊤).inChart (i x)) ((J₀.toContMDiff ⊤).inChart (i x))
      atTop (extChartAt I (i x) (i y)) := by
    have hm := hL.isImmersion.contMDiff.continuous.tendsto x
      ((isOpen_extChartAt_source (I := I) (i x)).mem_nhds (mem_extChartAt_source (i x)))
    filter_upwards [hm] with y hy k
    simpa only [SmoothAlmostComplexStructure.toContMDiff_inChart] using
      hconv k _ ((extChartAt I (i x)).map_source hy)
  obtain ⟨θ₀, θ, T, S, hx₀, hs₀, had₀, hev, hT, hxT, hT₀, ha,
    hS, hxS, hSχ, hSm, hb⟩ :=
    exists_smooth_totallyReal_adaptedChart_family hTR x hc
  let ψ₀ : PartialDiffeomorph I 𝓘(ℝ, F × F) M (F × F) ∞ :=
    { θ₀ with
      contMDiffOn_toFun := had₀.contMDiffOn
      contMDiffOn_invFun := had₀.contMDiffOn_symm }
  let ψ (n : ℕ) : PartialDiffeomorph I 𝓘(ℝ, F × F) M (F × F) ∞ :=
    if h : IsAdaptedChart ((J n).toContMDiff ⊤) (range i) (θ n) then
      { θ n with
        contMDiffOn_toFun := h.contMDiffOn
        contMDiffOn_invFun := h.contMDiffOn_symm }
    else ψ₀
  have he : ∀ᶠ n in atTop, (ψ n).toOpenPartialHomeomorph = θ n := by
    filter_upwards [hev] with n hn
    dsimp only [ψ]
    rw [dite_eq_left hn.2.2.1]
    exact OpenPartialHomeomorph.ext _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) rfl
  refine ⟨ψ₀, ψ, S, T, had₀, hx₀, hs₀, hS, hxS, hSχ, hSm, hT, hxT, hT₀, ?_, ?_, ?_⟩
  · filter_upwards [hev, he] with n hn heq
    change IsAdaptedChart _ _ (ψ n).toOpenPartialHomeomorph ∧
      i x ∈ (ψ n).toOpenPartialHomeomorph.source ∧
      (ψ n).toOpenPartialHomeomorph.source ⊆ (extChartAt I (i x)).source ∧
      (ψ n).toOpenPartialHomeomorph (i x) = θ₀ (i x) ∧
      T ⊆ (ψ n).toOpenPartialHomeomorph.target ∧
      MapsTo (extChartAt I (i x)).symm S (ψ n).toOpenPartialHomeomorph.source
    rw [heq]
    exact ⟨hn.2.2.1, hn.1, hn.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2⟩
  · intro k y hy
    exact (ha k y hy).congr (he.mono fun n hn ↦ by rw [← hn]; rfl)
  · intro k z hz
    exact (hb k z hz).congr (he.mono fun n hn ↦ by rw [← hn]; rfl)


end JainFirst.HigherConvergence
