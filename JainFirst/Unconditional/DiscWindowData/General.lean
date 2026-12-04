module

public import JainFirst.Unconditional.DiscWindowData.Interfaces
public import JainFirst.Unconditional.DiscWindowData.Jets

/-!
# Physical data of one fixed strip datum on collapsing windows (statement A)

For a strip datum `A` the unary datum on a domain `d` has one-form `d(unaryTime d)·H(unaryTime d, ·)`
and structure `J(unaryTime d, ·)` (`UnaryStrip.polygonData_oneForm`,
`UnaryStrip.polygonData_endomorphism`). Along gauges `r m`, near a compact set of the locus where
the gauges land in the punctured disc, the pulled-back data are therefore

* one-form: `dτ_m(z)(v) · H(τ_m(z), y)` (chain rule; `pulledTime_regular`),
* structure: `J(τ_m(z), y)`,

with `τ_m = pulledTime (dseq m) (r m)`. In a chart at `x₀` these are a fixed smooth function
of `(dτ_m(z)(v), τ_m(z), e)`, resp. `(τ_m(z), e)` (`structureInChart_contDiffOn`,
`hamiltonianInChart_contDiffOn`). If `τ_m → t₀` with every within derivative, the inner maps
converge with every within derivative (`Jets.lean`: directional derivative, precomposition with the
projection, pairing), hence so do the composites (`Jets.lean`: Faà di Bruno), to
`0 · H(t₀, ·) = 0` and `J(t₀, ·)`: `discWindowDataConverges`.

Also: the affine read of every sphere automorphism is smooth wherever its value is finite
(`contDiffAt_affineRead`), so no differentiability of the gauges is assumed.
-/

@[expose] public noncomputable section

open Bundle Filter Function Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscWindowData

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The affine read of a sphere automorphism is smooth at every point with a finite image. -/
theorem contDiffAt_affineRead (r : SphereAutomorphism) {z : ℂ}
    (hz : r (z : OnePoint ℂ) ≠ OnePoint.infty) : ContDiffAt ℝ ∞ (affineRead r) z := by
  have h := (contMDiffAt_iff.1 (r.contMDiff (z : OnePoint ℂ))).2
  change ContDiffWithinAt ℂ ∞ (writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) (z : OnePoint ℂ) r) _ _ at h
  rw [OnePoint.writtenInExtChartAt_coe_of_ne_infty hz] at h
  have hz' : extChartAt 𝓘(ℂ) (z : OnePoint ℂ) (z : OnePoint ℂ) = z := by
    simp [extChartAt, OnePoint.chartAt_coe]
  rw [hz', modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h
  refine (h.restrict_scalars ℝ).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
  change ((r (w : OnePoint ℂ)).elim 0 id : ℂ) = OnePoint.affineChart (r (w : OnePoint ℂ))
  induction r (w : OnePoint ℂ) using OnePoint.rec with
  | infty => rw [OnePoint.affineChart_infty]; rfl
  | coe p => rw [OnePoint.affineChart_coe]; rfl

/-- Within derivatives on a product locus only see a neighbourhood of the point. -/
theorem iteratedFDerivWithin_prod_eq_inter {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {locus U : Set ℂ} {T : Set E}
    (hU : IsOpen U) {q : ℂ × E} (hq : q.1 ∈ U) (g : ℂ × E → F) (k : ℕ) :
    iteratedFDerivWithin ℝ k g (locus ×ˢ T) q =
      iteratedFDerivWithin ℝ k g ((locus ∩ U) ×ˢ T) q := by
  rw [← iteratedFDerivWithin_inter_open (hU.prod isOpen_univ)
    (show q ∈ U ×ˢ (univ : Set E) from ⟨hq, mem_univ _⟩), prod_inter_prod, inter_univ]

/-- At a point sent into the punctured disc of `d`, the pulled-back time is smooth and the
pulled-back differential of the time is the differential of the pulled-back time. -/
theorem pulledTime_regular {d : PolygonDomain 1} {r : SphereAutomorphism} {z : ℂ}
    (hz : r (z : OnePoint ℂ) ∈ (fun w : ℂ ↦ (w : OnePoint ℂ)) '' d.surface) :
    affineRead r z ∈ d.surface ∧ ContDiffAt ℝ ∞ (pulledTime d r) z ∧
      ∀ v : ℂ, fderiv ℝ (UnaryStrip.unaryTime d) (affineRead r z) (fderiv ℝ (affineRead r) z v) =
        fderiv ℝ (pulledTime d r) z v := by
  obtain ⟨w, hw, hwz⟩ := hz
  have hread : affineRead r z = w := by
    unfold affineRead
    rw [← hwz]
    rfl
  have hne : r (z : OnePoint ℂ) ≠ OnePoint.infty := by
    rw [← hwz]
    exact OnePoint.coe_ne_infty w
  have hφ := contDiffAt_affineRead r hne
  have ht : ContDiffAt ℝ ∞ (UnaryStrip.unaryTime d) (affineRead r z) := by
    rw [hread]
    exact UnaryStrip.unaryTime_contDiffAt d hw
  refine ⟨hread ▸ hw, ht.comp z hφ, fun v ↦ ?_⟩
  have hc := fderiv_comp z (ht.differentiableAt (by simp)) (hφ.differentiableAt (by simp))
  change _ = fderiv ℝ (UnaryStrip.unaryTime d ∘ affineRead r) z v
  rw [hc]
  rfl

section General

variable {Em Hm M : Type} [NormedAddCommGroup Em] [NormedSpace ℝ Em] [TopologicalSpace Hm]
  {I : ModelWithCorners ℝ Em Hm} [MetricSpace M] [ChartedSpace Hm M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- The structures of a strip datum, in the tangent coordinates at `x₀`, read in the chart at
`x₀`, are jointly smooth in the time and the chart point. -/
theorem structureInChart_contDiffOn (A : StripData form) (x₀ : M) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × Em ↦ inTangentCoordinates I I id id
        (fun y ↦ A.complexStructure.tangentEndomorphism (p.1, y)) x₀ ((extChartAt I x₀).symm p.2))
      ((univ : Set ℝ) ×ˢ (extChartAt I x₀).target) := by
  let e := trivializationAt Em (TangentSpace I) x₀
  let eh := trivializationAt (Em →L[ℝ] Em)
    (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) x₀
  let read (p : ℝ × Em) : ℝ × M := (p.1, (extChartAt I x₀).symm p.2)
  let W := (univ : Set ℝ) ×ˢ (extChartAt I x₀).target
  let V := (univ : Set ℝ) ×ˢ e.baseSet
  have hSnd : ContMDiffOn 𝓘(ℝ, ℝ × Em) 𝓘(ℝ, Em) ∞ (@Prod.snd ℝ Em) W :=
    contDiff_snd.contDiffOn.contMDiffOn
  have hread : ContMDiffOn 𝓘(ℝ, ℝ × Em) (𝓘(ℝ).prod I) ∞ read W :=
    contDiff_fst.contDiffOn.contMDiffOn.prodMk
      ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀).comp hSnd (fun _ hp ↦ hp.2))
  have hmap : MapsTo read W V := fun _ hp ↦
    ⟨mem_univ _, TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hp.2⟩
  have hG := (eh.contMDiffOn_iff (IM := 𝓘(ℝ).prod I) (n := ∞)
    (f := fun p : ℝ × M ↦ Bundle.TotalSpace.mk' (Em →L[ℝ] Em)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2
      (A.complexStructure.tangentEndomorphism p))
    (s := V) (fun _ hp ↦ eh.mem_source.2 ⟨hp.2, hp.2⟩)).1
      A.complexStructure.contMDiff_tangentEndomorphism.contMDiffOn
  exact (hG.2.comp hread hmap).contDiffOn

/-- The Hamiltonian of a strip datum, read in the chart at `x₀`, is jointly smooth in the time and
the chart point. -/
theorem hamiltonianInChart_contDiffOn (A : StripData form) (x₀ : M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Em ↦ A.hamiltonian (p.1, (extChartAt I x₀).symm p.2))
      ((univ : Set ℝ) ×ˢ (extChartAt I x₀).target) := by
  let W := (univ : Set ℝ) ×ˢ (extChartAt I x₀).target
  have hSnd : ContMDiffOn 𝓘(ℝ, ℝ × Em) 𝓘(ℝ, Em) ∞ (@Prod.snd ℝ Em) W :=
    contDiff_snd.contDiffOn.contMDiffOn
  have hread : ContMDiffOn 𝓘(ℝ, ℝ × Em) (𝓘(ℝ).prod I) ∞
      (fun p : ℝ × Em ↦ (p.1, (extChartAt I x₀).symm p.2)) W :=
    contDiff_fst.contDiffOn.contMDiffOn.prodMk
      ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀).comp hSnd (fun _ hp ↦ hp.2))
  exact (A.hamiltonian.contMDiff.comp_contMDiffOn hread).contDiffOn

/-- **Statement A.** For every strip datum `A`, along every family of gauges whose pulled-back
strip time collapses to `t₀` on a locus with unique derivatives, the pulled-back unary one-forms
converge to `0` and the pulled-back structures to the structure of `A` at `t₀`, in the shape
`EquationConverges`. -/
theorem discWindowDataConverges (A : StripData form) : DiscWindowDataConverges (I := I) A := by
  intro dseq r locus t₀ hL hcol x₀ K hK hKS k
  have hK₁ : IsCompact (Prod.fst '' K) := hK.image continuous_fst
  have hK₁L : Prod.fst '' K ⊆ locus := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hKS hq).1
  obtain ⟨⟨U, hU, hK₁U, hreg⟩, hconvL⟩ := hcol _ hK₁ hK₁L
  have hS : UniqueDiffOn ℝ (locus ∩ U) := hL.inter hU
  have hT : UniqueDiffOn ℝ (extChartAt I x₀).target := uniqueDiffOn_extChartAt_target x₀
  have hW : UniqueDiffOn ℝ ((locus ∩ U) ×ˢ (extChartAt I x₀).target) := hS.prod hT
  have hKW : K ⊆ (locus ∩ U) ×ˢ (extChartAt I x₀).target := fun q hq ↦
    ⟨⟨(hKS hq).1, hK₁U ⟨q, hq, rfl⟩⟩, (hKS hq).2⟩
  have hK₁S : Prod.fst '' K ⊆ locus ∩ U := fun z hz ↦ ⟨hK₁L hz, hK₁U hz⟩
  -- The pulled-back time on `locus ∩ U`.
  have hτS : ∀ᶠ m in atTop, ContDiffOn ℝ ∞ (pulledTime (dseq m) (r m)) (locus ∩ U) :=
    hreg.mono fun m hm z hz ↦ (pulledTime_regular (hm z hz)).2.1.contDiffWithinAt
  have hconst : ContDiffOn ℝ ∞ (fun _ : ℂ ↦ t₀) (locus ∩ U) := contDiffOn_const
  have hτconv : ∀ i, TendstoUniformlyOn
      (fun m ↦ iteratedFDerivWithin ℝ i (pulledTime (dseq m) (r m)) (locus ∩ U))
      (iteratedFDerivWithin ℝ i (fun _ : ℂ ↦ t₀) (locus ∩ U)) atTop (Prod.fst '' K) := fun i ↦
    ((hconvL i).congr (Eventually.of_forall fun _ z hz ↦
      (iteratedFDerivWithin_inter_open hU (hK₁U hz)).symm)).congr_right fun z hz ↦
      (iteratedFDerivWithin_inter_open hU (hK₁U hz)).symm
  have hfst : ∀ {g : ℂ → ℝ}, ContDiffOn ℝ ∞ g (locus ∩ U) →
      ContDiffOn ℝ ∞ (g ∘ Prod.fst) ((locus ∩ U) ×ˢ (extChartAt I x₀).target) :=
    fun hg ↦ hg.comp contDiff_fst.contDiffOn (fun _ hq ↦ hq.1)
  have hτW : ∀ i, TendstoUniformlyOn (fun m ↦ iteratedFDerivWithin ℝ i
      (pulledTime (dseq m) (r m) ∘ Prod.fst) ((locus ∩ U) ×ˢ (extChartAt I x₀).target))
      (iteratedFDerivWithin ℝ i ((fun _ : ℂ ↦ t₀) ∘ Prod.fst)
        ((locus ∩ U) ×ˢ (extChartAt I x₀).target)) atTop K := fun i ↦
    tendstoUniformlyOn_iteratedFDerivWithin_comp hK hKW hW hS (fun _ hq ↦ hq.1)
      contDiff_fst.contDiffOn hτS hconst hτconv i
  -- The inner map `q ↦ (τ_m(q.1), q.2)`.
  have hfW : ∀ i, TendstoUniformlyOn (fun m ↦ iteratedFDerivWithin ℝ i
      (fun q : ℂ × Em ↦ ((pulledTime (dseq m) (r m) ∘ Prod.fst) q, q.2))
      ((locus ∩ U) ×ˢ (extChartAt I x₀).target))
      (iteratedFDerivWithin ℝ i (fun q : ℂ × Em ↦ (((fun _ : ℂ ↦ t₀) ∘ Prod.fst) q, q.2))
        ((locus ∩ U) ×ˢ (extChartAt I x₀).target)) atTop K :=
    tendstoUniformlyOn_iteratedFDerivWithin_prodMk
      (g := fun m ↦ pulledTime (dseq m) (r m) ∘ Prod.fst) (g₀ := (fun _ : ℂ ↦ t₀) ∘ Prod.fst)
      (h := fun _ ↦ Prod.snd) (h₀ := Prod.snd) hKW hW
      (hτS.mono fun _ hm ↦ hfst hm) (hfst hconst)
      (Eventually.of_forall fun _ ↦ contDiff_snd.contDiffOn) contDiff_snd.contDiffOn
      hτW (fun _ ↦ tendstoUniformlyOn_const_seq)
  have hfS : ∀ᶠ m in atTop, ContDiffOn ℝ ∞
      (fun q : ℂ × Em ↦ ((pulledTime (dseq m) (r m) ∘ Prod.fst) q, q.2))
      ((locus ∩ U) ×ˢ (extChartAt I x₀).target) :=
    hτS.mono fun _ hm ↦ (hfst hm).prodMk contDiff_snd.contDiffOn
  have hf₀S : ContDiffOn ℝ ∞ (fun q : ℂ × Em ↦ (((fun _ : ℂ ↦ t₀) ∘ Prod.fst) q, q.2))
      ((locus ∩ U) ×ˢ (extChartAt I x₀).target) :=
    (hfst hconst).prodMk contDiff_snd.contDiffOn
  refine ⟨fun v _ ↦ ?_, ?_⟩
  · -- The one-forms.
    dsimp only
    have haS : ∀ᶠ m in atTop, ContDiffOn ℝ ∞
        (fun z ↦ fderivWithin ℝ (pulledTime (dseq m) (r m)) (locus ∩ U) z v) (locus ∩ U) :=
      hτS.mono fun _ hm ↦ (hm.fderivWithin hS (by simp)).clm_apply contDiffOn_const
    have ha₀S : ContDiffOn ℝ ∞ (fun z ↦ fderivWithin ℝ (fun _ : ℂ ↦ t₀) (locus ∩ U) z v)
        (locus ∩ U) :=
      (hconst.fderivWithin hS (by simp)).clm_apply contDiffOn_const
    have haW : ∀ i, TendstoUniformlyOn (fun m ↦ iteratedFDerivWithin ℝ i
        ((fun z ↦ fderivWithin ℝ (pulledTime (dseq m) (r m)) (locus ∩ U) z v) ∘ Prod.fst)
        ((locus ∩ U) ×ˢ (extChartAt I x₀).target))
        (iteratedFDerivWithin ℝ i
          ((fun z ↦ fderivWithin ℝ (fun _ : ℂ ↦ t₀) (locus ∩ U) z v) ∘ Prod.fst)
          ((locus ∩ U) ×ˢ (extChartAt I x₀).target)) atTop K := fun i ↦
      tendstoUniformlyOn_iteratedFDerivWithin_comp hK hKW hW hS (fun _ hq ↦ hq.1)
        contDiff_fst.contDiffOn haS ha₀S
        (tendstoUniformlyOn_iteratedFDerivWithin_fderivWithin_apply v hK₁S hS hτS hconst
          hτconv) i
    have hgW := tendstoUniformlyOn_iteratedFDerivWithin_prodMk
      (g := fun m ↦ (fun z ↦ fderivWithin ℝ (pulledTime (dseq m) (r m)) (locus ∩ U) z v) ∘
        Prod.fst)
      (g₀ := (fun z ↦ fderivWithin ℝ (fun _ : ℂ ↦ t₀) (locus ∩ U) z v) ∘ Prod.fst)
      (h := fun m (q : ℂ × Em) ↦ ((pulledTime (dseq m) (r m) ∘ Prod.fst) q, q.2))
      (h₀ := fun q : ℂ × Em ↦ (((fun _ : ℂ ↦ t₀) ∘ Prod.fst) q, q.2)) hKW hW
      (haS.mono fun _ hm ↦ hfst hm) (hfst ha₀S) hfS hf₀S haW hfW
    have hΦ : ContDiffOn ℝ ∞
        (fun p : ℝ × (ℝ × Em) ↦ p.1 * A.hamiltonian (p.2.1, (extChartAt I x₀).symm p.2.2))
        ((univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ (extChartAt I x₀).target)) :=
      contDiff_fst.contDiffOn.mul
        ((hamiltonianInChart_contDiffOn A x₀).comp contDiff_snd.contDiffOn fun _ hp ↦ hp.2)
    have hone := tendstoUniformlyOn_iteratedFDerivWithin_comp_left hK hKW hW
      (uniqueDiffOn_univ.prod (uniqueDiffOn_univ.prod hT)) hΦ
      ((haS.and hτS).mono fun _ hm ↦ ⟨(hfst hm.1).prodMk ((hfst hm.2).prodMk
        contDiff_snd.contDiffOn), fun _ hq ↦ ⟨mem_univ _, mem_univ _, hq.2⟩⟩)
      ((hfst ha₀S).prodMk ((hfst hconst).prodMk contDiff_snd.contDiffOn))
      (fun _ hq ↦ ⟨mem_univ _, mem_univ _, hq.2⟩) hgW k
    refine (hone.congr ?_).congr_right ?_
    · filter_upwards [hreg] with m hm q hq
      rw [iteratedFDerivWithin_prod_eq_inter (locus := locus) hU (hK₁U ⟨q, hq, rfl⟩)]
      refine iteratedFDerivWithin_congr (fun q' hq' ↦ ?_) (hKW hq) k
      have hz : q'.1 ∈ locus ∩ U := hq'.1
      obtain ⟨-, hτz, hchain⟩ := pulledTime_regular (hm q'.1 hz)
      change fderivWithin ℝ (pulledTime (dseq m) (r m)) (locus ∩ U) q'.1 v *
          A.hamiltonian (pulledTime (dseq m) (r m) q'.1, (extChartAt I x₀).symm q'.2) =
        NativeInterface.oneForm (UnaryStrip.polygonData A (dseq m)) (affineRead (r m) q'.1)
          (fderiv ℝ (affineRead (r m)) q'.1 v) ((extChartAt I x₀).symm q'.2)
      unfold NativeInterface.oneForm
      rw [UnaryStrip.polygonData_oneForm, hchain v,
        ← (hτz.differentiableAt (by simp)).fderivWithin (hS _ hz)]
      rfl
    · intro q hq
      rw [iteratedFDerivWithin_prod_eq_inter (locus := locus) hU (hK₁U ⟨q, hq, rfl⟩)]
      congr 1
      funext q'
      simp [fderivWithin_const_apply]
  · -- The structures.
    have hstruct := tendstoUniformlyOn_iteratedFDerivWithin_comp_left hK hKW hW
      (uniqueDiffOn_univ.prod hT) (structureInChart_contDiffOn A x₀)
      (hfS.mono fun _ hm ↦ ⟨hm, fun _ hq ↦ ⟨mem_univ _, hq.2⟩⟩) hf₀S
      (fun _ hq ↦ ⟨mem_univ _, hq.2⟩) hfW k
    refine (hstruct.congr (Eventually.of_forall fun m q hq ↦ ?_)).congr_right fun q hq ↦ ?_
    · rw [iteratedFDerivWithin_prod_eq_inter (locus := locus) hU (hK₁U ⟨q, hq, rfl⟩)]
      congr 1
      funext q'
      change inTangentCoordinates I I id id
          (fun y ↦ A.complexStructure.tangentEndomorphism (pulledTime (dseq m) (r m) q'.1, y))
          x₀ _ =
        inTangentCoordinates I I id id
          (fun y ↦ ((UnaryStrip.polygonData A (dseq m)).complexStructure
            (affineRead (r m) q'.1)).toEndomorphism y) x₀ _
      congr 1
      funext y
      exact (UnaryStrip.polygonData_endomorphism A (dseq m) _ y).symm
    · rw [iteratedFDerivWithin_prod_eq_inter (locus := locus) hU (hK₁U ⟨q, hq, rfl⟩)]
      rfl

end General

end JainFirst.Unconditional.DiscWindowData
