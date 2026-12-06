# Exact source excerpts

These are verbatim source excerpts, not a new Lean file or a kernel check. Declaration excerpts stop at `:= by`; the proofs remain in their original files. Context excerpts identify the critical upstream binders. Full source hashes are in `provenance.json`.

## splitting structure

`upstream` — `PaperLib/Analysis/Bifurcation/LyapunovSchmidt.lean:40–55`

```lean
structure LyapunovSchmidtSplitting {𝕜 E Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (L₀ : E →L[𝕜] Y) where
  /-- Chosen topological complement $E_1$ of $\ker L_0$ in $E$. -/
  domCompl : Submodule 𝕜 E
  /-- Chosen topological complement $Y_0$ of $\mathrm{ran}\, L_0$ in $Y$. -/
  codomCompl : Submodule 𝕜 Y
  /-- Topological-complement witness for $\ker L_0$ and `domCompl`. -/
  isTopCompl_dom : Submodule.IsTopCompl L₀.ker domCompl
  /-- Topological-complement witness for `codomCompl` and $\mathrm{ran}\, L_0$. -/
  isTopCompl_codom : Submodule.IsTopCompl codomCompl L₀.range
  /-- Continuous linear isomorphism `domCompl ≃L[𝕜] L₀.range` induced by $L_0$. -/
  equivRange : domCompl ≃L[𝕜] L₀.range
  /-- Pointwise agreement `(equivRange w : Y) = L₀ w` on `domCompl`. -/
  coe_equivRange : ∀ w : domCompl, (equivRange w : Y) = L₀ w
namespace LyapunovSchmidtSplitting
```

## Fredholm context

`upstream` — `PaperLib/Analysis/Bifurcation/LyapunovSchmidt.lean:233–237`

```lean
end ClosedCompl
section Fredholm
variable {𝕜 E Y : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
/-- Every Fredholm operator over a complete nontrivially normed field admits a splitting with
```

## exists_of_isFredholm

`upstream` — `PaperLib/Analysis/Bifurcation/LyapunovSchmidt.lean:239–243`

```lean
theorem exists_of_isFredholm {L₀ : E →L[𝕜] Y} (hF : L₀.IsFredholm) :
    ∃ S : LyapunovSchmidtSplitting L₀, FiniteDimensional 𝕜 L₀.ker ∧
      FiniteDimensional 𝕜 S.codomCompl ∧
      Module.finrank 𝕜 S.codomCompl = Module.finrank 𝕜 (Y ⧸ L₀.range) ∧
      L₀.index = (Module.finrank 𝕜 L₀.ker : ℤ) - Module.finrank 𝕜 S.codomCompl := by
```

## reduction context

`upstream` — `PaperLib/Analysis/Bifurcation/LyapunovSchmidt.lean:446–453`

```lean
end LinearSecondDeriv
section ReductionAndJets
variable {𝕜 Λ E Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Λ] [NormedSpace 𝕜 Λ] [CompleteSpace Λ]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
section BasePoint
variable {F : Λ × E → Y} {Ω : Set (Λ × E)} {μ₀ : Λ} {x₀ : E} {n : WithTop ℕ∞}
  (S : LyapunovSchmidtSplitting (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀))
```

## exists_isOpen_contDiffOn_complementMap_reducedMap

`upstream` — `PaperLib/Analysis/Bifurcation/LyapunovSchmidt.lean:500–511`

```lean
theorem exists_isOpen_contDiffOn_complementMap_reducedMap (hF₀ : F (μ₀, x₀) = 0) :
    ∃ (U : Set (Λ × (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀).ker)) (V : Set S.domCompl),
      IsOpen U ∧ (μ₀, 0) ∈ U ∧ IsOpen V ∧ (0 : S.domCompl) ∈ V ∧
      ContDiffOn 𝕜 n (S.complementMap hΩ hmem hf hn) U ∧
      ContDiffOn 𝕜 n (S.reducedMap hΩ hmem hf hn) U ∧
      (∀ p ∈ U, (p.1, x₀ + (p.2 : E) + (S.complementMap hΩ hmem hf hn p : E)) ∈ Ω ∧
        S.complementMap hΩ hmem hf hn p ∈ V) ∧
      ∀ p ∈ U, ∀ w ∈ V,
        (S.projRange (F (p.1, x₀ + (p.2 : E) + (w : E))) = 0 ↔
          w = S.complementMap hΩ hmem hf hn p) ∧
        (F (p.1, x₀ + (p.2 : E) + (w : E)) = 0 ↔
          w = S.complementMap hΩ hmem hf hn p ∧ S.reducedMap hΩ hmem hf hn p = 0) := by
```

## exists_zeroSetHomeomorph_complementMap_reducedMap

`upstream` — `PaperLib/Analysis/Bifurcation/LyapunovSchmidt.lean:547–558`

```lean
theorem exists_zeroSetHomeomorph_complementMap_reducedMap (hF₀ : F (μ₀, x₀) = 0) :
    ∃ (U' : Set (Λ × (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀).ker)) (V' : Set S.domCompl),
      IsOpen U' ∧ (μ₀, 0) ∈ U' ∧ IsOpen V' ∧ (0 : S.domCompl) ∈ V' ∧
      let W : Set (Λ × E) :=
        {q : Λ × E | (q.1, S.projKer (q.2 - x₀)) ∈ U' ∧ S.projDomCompl (q.2 - x₀) ∈ V'}
      IsOpen W ∧ (μ₀, x₀) ∈ W ∧ W ⊆ Ω ∧
      ∃ e : {p : Λ × (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀).ker |
          p ∈ U' ∧ S.reducedMap hΩ hmem hf hn p = 0} ≃ₜ {q : Λ × E | q ∈ W ∧ F q = 0},
        (∀ p, (e p : Λ × E) =
          (p.1.1, x₀ + (p.1.2 : E) + (S.complementMap hΩ hmem hf hn p.1 : E))) ∧
        ∀ q, (e.symm q : Λ × (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀).ker) =
          (q.1.1, S.projKer (q.1.2 - x₀)) := by
```

## existing Fredholm package

`local` — `.lake/packages/mathlib/Mathlib/Analysis/Normed/Operator/Fredholm/Basic.lean:178–200`

```lean
structure FredholmPackage (u : E →L[𝕜] F) where
  /-- A `FredholmDecomposition` of the domain. -/
  decDom : FredholmDecomposition 𝕜 E
  /-- A `FredholmDecomposition` of the codomain. -/
  decCodom : FredholmDecomposition 𝕜 F
  /-- An isomorphism between the essential parts of `decDom` and `decCodom`. -/
  equiv : decDom.X₁ ≃L[𝕜] decCodom.X₁
  eq_equiv : u = decCodom.X₁.subtypeL ∘L equiv ∘L decDom.proj

lemma FredholmPackage.ker_eq {u : E →L[𝕜] F} (pkg : FredholmPackage u) :
    u.ker = pkg.decDom.X₀ := by simp [pkg.eq_equiv, ker_comp]

lemma FredholmPackage.range_eq {u : E →L[𝕜] F} (pkg : FredholmPackage u) :
    u.range = pkg.decCodom.X₁ := by
  simp [pkg.eq_equiv, range_comp]

lemma FredholmPackage.mapsTo {u : E →L[𝕜] F} (pkg : FredholmPackage u) :
    MapsTo u pkg.decDom.X₁ pkg.decCodom.X₁ := by
  simpa [← FredholmPackage.range_eq, LinearMap.coe_range] using Set.mapsTo_range _ _

lemma FredholmPackage.equiv_eq_restrict {u : E →L[𝕜] F} (pkg : FredholmPackage u) :
    pkg.equiv = u.restrict pkg.mapsTo := by
  ext x
```

## IsFredholm.nonempty_fredholmPackage

`local` — `.lake/packages/mathlib/Mathlib/Analysis/Normed/Operator/Fredholm/Basic.lean:322–323`

```lean
theorem IsFredholm.nonempty_fredholmPackage {u : E →L[𝕜] F}
    (u_fred : IsFredholm u) : Nonempty (FredholmPackage u) := by
```

## hasRightInverse_coprod

`local` — `.lake/packages/TauCeti/TauCeti/Analysis/Fredholm/UniversalLevelSet.lean:67–69`

```lean
theorem hasRightInverse_coprod (hD₁ : ContinuousLinearMap.IsFredholm D₁)
    (hD : Function.Surjective (D₁.coprod D₂)) :
    (D₁.coprod D₂).HasRightInverse := by
```

## closedComplemented_ker_coprod

`local` — `.lake/packages/TauCeti/TauCeti/Analysis/Fredholm/UniversalLevelSet.lean:104–109`

```lean
theorem closedComplemented_ker_coprod (hD₁ : ContinuousLinearMap.IsFredholm D₁)
    (hD : Function.Surjective (D₁.coprod D₂)) :
    (D₁.coprod D₂).ker.ClosedComplemented :=
  let hright := hD₁.hasRightInverse_coprod hD
  ContinuousLinearMap.closedComplemented_ker_of_rightInverse _ hright.rightInverse
    hright.rightInverse_rightInverse
```

## parameter map context and definition

`local` — `.lake/packages/TauCeti/TauCeti/Analysis/Fredholm/LevelSet/Parametric.lean:86–105`

```lean

variable {K E Λ F : Type*} [NontriviallyNormedField K]
variable [NormedAddCommGroup E] [NormedSpace K E] [CompleteSpace E]
variable [NormedAddCommGroup Λ] [NormedSpace K Λ] [CompleteSpace Λ]
variable [NormedAddCommGroup F] [NormedSpace K F] [CompleteSpace F]
variable {f : E × Λ → F} {D₁ : E →L[K] F} {D₂ : Λ →L[K] F}
variable {x : E} {l : Λ} {c : F}

/-- The local projection from a universal level set to its parameter space, written in the
regular-level-set chart at `(x, l)`.

The function is meaningful on the target of the level-set chart, a neighbourhood of the origin.
As with `TauCeti.levelSetChart`, its value outside that target is an irrelevant total extension. -/
noncomputable def levelSetParameterMap
    (hf : HasStrictFDerivAt f (D₁.coprod D₂) (x, l))
    (hD : Surjective (D₁.coprod D₂))
    (hker : (D₁.coprod D₂).ker.ClosedComplemented)
    (hxl : f (x, l) = c) : (D₁.coprod D₂).ker → Λ :=
  fun k ↦ (((levelSetChart hf (LinearMap.range_eq_top.mpr hD) hker hxl).symm k :
    ↥{z | f z = c}) : E × Λ).2
```

## levelSetParameterMap_levelSetChart

`local` — `.lake/packages/TauCeti/TauCeti/Analysis/Fredholm/LevelSet/Parametric.lean:132–139`

```lean
theorem levelSetParameterMap_levelSetChart
    (hf : HasStrictFDerivAt f (D₁.coprod D₂) (x, l))
    (hD : Surjective (D₁.coprod D₂))
    (hker : (D₁.coprod D₂).ker.ClosedComplemented)
    (hxl : f (x, l) = c) {z : ↥{z | f z = c}}
    (hz : z ∈ (levelSetChart hf (LinearMap.range_eq_top.mpr hD) hker hxl).source) :
    levelSetParameterMap hf hD hker hxl
        (levelSetChart hf (LinearMap.range_eq_top.mpr hD) hker hxl z) = ((z : E × Λ)).2 := by
```

## contDiffAt_levelSetParameterMap

`local` — `.lake/packages/TauCeti/TauCeti/Analysis/Fredholm/LevelSet/Parametric.lean:158–164`

```lean
theorem contDiffAt_levelSetParameterMap {n : ℕ∞ω}
    (hf : HasStrictFDerivAt f (D₁.coprod D₂) (x, l))
    (hcont : ContDiffAt K n f (x, l))
    (hD : Surjective (D₁.coprod D₂))
    (hker : (D₁.coprod D₂).ker.ClosedComplemented)
    (hxl : f (x, l) = c) :
    ContDiffAt K n (levelSetParameterMap hf hD hker hxl) 0 := by
```

## surjective_fderiv_levelSetParameterMap_iff

`local` — `.lake/packages/TauCeti/TauCeti/Analysis/Fredholm/LevelSet/Parametric.lean:204–209`

```lean
theorem surjective_fderiv_levelSetParameterMap_iff
    (hf : HasStrictFDerivAt f (D₁.coprod D₂) (x, l))
    (hD : Surjective (D₁.coprod D₂))
    (hker : (D₁.coprod D₂).ker.ClosedComplemented)
    (hxl : f (x, l) = c) :
    Surjective (fderiv K (levelSetParameterMap hf hD hker hxl) 0) ↔ Surjective D₁ := by
```

## residual_isRegularParameterOn_of_fredholm

`local` — `JainFirst/ParametricTransversality.lean:135–143`

```lean
theorem residual_isRegularParameterOn_of_fredholm [SecondCountableTopology (X × P)]
    {f : X × P → Y} {U : Set (X × P)} {c : Y} {k : ℕ∞ω}
    (hcont : ∀ z ∈ U, f z = c → ContDiffAt ℝ k f z)
    (hFred : ∀ z ∈ U, f z = c →
      ((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ X P)).IsFredholm)
    (htotal : ∀ z ∈ U, f z = c → Surjective (fderiv ℝ f z))
    (hk : ∀ z ∈ U, f z = c →
      (((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ X P)).index.toNat + 1 : ℕ) ≤ k) :
    ∀ᶠ p in residual P, IsRegularParameterOn f U c p := by
```

## dense_residual_forall

`local` — `JainFirst/ParametricTransversality.lean:197–199`

```lean
theorem dense_residual_forall {ι : Type*} [Countable ι] {regular : ι → P → Prop}
    (h : ∀ j, ∀ᶠ p in residual P, regular j p) :
    (∀ᶠ p in residual P, ∀ j, regular j p) ∧ Dense {p | ∀ j, regular j p} := by
```

## exists_finite_continuationHamiltonianDirections

`local` — `JainFirst/Pairwise/HamiltonianImageContinuationFiniteDirections.lean:108–120`

```lean
theorem exists_finite_continuationHamiltonianDirections
    (L : X →L[ℝ] Lp V p ((volume : Measure ℂ).restrict (Ω : Set ℂ))) (hL : L.IsFredholm)
    {Jcr Scr : ℂ → V →L[ℝ] V} (hΩ : IsPreconnected (Ω : Set ℂ))
    (hJcr : ContDiffOn ℝ 3 Jcr Ω) (hScr : ContDiffOn ℝ 2 Scr Ω)
    (hJsq : ∀ z ∈ Ω, Jcr z * Jcr z = -1)
    (hκne : ∀ z ∈ Ω, κ z ≠ 0)
    (hp : 1 < p) (hpt : p ≠ ⊤) (hq : 1 < q) (hqt : q ≠ ⊤)
    (htest : ∀ φ : 𝓓(Ω, V), ∃ x : X, L x =ᵐ[volume.restrict Ω] fun z ↦ κ z •
      (fderiv ℝ (φ : ℂ → V) z 1 + Jcr z (fderiv ℝ (φ : ℂ → V) z Complex.I) + Scr z (φ z)))
    (hW : IsOpen W) (hWne : W.Nonempty) (hWΩ : W ⊆ Ω) :
    ∃ (n : ℕ) (K : Fin n → ContinuationHamiltonianOver I M W),
      ∀ y : Lp V p ((volume : Measure ℂ).restrict (Ω : Set ℂ)), ∃ (x : X) (c : Fin n → ℝ),
        y = L x + ∑ i, c i • continuationWeightedHamiltonianColumn u frame hframe hκ hω hWΩ (K i) := by
```

## exists_surjective_continuationFiniteHamiltonianFamily

`local` — `JainFirst/Pairwise/HamiltonianImageContinuationFiniteFamily.lean:204–216`

```lean
theorem exists_surjective_continuationFiniteHamiltonianFamily
    (L : X →L[ℝ] Lp V p ((volume : Measure ℂ).restrict (Ω : Set ℂ))) (hL : L.IsFredholm)
    {Jcr Scr : ℂ → V →L[ℝ] V} (hΩ : IsPreconnected (Ω : Set ℂ))
    (hJcr : ContDiffOn ℝ 3 Jcr Ω) (hScr : ContDiffOn ℝ 2 Scr Ω)
    (hJsq : ∀ z ∈ Ω, Jcr z * Jcr z = -1)
    (hκne : ∀ z ∈ Ω, κ z ≠ 0)
    (hp : 1 < p) (hpt : p ≠ ⊤) (hq : 1 < q) (hqt : q ≠ ⊤)
    (htest : ∀ φ : 𝓓(Ω, V), ∃ x : X, L x =ᵐ[volume.restrict Ω] fun z ↦ κ z •
      (fderiv ℝ (φ : ℂ → V) z 1 + Jcr z (fderiv ℝ (φ : ℂ → V) z Complex.I) + Scr z (φ z)))
    (hW : IsOpen W) (hWne : W.Nonempty) :
    ∃ (m : ℕ) (K : Fin m → ContinuationHamiltonianOver I M W),
      Surjective (L.coprod
        (continuationWeightedHamiltonianParameterMap u frame hframe hκ hω hWΩ K)) := by
```

## exists_locally_rigid_continuationFiniteHamiltonianFamily

`local` — `JainFirst/Pairwise/HamiltonianImageContinuationLocalRegularity.lean:116–148`

```lean
theorem exists_locally_rigid_continuationFiniteHamiltonianFamily
    {D : ContinuationData form} {lower upper : ChordInterval → Set M}
    {input output : C(ChordInterval, M)}
    (u : ContinuationStrip D lower upper input output)
    (frame : ∀ z : ℂ, TangentSpace I (stripMap u.map (ρ z)) ≃L[ℝ] V)
    (hframe : ∀ v : (z : ℂ) → TangentSpace I (stripMap u.map (ρ z)),
      ContinuousOn (fun z ↦ (⟨stripMap u.map (ρ z), v z⟩ : TangentBundle I M)) Ω →
      ContinuousOn (fun z ↦ frame z (v z)) Ω)
    (hω : form.IsNondegenerate) (L : X →L[ℝ] Y) (hL : L.IsFredholm) (hLidx : L.index = 0)
    {Jcr Scr : ℂ → V →L[ℝ] V} (hΩ : IsPreconnected (Ω : Set ℂ))
    (hJcr : ContDiffOn ℝ 3 Jcr Ω) (hScr : ContDiffOn ℝ 2 Scr Ω)
    (hJsq : ∀ z ∈ Ω, Jcr z * Jcr z = -1)
    {κ : ℂ → ℝ} (hκ : ContinuousOn κ Ω) (hκne : ∀ z ∈ Ω, κ z ≠ 0)
    (hp : 1 < p) (hpt : p ≠ ⊤) (hq : 1 < q) (hqt : q ≠ ⊤)
    (htest : ∀ φ : 𝓓(Ω, V), ∃ x : X, L x =ᵐ[volume.restrict Ω] fun z ↦ κ z •
      (fderiv ℝ (φ : ℂ → V) z 1 + Jcr z (fderiv ℝ (φ : ℂ → V) z Complex.I) + Scr z (φ z)))
    (hW : IsOpen W) (hWne : W.Nonempty) (hWΩ : W ⊆ Ω)
    (hchart : ∀ (m : ℕ) (K : Fin m → ContinuationHamiltonianOver I M W),
      ∃ (f : X × (Fin m → ℝ) → Y) (U : Set (X × (Fin m → ℝ))),
        IsOpen U ∧ (0, 0) ∈ U ∧ ContDiffOn ℝ 1 f U ∧ f (0, 0) = 0 ∧
        (fderiv ℝ f (0, 0)).comp (ContinuousLinearMap.inl ℝ X (Fin m → ℝ)) = L ∧
        ∀ᶠ a : Fin m → ℝ in 𝓝 0, f (0, a) =
          continuationWeightedHamiltonianColumn u frame hframe hκ hω hWΩ
            (finiteHamiltonianCombination K a)) :
    ∃ (m : ℕ) (K : Fin m → ContinuationHamiltonianOver I M W) (f : X × (Fin m → ℝ) → Y),
      (∀ᶠ a : Fin m → ℝ in 𝓝 0, f (0, a) =
        continuationWeightedHamiltonianColumn u frame hframe hκ hω hWΩ
          (finiteHamiltonianCombination K a)) ∧
      ∃ U : Set (X × (Fin m → ℝ)), IsOpen U ∧ (0, 0) ∈ U ∧ ContDiffOn ℝ 1 f U ∧
      ∃ B : Set (Fin m → ℝ), IsNowhereDense B ∧
        ∀ p ∉ B, ∀ x, (x, p) ∈ U → f (x, p) = 0 →
          ((fderiv ℝ f (x, p)).comp (ContinuousLinearMap.inl ℝ X (Fin m → ℝ))).IsInvertible ∧
          ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ ∀ y ∈ N, f (y, p) = 0 → y = x := by
```

## exists_selectedSection_nativeZeroHomeomorph

`local` — `JainFirst/Pairwise/NativeSelectedStageNativeRecovery.lean:117–127`

```lean
theorem exists_selectedSection_nativeZeroHomeomorph
    {axes : Dt → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {stage : Finset E} (hs : stage ≠ ∅)
    {i o : mixedStageChord G (P.data stage) stage} (u : Strip (P.data stage) i o) :
    let C := selectedSection G φ P hw hs u
    ∃ O : Set C(ChordInterval × ChordInterval, Pt), IsOpen O ∧ u.map ∈ O ∧
      ∃ H : {b : StripW1p δ C.planes 4 //
          b ∈ C.chart.region ∧ C.chart.map b ∈ O ∧ C.chart.sectionMap b = 0} ≃ₜ
        {v : Strip (P.data stage) i o // v.map ∈ O},
        ∀ b, (H b).val.map = C.chart.map b.val := by
```

## allStages_observedChartAt_of_baseCoverage

`local` — `JainFirst/Pairwise/NativeSelectedStageQuotientCoverage.lean:70–75`

```lean
theorem allStages_observedChartAt_of_baseCoverage (hw : StageWeight G φ P δ)
    (hReg : RetainedRegular G φ P hw)
    (hBase : ∀ (i o : mixedStageChord G (P.data ∅) ∅) (q : Floer.StripModuli i o),
      HasObservedChartAt (δ := δ) G φ P ∅ i o q) :
    ∀ (s : Finset E) (i o : mixedStageChord G (P.data s) s) (q : Floer.StripModuli i o),
      HasObservedChartAt (δ := δ) G φ P s i o q := by
```

## exists_continuous_sliceZero_of_strong

`local` — `JainFirst/Unconditional/Gluing/StrongParametricNewton.lean:70–81`

```lean
theorem exists_continuous_sliceZero_of_strong [CompleteSpace E] {P : Type*} [TopologicalSpace P]
    (f : P → E → F) (D : P → E →L[ℝ] F) (Q : P → F →L[ℝ] E) {B C r : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hDQ : ∀ p, (D p).comp (Q p) = ContinuousLinearMap.id ℝ F) (hQ : ∀ p, ‖Q p‖ ≤ B)
    (hquadratic : ∀ p, ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
      ‖remainder (f p) (D p) x - remainder (f p) (D p) y‖ ≤ C * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hsmall : 4 * B * C * r ≤ 1) (hdefect : ∀ p, B * ‖f p 0‖ ≤ r / 2)
    (hfc : ∀ x ∈ closedBall (0 : E) r, Continuous fun p ↦ f p x)
    (hDc : ∀ x, Continuous fun p ↦ D p x) (hQc : ∀ y, Continuous fun p ↦ Q p y) :
    ∃ sol : P → E, Continuous sol ∧ ∀ p, sol p ∈ closedBall (0 : E) r ∧ sol p ∈ (Q p).range ∧
      f p (sol p) = 0 ∧ ‖sol p‖ ≤ 2 * B * ‖f p 0‖ ∧
      ∀ y ∈ closedBall (0 : E) r, y ∈ (Q p).range → f p y = 0 → y = sol p := by
```

## exists_continuous_sliceZero_of_splice

`local` — `JainFirst/Unconditional/Gluing/StrongParametricNewton.lean:206–221`

```lean
theorem exists_continuous_sliceZero_of_splice [CompleteSpace E] [CompleteSpace F]
    {P : Type*} [TopologicalSpace P]
    (f : P → E → F) (D : P → E →L[ℝ] F) (S : P → F →L[ℝ] E) {a b C r : ℝ}
    (hb : 0 ≤ b) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hD : ∀ p, ‖D p‖ ≤ a) (hS : ∀ p, ‖S p‖ ≤ b)
    (hsplice : ∀ p, ‖(D p).comp (S p) - ContinuousLinearMap.id ℝ F‖ ≤ 1 / 2)
    (hquadratic : ∀ p, ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
      ‖remainder (f p) (D p) x - remainder (f p) (D p) y‖ ≤ C * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hsmall : 8 * b * C * r ≤ 1) (hdefect : ∀ p, 2 * b * ‖f p 0‖ ≤ r / 2)
    (hfc : ∀ x ∈ closedBall (0 : E) r, Continuous fun p ↦ f p x)
    (hDc : ∀ x, Continuous fun p ↦ D p x) (hSc : ∀ y, Continuous fun p ↦ S p y) :
    ∃ sol : P → E, Continuous sol ∧ ∀ p, sol p ∈ closedBall (0 : E) r ∧
      sol p ∈ (neumannRightInverse (D p) (S p)).range ∧ sol p ∈ (S p).range ∧
      f p (sol p) = 0 ∧ ‖sol p‖ ≤ 4 * b * ‖f p 0‖ ∧
      ∀ y ∈ closedBall (0 : E) r, y ∈ (neumannRightInverse (D p) (S p)).range →
        f p y = 0 → y = sol p := by
```
