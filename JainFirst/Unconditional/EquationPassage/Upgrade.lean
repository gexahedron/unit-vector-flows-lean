module

public import JainFirst.Unconditional.EquationPassage.TimeMap
public import JainFirst.ChordFlowConcentrationDensity
public import JainFirst.Floer.V4.PolygonCharts.ChordFlowRawEnd
public import JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.PairExistence.ChordEndSpectrum
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.StripCompactnessRescaling
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# The equation passes to every principal limit

For a strip datum `A` on a compact symplectic target with compact Lagrangian embedding branes and an
isometric immersion `e` into a normed space:

* `principalLimit_of_tendsto`: if the strips converge locally uniformly on `complexStrip \ Z` and
  their ambient first derivatives are bounded on the compact subsets of the window, the limit is a
  principal limit (smooth up to both boundary lines, the actual Floer equation of `A`, the two
  boundary conditions, all jets) — on the same sequence;
* `equationPassageAt_of_smallEnergy`: with the small-energy estimate of threshold `δ₀`, the statement
  `EquationPassageAt A L₀ L₁ (δ₀ / 2)` (same-sequence upgrade and extraction).

Route (the standard one): the chord flow `Φ_t` straightens the strips to a zero-Hamiltonian equation
with the same left brane and the moved right brane; the first-derivative bounds pass to the straightened
strips (`Transfer.lean`); the base elliptic bootstrap gives smoothness, the Cauchy–Riemann equation and
all jets of the straightened limit (`HomogeneousStripClosedLimit.lean`, `Straightened.lean`); the forward
flow returns the jets (`TimeMap.lean`) and turns the Cauchy–Riemann equation into the Floer equation of
`A` (`chordFlowRawEnd_derivatives`); closedness of the branes gives the boundary conditions.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.EquationPassage

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ × ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [CompactSpace M] in
/-- The real-coordinate derivative of a complex-source map. -/
theorem mfderiv_realRead {v : ℂ → M} {z : ℝ × ℝ}
    (hv : MDifferentiableAt Iℂ I v (Complex.equivRealProdCLM.symm z)) (a : ℝ × ℝ) :
    mfderiv IR I (realRead v) z a =
      mfderiv Iℂ I v (Complex.equivRealProdCLM.symm z) (Complex.equivRealProdCLM.symm a) := by
  have he : MDifferentiableAt IR Iℂ Complex.equivRealProdCLM.symm z :=
    (Complex.equivRealProdCLM.symm.contDiff.contMDiff :
      ContMDiff IR Iℂ ∞ Complex.equivRealProdCLM.symm).mdifferentiableAt (by simp)
  change mfderiv IR I (v ∘ Complex.equivRealProdCLM.symm) z a = _
  rw [mfderiv_comp z hv he, mfderiv_eq_fderiv, Complex.equivRealProdCLM.symm.fderiv]
  rfl

/-- The straightened strip is the original strip pulled back by the chord flow. -/
theorem straightened_complexMap_eq (hω : form.IsSymplectic) {A : StripData form} {L₀ L₁ : Set M}
    {x y : HamiltonianChord A L₀ L₁} (u : Strip A x y) {z : ℂ} (hz : z ∈ complexStrip) :
    (chordFlowStraightenedStrip hω u).complexMap z = chordFlow A z.im 0 (u.complexMap z) := by
  rw [← chordFlowStraightenedStrip_complexMap_recover hω u hz,
    chordFlow_trans A hω.isNondegenerate, chordFlow_self]

/-- **The Floer equation of the limit.** If the straightened limit `v'` is smooth on the window and
satisfies the Cauchy–Riemann equation of the straightened datum, the map `v = Φ_{0→t} ∘ v'` satisfies
the actual Floer equation of `A` at every interior point of the window. -/
theorem floerEquationAt_of_straightened (hω : form.IsSymplectic) {A : StripData form}
    (Z : Finset ℂ) {v' : ℂ → M} (hv' : ContMDiffOn Iℂ I ∞ v' (complexStrip \ ↑Z))
    (hCR : ∀ z ∈ complexStrip \ ↑Z,
      mfderivWithin Iℂ I v' (complexStrip \ ↑Z) z Complex.I =
        (chordFlowStraightenedData A hω).complexStructure.freezeSmooth z.im (v' z)
          (mfderivWithin Iℂ I v' (complexStrip \ ↑Z) z (1 : ℂ)))
    {v : ℂ → M} (hvv : ∀ z ∈ complexStrip \ ↑Z, v z = chordFlow A 0 z.im (v' z)) :
    ∀ z ∈ Floer.openStrip, Complex.equivRealProdCLM.symm z ∉ (↑Z : Set ℂ) →
      FloerEquationAt A v z := by
  intro z hz hzZ
  set L := Complex.equivRealProdCLM
  set S := complexStrip \ (↑Z : Set ℂ)
  set Ω : Set ℂ := {w | w.im ∈ Ioo (0 : ℝ) 1} \ (↑Z : Set ℂ)
  have hΩ : IsOpen Ω := (isOpen_Ioo.preimage continuous_im).sdiff Z.finite_toSet.isClosed
  have hΩS : Ω ⊆ S := fun _ h ↦ ⟨Ioo_subset_Icc_self h.1, h.2⟩
  have hLc : Continuous L.symm := L.symm.continuous
  set Q : Set (ℝ × ℝ) := L.symm ⁻¹' Ω
  have hQ : IsOpen Q := hΩ.preimage hLc
  have hzQ : z ∈ Q := ⟨hz, hzZ⟩
  set G' := realRead v'
  set G := realRead v
  have hv'at (q : ℝ × ℝ) (hq : q ∈ Q) : ContMDiffAt Iℂ I ∞ v' (L.symm q) :=
    (hv'.mono hΩS).contMDiffAt (hΩ.mem_nhds hq)
  have hLsm : ContMDiff IR Iℂ ∞ L.symm := L.symm.contDiff.contMDiff
  have hG'at : ContMDiffAt IR I ∞ G' z := (hv'at z hzQ).comp z hLsm.contMDiffAt
  have hGQ (q : ℝ × ℝ) (hq : q ∈ Q) : G q = chordFlow A 0 q.2 (G' q) :=
    hvv (L.symm q) (hΩS hq)
  have ht : ContMDiff IR 𝓘(ℝ, ℝ) ∞ (Prod.snd : ℝ × ℝ → ℝ) := contDiff_snd.contMDiff
  have hflow : ContMDiffAt IR I ∞ (fun q : ℝ × ℝ ↦ chordFlow A 0 q.2 (G' q)) z :=
    (chordFlow_contMDiff A hω.isNondegenerate).contMDiffAt.comp z
      (((contMDiff_const (c := (0 : ℝ))).prodMk ht).contMDiffAt.prodMk hG'at)
  have hGev : G =ᶠ[𝓝 z] fun q : ℝ × ℝ ↦ chordFlow A 0 q.2 (G' q) :=
    eventually_of_mem (hQ.mem_nhds hzQ) hGQ
  have hGat : ContMDiffAt IR I ∞ G z := hflow.congr_of_eventuallyEq hGev
  have hRaw : chordFlowRawEnd A G =ᶠ[𝓝 z] G' := by
    filter_upwards [hQ.mem_nhds hzQ] with q hq
    rw [chordFlowRawEnd, hGQ q hq, chordFlow_trans A hω.isNondegenerate, chordFlow_self]
  have hMf : mfderiv IR I (chordFlowRawEnd A G) z = mfderiv IR I G' z := hRaw.mfderiv_eq
  have hRawz : chordFlowRawEnd A G z = G' z := hRaw.self_of_nhds
  set w := L.symm z
  have hwΩ : w ∈ Ω := hzQ
  have hVder : mfderiv IR I G' z (0, 1) =
      (chordFlowStraightenedData A hω).complexStructure.tangentEndomorphism (z.2, G' z)
        (mfderiv IR I G' z (1, 0)) := by
    have h := hCR w (hΩS hwΩ)
    rw [mfderivWithin_of_mem_nhds (mem_of_superset (hΩ.mem_nhds hwΩ) hΩS)] at h
    change _ = ((chordFlowStraightenedData A hω).complexStructure.freezeSmooth w.im).toEndomorphism
      _ _ at h
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply] at h
    have hd := (hv'at z hzQ).mdifferentiableAt (by simp)
    rw [mfderiv_realRead hd, mfderiv_realRead hd]
    exact h
  obtain ⟨h₁, h₂⟩ := chordFlowRawEnd_derivatives A hω.isNondegenerate hGat
  rw [hMf, hRawz] at h₁ h₂
  let ee := chordFlowTangentTransport A hω.isNondegenerate (G' z) z.2
  change (ee (mfderiv IR I G' z (1, 0)) : E) = mfderiv IR I G z (1, 0) at h₁
  have h₂' : (ee (mfderiv IR I G' z (0, 1)) : E) =
      (mfderiv IR I G z (0, 1) : E) -
        form.hamiltonianVectorField (fun q ↦ A.hamiltonian (z.2, q)) (G z) := h₂
  have hJ := hVder
  change _ = (chordFlowPulledFamily A hω.isNondegenerate).tangentEndomorphism _ _ at hJ
  rw [chordFlowPulledFamily_apply] at hJ
  change mfderiv IR I G' z (0, 1) = ee.symm (A.complexStructure.tangentEndomorphism
    (z.2, chordFlow A 0 z.2 (G' z)) (ee (mfderiv IR I G' z (1, 0)))) at hJ
  unfold FloerEquationAt
  rw [← h₂', hJ, ee.apply_symm_apply, ← hGQ z hzQ,
    A.complexStructure.tangentEndomorphism_apply_apply]
  let dOld : E := ee (mfderiv IR I G' z (1, 0))
  let dNew : E := mfderiv IR I G z (1, 0)
  have hread : dOld = dNew := h₁
  change dNew + -dOld = (0 : E)
  rw [hread, add_neg_cancel]

variable {W F₀ H₀ N₀ F₁ H₁ N₁ : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]
  {L₀ L₁ : Set M}

/-- **Equation passage on the same sequence.** Locally uniform convergence on the window and compact
first-derivative bounds make the limit a principal limit of the same strips. -/
theorem principalLimit_of_tendsto (hω : form.IsSymplectic) {e : M → W} (he : Isometry e)
    (he' : IsImmersion I 𝓘(ℝ, W) ∞ e) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    {A : StripData form} {x y : HamiltonianChord A L₀ L₁} (w : ℕ → Strip A x y) (Z : Finset ℂ)
    (hgrad : ∀ K, IsCompact K → K ⊆ complexStrip \ (↑Z : Set ℂ) → ∃ B, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (e ∘ (w n).complexMap) complexStrip z‖ ≤ B)
    {v : ℂ → M}
    (hval : TendstoLocallyUniformlyOn (fun n ↦ (w n).complexMap) v atTop
      (complexStrip \ (↑Z : Set ℂ))) :
    PrincipalLimit A L₀ L₁ w Z v := by
  set S := complexStrip \ (↑Z : Set ℂ)
  have hv : ContinuousOn v S := hval.continuousOn
    (Frequently.of_forall fun n ↦ (w n).complexMap_smooth.continuousOn.mono sdiff_subset)
  -- the two time maps
  have hflow := chordFlow_contMDiff A hω.isNondegenerate
  have hΨ' : ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M ↦ chordFlow A p.1 0 p.2) :=
    hflow.comp ((contMDiff_fst.prodMk (contMDiff_const (c := (0 : ℝ)))).prodMk contMDiff_snd)
  have hΨ : ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M ↦ chordFlow A 0 p.1 p.2) :=
    hflow.comp (((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_fst).prodMk contMDiff_snd)
  -- the straightened sequence and limit
  set w' := fun n ↦ chordFlowStraightenedStrip hω (w n)
  set v' : ℂ → M := fun z ↦ chordFlow A z.im 0 (v z)
  have hw'eq (n : ℕ) : EqOn (w' n).complexMap (fun z ↦ chordFlow A z.im 0 ((w n).complexMap z))
      complexStrip := fun z hz ↦ straightened_complexMap_eq hω (w n) hz
  have hv' : ContinuousOn v' S :=
    hΨ'.continuous.comp_continuousOn (continuous_im.continuousOn.prodMk hv)
  have hval' : TendstoLocallyUniformlyOn (fun n ↦ (w' n).complexMap) v' atTop S := by
    let C := Icc (0 : ℝ) 1 ×ˢ (univ : Set M)
    have hC : IsCompact C := isCompact_Icc.prod isCompact_univ
    have him : TendstoLocallyUniformlyOn (fun (_ : ℕ) z ↦ z.im) Complex.im atTop S := by
      apply Metric.tendstoLocallyUniformlyOn_iff.2
      intro ε hε _ _
      exact ⟨univ, univ_mem, Eventually.of_forall fun _ _ _ ↦ by simpa using hε⟩
    refine ((hC.uniformContinuousOn_of_continuous hΨ'.continuous.continuousOn).comp_tendstoLocallyUniformlyOn
      (him.prodMk hval) (show MapsTo (fun z ↦ (z.im, v z)) S C from fun z hz ↦ ⟨hz.1, mem_univ _⟩)
      (Eventually.of_forall fun n z hz ↦ ⟨hz.1, mem_univ _⟩)).congr ?_
    intro n z hz
    exact (hw'eq n hz.1).symm
  have hgrad' := compact_gradient_bound_transfer he'.contMDiff
    (fun y ↦ he'.mfderiv_injective (by simp) y) hΨ' (fun n ↦ (w n).complexMap_smooth)
    (fun n ↦ (w' n).complexMap_smooth) hw'eq Z hv hval hgrad
  -- the moved right brane
  have hj₁' := chordFlowReverse_lagrangianEmbedding A hω hj₁ 1
  have hL₁' : chordFlow A 0 1 ⁻¹' L₁ = range (chordFlow A 1 0 ∘ j₁) := by
    rw [hL₁, chordFlowReverse_range A hω j₁]
  obtain ⟨hsm', hCR', -⟩ := homogeneousStrip_limit_closed_smooth he he' hω.isNondegenerate hj₀ hj₁'
    hL₀ hL₁' w' (fun _ _ ↦ rfl) Z hv' hval' hgrad'
  have hjets' := homogeneous_jets_off he he' hω.isNondegenerate hj₀ hj₁' hL₀ hL₁' w'
    (fun _ _ ↦ rfl) Z v' hv' hval' hgrad'
  -- back to the original limit
  have hvv : ∀ z ∈ S, v z = chordFlow A 0 z.im (v' z) := fun z _ ↦ by
    change v z = chordFlow A 0 z.im (chordFlow A z.im 0 (v z))
    rw [chordFlow_trans A hω.isNondegenerate, chordFlow_self]
  have hwrec (n : ℕ) : EqOn (w n).complexMap (fun z ↦ chordFlow A 0 z.im ((w' n).complexMap z))
      complexStrip := fun z hz ↦ (chordFlowStraightenedStrip_complexMap_recover hω (w n) hz).symm
  have hsm : ContMDiffOn Iℂ I ∞ v S := by
    have h := hΨ.comp_contMDiffOn (Complex.imCLM.contDiff.contMDiff.contMDiffOn.prodMk hsm')
    exact h.congr hvv
  have hcl₀ : IsClosed L₀ := hL₀ ▸ (isCompact_range hj₀.isEmbedding.continuous).isClosed
  have hcl₁ : IsClosed L₁ := hL₁ ▸ (isCompact_range hj₁.isEmbedding.continuous).isClosed
  refine ⟨hval, hsm, floerEquationAt_of_straightened hω Z hsm' hCR' hvv,
    limit_mem_lower hcl₀ hval, limit_mem_upper hcl₁ hval, fun p k ↦ ?_⟩
  have hT := jets_comp_timeMap hΨ (fun n ↦ (w' n).complexMap_smooth) Z hsm' hval' hjets' p k
  have hset : S ∩ (fun z ↦ chordFlow A 0 z.im (v' z)) ⁻¹' (extChartAt I p).source =
      S ∩ v ⁻¹' (extChartAt I p).source := by
    ext z
    constructor
    · rintro ⟨hzS, hz⟩
      exact ⟨hzS, by simpa only [mem_preimage, hvv z hzS] using hz⟩
    · rintro ⟨hzS, hz⟩
      exact ⟨hzS, by simpa only [mem_preimage, ← hvv z hzS] using hz⟩
  rw [hset] at hT
  refine (hT.congr fun n z hz ↦ ?_).congr_right fun z hz ↦ ?_
  · exact (iteratedFDerivWithin_congr (fun q hq ↦ congrArg (extChartAt I p) (hwrec n hq))
      hz.1.1 k).symm
  · have hZo : IsOpen (↑Z : Set ℂ)ᶜ := Z.finite_toSet.isClosed.isOpen_compl
    rw [← iteratedFDerivWithin_inter_open hZo hz.1.2,
      ← iteratedFDerivWithin_inter_open hZo hz.1.2 (f := extChartAt I p ∘ v)]
    exact iteratedFDerivWithin_congr (fun q hq ↦ congrArg (extChartAt I p) (hvv q hq).symm)
      hz.1 k

/-- **Equation passage for one strip datum.** With the small-energy estimate of threshold `δ₀`, on
every window without concentration at level `δ₀ / 2` the same-sequence upgrade and the extraction
hold. -/
theorem equationPassageAt_of_smallEnergy (hω : form.IsSymplectic) {e : M → W} (he : Isometry e)
    (he' : IsImmersion I 𝓘(ℝ, W) ∞ e) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁) {A : StripData form} {δ₀ C : ℝ}
    (hδ₀ : 0 < δ₀) (hC : 0 ≤ C) (hsmall : SmallEnergyGradient A L₀ L₁ e δ₀ C) :
    EquationPassageAt A L₀ L₁ (δ₀ / 2) := by
  intro x y w Z hwin
  have hgrad := compact_gradient_bound he'.contMDiff hsmall hC hδ₀ w Z hwin
  refine ⟨fun v hval ↦ principalLimit_of_tendsto hω he he' hj₀ hj₁ hL₀ hL₁ w Z hgrad hval, ?_⟩
  obtain ⟨σ, v, hσ, -, hlim⟩ := exists_subseq_tendstoLocallyUniformlyOn he he'.contMDiff w Z hgrad
  exact ⟨σ, v, hσ, principalLimit_of_tendsto hω he he' hj₀ hj₁ hL₀ hL₁ (w ∘ σ) Z
    (fun K hK hKS ↦ (hgrad K hK hKS).imp fun B hB n ↦ hB (σ n)) hlim⟩

end JainFirst.Unconditional.EquationPassage
