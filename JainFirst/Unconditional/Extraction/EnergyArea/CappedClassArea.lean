module

public import JainFirst.Unconditional.Extraction.EnergyArea.CappedClassPrisms
public import JainFirst.Unconditional.Extraction.EnergyArea.AreaFamily
import all JainFirst.Unconditional.Extraction.EnergyArea.AreaFamily
import all JainFirst.Floer.StripClassCore
import all JainFirst.StripRelativeClassSquare

/-!
# The cap correction has zero area

The four triangles of the cap time prism are smooth real-valued simplices
when the time schedule has a smooth extension. Applying the chord to them
pulls the two-form back to a one-dimensional model.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Convexity Filter HomologicalComplex Set TauCeti
open scoped BigOperators ContDiff Manifold Simplicial Topology
open JainFirst.Floer

namespace JainFirst.Unconditional.Extraction.EnergyArea

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of X)) Zₘ
local notation "Cₘ" I:max X:max =>
  SSet.chainComplex (smoothSingularSubcomplex I X : SSet) Zₘ
local notation "𝔐" f:max => SSet.chainComplexMap (TopCat.toSSet.map f) Zₘ
local notation "CI" => ChordInterval
local notation "Iℝ" => 𝓘(ℝ)
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
private abbrev intervalIncl : C(CI, ℝ) := ContinuousMap.subtypeVal (Icc (0 : ℝ) 1)

private def smoothRealGenerator (σ : SmoothSimplex Iℝ ℝ 2) : (Cₘ Iℝ ℝ).X 2 :=
  ((smoothSingularSubcomplex Iℝ ℝ : SSet).ιChainComplex (R := Zₘ) σ).hom 1

private theorem incl_smoothRealGenerator (σ : SmoothSimplex Iℝ ℝ 2)
    (a : C(StdSimplex ℝ (Fin 3), ℝ))
    (h : ∀ q : fullSimplex 2, σ.toContinuousMap q = a (fullSimplexEquivStdSimplex 2 q)) :
    (PolygonClass.smoothChainInclusion (N := ℝ) Iℝ).f 2 (smoothRealGenerator σ) = simplexChain a := by
  have hv : σ.val = ((TopCat.of ℝ).toSSetObjEquiv (Opposite.op ⦋2⦌)).symm a := by
    apply ((TopCat.of ℝ).toSSetObjEquiv (Opposite.op ⦋2⦌)).injective
    rw [Equiv.apply_symm_apply]
    apply ContinuousMap.ext
    intro w
    simpa only [SmoothSimplex.toContinuousMap_apply, Homeomorph.apply_symm_apply] using
      h ((fullSimplexEquivStdSimplex 2).symm w)
  rw [PolygonClass.smoothChainInclusion, smoothRealGenerator, Floer.simplexChain,
    ← ModuleCat.comp_apply, SSet.ι_chainComplexMap_f]
  change ((TopCat.toSSet.obj (TopCat.of ℝ)).ιChainComplex (R := Zₘ) σ.val).hom 1 = _
  rw [hv]

private theorem exists_smoothTimeTriangle (ρ : C(CI, CI))
    (r : ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U) (hsub : Icc (0 : ℝ) 1 ⊆ U)
    (hr : ContDiffOn ℝ ∞ r U) (hρ : ∀ t : CI, r t = (ρ t : ℝ))
    (T : C(StdSimplex ℝ (Fin 3), CI × CI)) (a b : E₂ → ℝ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (haT : ∀ q : fullSimplex 2, (T (fullSimplexEquivStdSimplex 2 q)).1.val = a q)
    (hbT : ∀ q : fullSimplex 2, (T (fullSimplexEquivStdSimplex 2 q)).2.val = b q) :
    ∃ c : (Cₘ Iℝ ℝ).X 2,
      (PolygonClass.smoothChainInclusion (N := ℝ) Iℝ).f 2 c =
        simplexChain (intervalIncl.comp ((capTimeHomotopy ρ).comp T)) := by
  let W := b ⁻¹' U
  have hW : IsOpen W := hU.preimage hb.continuous
  have hN : W ∈ 𝓝ˢ (fullSimplex 2) := by
    rw [mem_nhdsSet_iff_forall]
    intro q hq
    apply hW.mem_nhds
    change b q ∈ U
    rw [← hbT ⟨q,hq⟩]
    exact hsub (T (fullSimplexEquivStdSimplex 2 ⟨q,hq⟩)).2.property
  have hc : ContDiffOn ℝ ∞ (r ∘ b) W := hr.comp hb.contDiffOn fun _ hp ↦ hp
  have hF : ContDiffOn ℝ ∞ (fun q ↦ (1 - a q) * b q + a q * r (b q)) W :=
    ((contDiffOn_const.sub ha.contDiffOn).mul hb.contDiffOn).add (ha.contDiffOn.mul hc)
  let σ : SmoothSimplex Iℝ ℝ 2 := SmoothSimplex.ofContMDiffOn hF.contMDiffOn hN
  refine ⟨smoothRealGenerator σ, incl_smoothRealGenerator σ _ (fun q ↦ ?_)⟩
  rw [show σ.toContinuousMap q = (1 - a q) * b q + a q * r (b q) from
    SmoothSimplex.toContinuousMap_ofContMDiffOn_apply _ _ _]
  change _ = (capTimeHomotopy ρ (T (fullSimplexEquivStdSimplex 2 q)) : ℝ)
  rw [capTimeHomotopy_coe, ← haT q, ← hbT q, hρ]

private theorem exists_smoothTimeTriangles (ρ : C(CI, CI))
    (r : ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U) (hsub : Icc (0 : ℝ) 1 ⊆ U)
    (hr : ContDiffOn ℝ ∞ r U) (hρ : ∀ t : CI, r t = (ρ t : ℝ)) :
    ∃ cₗ cᵤ : (Cₘ Iℝ ℝ).X 2,
      ((PolygonClass.smoothChainInclusion (N := ℝ) Iℝ).f 2 cₗ =
        simplexChain (intervalIncl.comp ((capTimeHomotopy ρ).comp lowerTriangle))) ∧
      ((PolygonClass.smoothChainInclusion (N := ℝ) Iℝ).f 2 cᵤ =
        simplexChain (intervalIncl.comp ((capTimeHomotopy ρ).comp upperTriangle))) := by
  let a : E₂ →L[ℝ] ℝ := EuclideanSpace.proj 0 + EuclideanSpace.proj 1
  let b : E₂ →L[ℝ] ℝ := EuclideanSpace.proj 1
  have ha : ContDiff ℝ ∞ a := a.contDiff
  have hb : ContDiff ℝ ∞ b := b.contDiff
  have haT (q : fullSimplex 2) : 1 - (fullSimplexEquivStdSimplex 2 q).weights 0 = a q := by
    rw [fullSimplexEquivStdSimplex_weights_zero, Fin.sum_univ_two, sub_sub_cancel]
    rfl
  have hbT (q : fullSimplex 2) : (fullSimplexEquivStdSimplex 2 q).weights 2 = b q :=
    fullSimplexEquivStdSimplex_weights_succ q (1 : Fin 2)
  obtain ⟨l, hl⟩ := exists_smoothTimeTriangle ρ r U hU hsub hr hρ lowerTriangle a b
    ha hb haT hbT
  obtain ⟨v, hv⟩ := exists_smoothTimeTriangle ρ r U hU hsub hr hρ upperTriangle b a
    hb ha hbT haT
  exact ⟨l,v,hl,hv⟩

private theorem exists_smoothCapTimeCorrectionChain (ρ : C(CI, CI))
    (r : ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U) (hsub : Icc (0 : ℝ) 1 ⊆ U)
    (hr : ContDiffOn ℝ ∞ r U) (hρ : ∀ t : CI, r t = (ρ t : ℝ)) :
    ∃ c : (Cₘ Iℝ ℝ).X 2,
      (PolygonClass.smoothChainInclusion (N := ℝ) Iℝ).f 2 c =
        (𝔐 (TopCat.ofHom intervalIncl)).f 2 (capTimeCorrectionChain ρ) := by
  obtain ⟨l,v,hl,hv⟩ := exists_smoothTimeTriangles ρ r U hU hsub hr hρ
  obtain ⟨l',v',hl',hv'⟩ := exists_smoothTimeTriangles (ContinuousMap.id CI) id univ
    isOpen_univ (subset_univ _) contDiff_id.contDiffOn (fun _ ↦ rfl)
  have he : capTimeHomotopy (ContinuousMap.id CI) = (ContinuousMap.snd : C(CI × CI, CI)) := by
    apply ContinuousMap.ext
    intro p
    apply Subtype.ext
    change (capTimeHomotopy (ContinuousMap.id CI) p : ℝ) = (p.2 : ℝ)
    rw [capTimeHomotopy_coe]
    simp only [ContinuousMap.id_apply]
    ring
  refine ⟨(l-v)-(l'-v'), ?_⟩
  simp only [map_sub, hl, hv, hl', hv', he, capTimeCorrectionChain]
  have hm (a : C(StdSimplex ℝ (Fin 3), CI)) :
      (𝔐 (TopCat.ofHom intervalIncl)).f 2 (simplexChain a) = simplexChain (intervalIncl.comp a) :=
    chainComplexMap_squareSimplexChain _ _
  rw [hm, hm, hm, hm]

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
  (A : O → Set M) (form : SmoothTwoForm I M)

private abbrev AreaOnAmbient (area : PolygonClass (TopCat.of M) A →+ ℝ) : Prop :=
  ∀ c : (Cₘ I M).X 2, area
    (PolygonClass.ofChains (X := TopCat.of M) A
      ((PolygonClass.smoothChainInclusion (N := M) I).f 2 c) 0) =
    (integrationIntCochain form.val).hom c

private theorem area_intervalChain_eq_zero (area : PolygonClass (TopCat.of M) A →+ ℝ)
    (hArea : AreaOnAmbient A form area) (γ : C(CI, M)) (g : ℝ → M) (hg : ContMDiff Iℝ I ∞ g)
    (hγ : ∀ t : CI, g t = γ t) (k : (Cₛ CI).X 2) (c : (Cₘ Iℝ ℝ).X 2)
    (hc : (PolygonClass.smoothChainInclusion (N := ℝ) Iℝ).f 2 c =
      (𝔐 (TopCat.ofHom intervalIncl)).f 2 k) :
    area (PolygonClass.ofChains (X := TopCat.of M) A ((𝔐 (TopCat.ofHom γ)).f 2 k) 0) = 0 := by
  let Γ : C(ℝ, M) := ⟨g, hg.continuous⟩
  let G := SSet.chainComplexMap (smoothSingularSubcomplexMap g hg) Zₘ
  have hΓ : TopCat.ofHom γ = TopCat.ofHom intervalIncl ≫ TopCat.ofHom Γ := TopCat.ext fun t ↦ (hγ t).symm
  have hnat : PolygonClass.smoothChainInclusion (N := ℝ) Iℝ ≫ 𝔐 (TopCat.ofHom Γ) =
      G ≫ PolygonClass.smoothChainInclusion (N := M) I := by
    simpa only [smoothSingularChainHomotopyEquiv_hom] using
      smoothSingularChainHomotopyEquiv_hom_naturality Zₘ hg
  have hchain : (𝔐 (TopCat.ofHom γ)).f 2 k =
      (PolygonClass.smoothChainInclusion (N := M) I).f 2 (G.f 2 c) := by
    rw [hΓ, Functor.map_comp, ← SSet.chainComplexMap_f_comp, ModuleCat.comp_apply, ← hc]
    rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, hnat,
      HomologicalComplex.comp_f, ModuleCat.comp_apply]
  have hform : mpullback Iℝ I g form.val = 0 := by
    have hzero : (SmoothForm.mpullback g hg) form = 0 :=
      SmoothForm.eq_zero_of_finrank_lt (by simp) _
    rw [← SmoothForm.coe_mpullback g hg form, hzero]
    rfl
  rw [hchain, hArea]
  change (integrationIntCochain form.val).hom
    ((SSet.chainComplexMap (smoothSingularSubcomplexMap g hg) Zₘ).f 2 c) = 0
  rw [← ModuleCat.comp_apply, integrationIntCochain_naturality hg, hform, integrationZero]
  rfl

/-- Smoothly rescheduling a chord has zero area. The schedule needs a smooth
extension only on an open neighbourhood of its parameter interval. -/
theorem capTimeCorrectionClass_area_eq_zero (area : PolygonClass (TopCat.of M) A →+ ℝ)
    (hArea : ∀ c : (Cₘ I M).X 2, area
      (PolygonClass.ofChains (X := TopCat.of M) A
        ((PolygonClass.smoothChainInclusion (N := M) I).f 2 c) 0) =
      (integrationIntCochain form.val).hom c)
    (γ : C(CI, M)) (g : ℝ → M) (hg : ContMDiff Iℝ I ∞ g)
    (hγ : ∀ t : CI, g t = γ t) (ρ : C(CI, CI))
    (r : ℝ → ℝ) (U : Set ℝ) (hU : IsOpen U) (hsub : Icc (0 : ℝ) 1 ⊆ U)
    (hr : ContDiffOn ℝ ∞ r U) (hρ : ∀ t : CI, r t = (ρ t : ℝ)) :
    area (capTimeCorrectionClass A γ ρ) = 0 := by
  obtain ⟨c,hc⟩ := exists_smoothCapTimeCorrectionChain ρ r U hU hsub hr hρ
  exact area_intervalChain_eq_zero A form area hArea γ g hg hγ _ c hc

private theorem map_outputReversalChain_id {Y : Type} [TopologicalSpace Y]
    (f : C(CI, Y)) :
    (𝔐 (TopCat.ofHom f)).f 2 (outputReversalChain (ContinuousMap.id CI)) =
      outputReversalChain f := by
  have hmap (a : C(StdSimplex ℝ (Fin 3), CI)) :
      (𝔐 (TopCat.ofHom f)).f 2 (simplexChain a) = simplexChain (f.comp a) :=
    chainComplexMap_squareSimplexChain _ _
  simp only [outputReversalChain, map_add, ContinuousMap.id_comp, ContinuousMap.id_apply,
    hmap, ContinuousMap.comp_const]

/-- The literal output-reversal correction has zero area when the physical
chord extends smoothly to the real line. -/
theorem outputReversalClass_area_eq_zero (area : PolygonClass (TopCat.of M) A →+ ℝ)
    (hArea : ∀ c : (Cₘ I M).X 2, area
      (PolygonClass.ofChains (X := TopCat.of M) A
        ((PolygonClass.smoothChainInclusion (N := M) I).f 2 c) 0) =
      (integrationIntCochain form.val).hom c)
    (γ : C(CI, M)) (g : ℝ → M) (hg : ContMDiff Iℝ I ∞ g)
    (hγ : ∀ t : CI, g t = γ t) :
    area (outputReversalClass A γ) = 0 := by
  let coordinate : E₂ →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hCoordinate : ContMDiff 𝓘(ℝ, E₂) Iℝ ∞ coordinate := coordinate.contDiff.contMDiff
  let σ : SmoothSimplex Iℝ ℝ 2 := SmoothSimplex.ofContMDiff hCoordinate
  have hConstant : ContMDiff 𝓘(ℝ, E₂) Iℝ ∞ (fun _ : E₂ ↦ intervalIncl 0) := contMDiff_const
  let τ : SmoothSimplex Iℝ ℝ 2 := SmoothSimplex.ofContMDiff hConstant
  have hσ := incl_smoothRealGenerator σ (intervalIncl.comp (simplexWeight (1 : Fin 3))) (by
    intro q
    rw [show σ.toContinuousMap q = coordinate q from
      SmoothSimplex.toContinuousMap_ofContMDiff_apply hCoordinate q]
    exact (fullSimplexEquivStdSimplex_weights_succ q (0 : Fin 2)).symm)
  have hτ := incl_smoothRealGenerator τ (ContinuousMap.const _ (intervalIncl 0)) (fun q ↦
    SmoothSimplex.toContinuousMap_ofContMDiff_apply hConstant q)
  have hc : (PolygonClass.smoothChainInclusion (N := ℝ) Iℝ).f 2
      (smoothRealGenerator σ + smoothRealGenerator τ) =
      (𝔐 (TopCat.ofHom intervalIncl)).f 2 (outputReversalChain (ContinuousMap.id CI)) := by
    rw [map_add, hσ, hτ, map_outputReversalChain_id, outputReversalChain]
  rw [outputReversalClass, ← map_outputReversalChain_id γ]
  exact area_intervalChain_eq_zero A form area hArea γ g hg hγ _ _ hc

end JainFirst.Unconditional.Extraction.EnergyArea
