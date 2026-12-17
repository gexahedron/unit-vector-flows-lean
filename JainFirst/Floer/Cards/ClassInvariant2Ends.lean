module

public import JainFirst.Floer.Cards.ClassInvariantEnds
import all JainFirst.Floer.Cards.ClassInvariantEnds
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Properness of closed strip-like end charts

Uniform convergence to the removed puncture makes a closed end chart proper as a map to the
punctured surface. Together with injectivity, this proves it is a closed embedding. In
particular its inverse on the image is continuous up to the two boundary lines. This is an
unconditional input for constructing the compressed transition germ.
-/

@[expose] public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped Topology

namespace JainFirst.Floer.StripLikeEnd

variable {n : ℕ} {d : PolygonDomain n} {i : Fin (n + 1)}

/-- A closed strip chart, with its actual punctured surface as codomain. -/
def surfaceMap (a : StripLikeEnd d i) :
    C(endHalfStrip (decide (i = 0)), d.surface) :=
  ⟨fun z ↦ ⟨a.toFun z, a.mapsTo_surface z.property⟩,
    (continuousOn_iff_continuous_domRestrict.mp a.smooth.continuousOn).subtype_mk _⟩

private theorem isClosed_halfStrip (out : Bool) : IsClosed (endHalfStrip out) := by
  cases out with
  | false => exact isClosed_Ici.prod isClosed_Icc
  | true => exact isClosed_Iic.prod isClosed_Icc

/-- A strip-like end is proper as a map to the punctured surface, including its boundary
lines. The proof uses only the stated uniform puncture limit and smoothness. -/
theorem isProperMap_surfaceMap (a : StripLikeEnd d i) : IsProperMap a.surfaceMap := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨a.surfaceMap.continuous, fun K hK ↦ ?_⟩
  have hKC := hK.image (continuous_subtype_val : Continuous (Subtype.val : d.surface → ℂ))
  have hp : d.puncture i ∉ (Subtype.val : d.surface → ℂ) '' K := by
    rintro ⟨z, _, hz⟩
    exact z.property.2 ⟨i, hz.symm⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hKC.isClosed.isOpen_compl.mem_nhds hp)
  have hfar : ∀ᶠ s in endFilter (decide (i = 0)), ∀ t ∈ Icc (0 : ℝ) 1,
      a.toFun (s, t) ∉ (Subtype.val : d.surface → ℂ) '' K := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp a.tendsTo_puncture ε hε]
      with s hs t ht
    apply hball
    exact mem_ball.mpr (by simpa only [dist_comm] using hs t ht)
  have hclosed : IsClosed (a.surfaceMap ⁻¹' K) := hK.isClosed.preimage a.surfaceMap.continuous
  by_cases hi : i = 0
  · have hfar' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
        a.toFun (s, t) ∉ (Subtype.val : d.surface → ℂ) '' K := by
      simpa only [endFilter, hi, decide_true, ↓reduceIte] using hfar
    obtain ⟨R, hR⟩ := eventually_atBot.mp hfar'
    have hc : IsCompact ((Subtype.val : endHalfStrip (decide (i = 0)) → ℝ × ℝ) ⁻¹'
        (Icc R 0 ×ˢ Icc (0 : ℝ) 1)) :=
      (isClosed_halfStrip _).isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage
        (isCompact_Icc.prod isCompact_Icc)
    apply hc.of_isClosed_subset hclosed
    intro z hz
    have hnot : ¬ z.val.1 ≤ R := by
      intro hle
      exact hR z.val.1 hle z.val.2 z.property.2 ⟨a.surfaceMap z, hz, rfl⟩
    have hz0 : z.val.1 ≤ 0 := by simpa only [endHalfStrip, hi, decide_true, ↓reduceIte]
      using z.property.1
    exact ⟨⟨(not_le.mp hnot).le, hz0⟩, z.property.2⟩
  · have hfar' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
        a.toFun (s, t) ∉ (Subtype.val : d.surface → ℂ) '' K := by
      simpa only [endFilter, hi, decide_false, Bool.false_eq_true, ↓reduceIte] using hfar
    obtain ⟨R, hR⟩ := eventually_atTop.mp hfar'
    have hc : IsCompact ((Subtype.val : endHalfStrip (decide (i = 0)) → ℝ × ℝ) ⁻¹'
        (Icc 0 R ×ˢ Icc (0 : ℝ) 1)) :=
      (isClosed_halfStrip _).isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage
        (isCompact_Icc.prod isCompact_Icc)
    apply hc.of_isClosed_subset hclosed
    intro z hz
    have hnot : ¬ R ≤ z.val.1 := by
      intro hle
      exact hR z.val.1 hle z.val.2 z.property.2 ⟨a.surfaceMap z, hz, rfl⟩
    have hz0 : 0 ≤ z.val.1 := by simpa only [endHalfStrip, hi, decide_false,
      Bool.false_eq_true, ↓reduceIte] using z.property.1
    exact ⟨⟨hz0, (not_le.mp hnot).le⟩, z.property.2⟩

/-- The closed end chart is a closed embedding into the punctured surface. -/
theorem isClosedEmbedding_surfaceMap (a : StripLikeEnd d i) :
    IsClosedEmbedding a.surfaceMap := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap a.surfaceMap.continuous
  · intro z w h
    exact Subtype.ext (a.inj z.property w.property (congrArg Subtype.val h))
  · exact a.isProperMap_surfaceMap.isClosedMap

/-- The closed end chart is an embedding when read as a complex-valued map. -/
theorem isEmbedding_restrict_toFun (a : StripLikeEnd d i) :
    IsEmbedding (fun z : endHalfStrip (decide (i = 0)) ↦ a.toFun z) :=
  IsEmbedding.subtypeVal.comp a.isClosedEmbedding_surfaceMap.isEmbedding

/-- The actual set-theoretic inverse of a closed end chart is continuous on its image,
including both boundary lines. -/
theorem continuousOn_invFunOn_toFun (a : StripLikeEnd d i) :
    ContinuousOn (invFunOn a.toFun (endHalfStrip (decide (i = 0))))
      (a.toFun '' endHalfStrip (decide (i = 0))) := by
  let U := endHalfStrip (decide (i = 0))
  let g : U → ℂ := fun z ↦ a.toFun z
  let e := a.isEmbedding_restrict_toFun.toHomeomorph
  have hrange : range g = a.toFun '' U := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z.val, z.property, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  change ContinuousOn (invFunOn a.toFun U) (a.toFun '' U)
  rw [← hrange, continuousOn_iff_continuous_domRestrict]
  have heq : (fun y : range g ↦ invFunOn a.toFun U y.val) =
      fun y : range g ↦ (e.symm y).val := by
    funext y
    have hy : y.val ∈ a.toFun '' U := hrange ▸ y.property
    have he : a.toFun (e.symm y).val = y.val :=
      congrArg Subtype.val (e.apply_symm_apply y)
    exact a.inj (invFunOn_mem hy) (e.symm y).property ((invFunOn_eq hy).trans he.symm)
  change Continuous (fun y : range g ↦ invFunOn a.toFun U y.val)
  rw [heq]
  exact continuous_subtype_val.comp e.symm.continuous

/-- The closed change of end coordinates is continuous throughout its actual overlap. -/
theorem continuousOn_closedTransition {e : PolygonDomain n} (a : StripLikeEnd d i)
    (b : StripLikeEnd e i) (f : DiscAutomorphism) :
    ContinuousOn (a.closedTransition b f)
      (endHalfStrip (decide (i = 0)) ∩ (f.toFun ∘ a.toFun) ⁻¹'
        (b.toFun '' endHalfStrip (decide (i = 0)))) := by
  have hc : ContinuousOn (f.toFun ∘ a.toFun) (endHalfStrip (decide (i = 0))) :=
    f.continuous.comp a.smooth.continuousOn (fun _ hz ↦ (a.mapsTo_surface hz).1)
  exact b.continuousOn_invFunOn_toFun.comp (hc.mono inter_subset_left) fun _ hz ↦ hz.2

/-- On the overlap of closed end charts the coordinate transition is injective. -/
theorem injOn_closedTransition {e : PolygonDomain n} (a : StripLikeEnd d i)
    (b : StripLikeEnd e i) (f : DiscAutomorphism) :
    InjOn (a.closedTransition b f)
      (endHalfStrip (decide (i = 0)) ∩ (f.toFun ∘ a.toFun) ⁻¹'
        (b.toFun '' endHalfStrip (decide (i = 0)))) := by
  intro z hz w hw h
  have hz' := invFunOn_eq hz.2
  have hw' := invFunOn_eq hw.2
  have he : f.toFun (a.toFun z) = f.toFun (a.toFun w) :=
    hz'.symm.trans ((congrArg b.toFun h).trans hw')
  have hinv := congrArg f.invFun he
  rw [f.inverse.1 (a.mapsTo_surface hz.1).1,
    f.inverse.1 (a.mapsTo_surface hw.1).1] at hinv
  exact a.inj hz.1 hw.1 hinv

end JainFirst.Floer.StripLikeEnd
