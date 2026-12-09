module

public import JainFirst.NativeInterface.V2.NormalizedActualUnaryStripConversion
public import JainFirst.NativeInterface.V2.UnaryConfigurationStripConversion
public import JainFirst.PaperFaithful.Pearl.NormalizedUnarySelfCaps
import all JainFirst.PaperFaithful.Pearl.SelfChordCapBookkeeping
import all JainFirst.Floer.GeometricCounts

/-! The constructed unary strip gives the original capped class and weight. -/

public noncomputable section

open AlgebraicTopology CategoryTheory Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer UnaryStrip SplitProduct

set_option backward.isDefEq.respectTransparency false

variable {E H M O k : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} [Field k]
  (D : Geometry (form := form) L) (a : O)
  (caps : ∀ g : D.Generators a a,
    SelfChordReferenceCap (L a) g.val g.property.1 g.property.2.1)
  {input output : D.Generators a a} (d : PolygonDomain 1)
  (u : FilledPolygon (I := I)
    (explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData a a) d))
    (L ∘ ![a, a]) (unaryEndPaths input output))
  (w : PolygonClass (TopCat.of M) L →+ Additive kˣ)

/-- For the actual unary map, the constructed physical strip preserves
energy and yields its canonical capped class and exact original weight.
No polygon-to-strip class equality is an input to this theorem. -/
theorem exists_normalizedActualUnarySelfWeight :
    ∃ v : Strip input output,
      v.map = u.map.comp (expandedUnaryStripSlice d) ∧
      v.energy = u.solution.energy ∧
      PolygonClass.disc (X := TopCat.of M) L a
        (selfStripCappedClass (D.pairData a a) (L a) caps v) =
        closeSelfChordClass L a (caps output) (caps input)
          (u.normalizedPolygonClassWithLabels L ![a, a]) ∧
      (w (u.normalizedPolygonClassWithLabels L ![a, a])).toMul =
        (w (PolygonClass.disc (X := TopCat.of M) L a
          (selfStripCappedClass (D.pairData a a) (L a) caps v))).toMul *
          (w ((caps input).polygonClass L a)).toMul *
            (w ((caps output).polygonClass L a)).toMul⁻¹ := by
  obtain ⟨v, hmap, henergy, hclass, _⟩ := exists_normalizedActualUnaryStrip D a a d u
  refine ⟨v, hmap, henergy, ?_, ?_⟩
  · rw [hclass]
    exact disc_nativeSelfStripCappedClass D a caps v
  · rw [hclass, disc_nativeSelfStripCappedClass D a caps v]
    exact selfChord_openWeight_eq L a (caps output) (caps input) w
      (stripClassWithLabels D a a v)

section SelectedGeometry

variable [FiniteDimensional ℝ E]
  (pair : O → O → StripData form) (J : SmoothAlmostComplexStructure I M)
  (hJ : form.Compatible J)
  (degree : ∀ a b, HamiltonianChord (pair a b) (L a) (L b) → ZMod 2)
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  (η : ℕ → A → ℂ → M → ℂ →L[ℝ] ℝ)
  (hη : ∀ r v, ContMDiff (𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
    (fun p : A × ℂ × M ↦ η r p.1 p.2.1 p.2.2 v))
  (parameter : A) {O' : Type} (f : O' → O) (a' : O')

local notation "Selected" => Floer.V2.pullbackGeometry
  (blockSeedParameterGeometry η hη (blockFloerGeometry pair J hJ degree) parameter) f

/-- The exact native configuration class of the selected seeded geometry
has the original capped strip weight. The selected unary data and the
polygon-to-strip class equality are proved, not supplied as hypotheses. -/
theorem exists_seededBlockUnarySelfWeight
    (capsSeed : ∀ g : (Selected).Generators a' a',
      SelfChordReferenceCap (L (f a')) g.val g.property.1 g.property.2.1)
    {x y : (Selected).Generators a' a'}
    (config : (Selected).Configurations ![a', a'] (unaryInputs (Selected) a' a' x) y)
    (weight : PolygonClass (TopCat.of M) (L ∘ f) →+ Additive kˣ) :
    ∃ v : {v : Strip x y // v.Nonstationary},
      v.val.map = config.val.2.map.comp (expandedUnaryStripSlice config.val.1) ∧
      v.val.energy = config.val.2.solution.energy ∧
      PolygonClass.disc (X := TopCat.of M) (L ∘ f) a'
        (selfStripCappedClass ((Selected).pairData a' a') (L (f a')) capsSeed v.val) =
        closeSelfChordClass (L ∘ f) a' (capsSeed y) (capsSeed x)
          ((Selected).configurationClass ![a', a'] (unaryInputs (Selected) a' a' x) y config) ∧
      (weight ((Selected).configurationClass ![a', a']
        (unaryInputs (Selected) a' a' x) y config)).toMul =
        (weight (PolygonClass.disc (X := TopCat.of M) (L ∘ f) a'
          (selfStripCappedClass ((Selected).pairData a' a') (L (f a')) capsSeed v.val))).toMul *
          (weight ((capsSeed x).polygonClass (L ∘ f) a')).toMul *
            (weight ((capsSeed y).polygonClass (L ∘ f) a')).toMul⁻¹ := by
  obtain ⟨v, hmap, henergy, hclass, _⟩ :=
    exists_seededBlockUnaryConfiguration_strip pair J hJ degree η hη parameter f a' a' config
  have hc : (Selected).configurationClass ![a', a']
      (unaryInputs (Selected) a' a' x) y config = stripClassWithLabels (Selected) a' a' v.val :=
    hclass
  refine ⟨v, hmap, henergy, ?_, ?_⟩
  · rw [hc]
    exact disc_nativeSelfStripCappedClass (Selected) a' capsSeed v.val
  · have hcap : PolygonClass.disc (X := TopCat.of M) (L ∘ f) a'
        (selfStripCappedClass ((Selected).pairData a' a') (L (f a')) capsSeed v.val) =
        closeSelfChordClass (L ∘ f) a' (capsSeed y) (capsSeed x)
          (stripClassWithLabels (Selected) a' a' v.val) :=
      disc_nativeSelfStripCappedClass (Selected) a' capsSeed v.val
    have hweight := selfChord_openWeight_eq (L ∘ f) a' (capsSeed y) (capsSeed x) weight
      (stripClassWithLabels (Selected) a' a' v.val)
    have hcapWeight := congrArg (fun B : PolygonClass (TopCat.of M) (L ∘ f) ↦
      (weight B).toMul * (weight ((capsSeed x).polygonClass (L ∘ f) a')).toMul *
        (weight ((capsSeed y).polygonClass (L ∘ f) a')).toMul⁻¹) hcap.symm
    exact (congrArg (fun B : PolygonClass (TopCat.of M) (L ∘ f) ↦ (weight B).toMul) hc).trans
      (hweight.trans hcapWeight)

end SelectedGeometry

end JainFirst.NativeInterface.V2
