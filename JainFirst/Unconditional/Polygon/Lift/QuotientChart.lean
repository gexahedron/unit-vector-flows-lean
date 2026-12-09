module

public import JainFirst.Unconditional.Polygon.Lift.ZeroInjective
public import JainFirst.NativeInterface.V2.Analysis
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.Floer.GeometricCounts

/-!
# Constructing the quotient chart of a polygon chart

`JainFirst.NativeInterface.V2.QuotientChartRealization D X x z f U repr chart` asks for an open
partial homeomorphism `chart` from the zero set `{b // f b = 0}` of the chart section to the
actual quotient moduli `D.Moduli X x z`, with source the zeros in `U`, given on those zeros by
the moduli point of the represented configuration, and with every moduli point of its target
represented.

* `exists_quotientChartRealization`: such a chart exists as soon as (C) the representative map
  is continuous, (I) it is injective modulo the configuration setoid, and (O) the saturation of
  the representatives of every relatively open set of zeros is open in `D.Configurations`.
  A centre zero is needed only to inhabit the zero type.
* `isOpen_saturation_of_local_coverage`: (O) follows from (O-loc) local coverage near each
  representative (every configuration close to `repr c` is equivalent to the representative of
  a zero close to `c`) and (Q) openness of the quotient map `D.Configurations → D.Moduli`.
* `moduliPoint_injective_of_transported`: (I) for transported chart data, from the slice
  property of the domain family (`Lift/Slice.lean`) and the tube injectivity.

Remaining analytic inputs for the selected geometry: (C), (O-loc), (Q); see the gate2-lift
state file.
-/

public noncomputable section

open Filter Function Set Topology TauCeti
open scoped ENNReal ContDiff Manifold

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Lift

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : Geometry (form := form) L) {n : ℕ} (X : Fin (n + 1) → O)
  (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
  (z : D.Generators (X 0) (X (Fin.last n)))

/-- The moduli point is the quotient map. -/
theorem continuous_moduliPoint : Continuous (moduliPoint D X x z) :=
  continuous_quotient_mk'

/-- Equal moduli points are related by the configuration setoid. -/
theorem moduliPoint_eq_iff (u v : D.Configurations X x z) :
    moduliPoint D X x z u = moduliPoint D X x z v ↔ (D.configurationSetoid X x z).r u v :=
  Quotient.eq

/-- Preimage of a set of moduli points under the quotient map. -/
private theorem preimage_moduliPoint_image {Y : Type*} (repr : Y → D.Configurations X x z)
    (N : Set Y) :
    moduliPoint D X x z ⁻¹' (moduliPoint D X x z '' (repr '' N)) =
      {v | ∃ b ∈ N, moduliPoint D X x z (repr b) = moduliPoint D X x z v} := by
  ext v
  simp only [mem_preimage, mem_image, mem_ofPred_eq, exists_exists_and_eq_and]

variable {B F : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ B] [NormedSpace ℝ F] in
/-- **Constructor for `QuotientChartRealization`.** A continuous representative map of the
zeros in the open set `U`, injective modulo the configuration setoid, whose saturations of
relatively open sets of zeros are open, gives the required open partial homeomorphism. -/
theorem exists_quotientChartRealization (f : B → F) {U : Set B} (hU : IsOpen U)
    (repr : {b : B // b ∈ U ∧ f b = 0} → D.Configurations X x z)
    (b₀ : {b : B // b ∈ U ∧ f b = 0})
    (hcont : Continuous repr)
    (hinj : ∀ b c, moduliPoint D X x z (repr b) = moduliPoint D X x z (repr c) → b = c)
    (hopen : ∀ N : Set {b : B // b ∈ U ∧ f b = 0}, IsOpen N →
      IsOpen {v : D.Configurations X x z |
        ∃ b ∈ N, moduliPoint D X x z (repr b) = moduliPoint D X x z v}) :
    ∃ chart : OpenPartialHomeomorph {b : B // f b = 0} (D.Moduli X x z),
      QuotientChartRealization D X x z f U repr chart := by
  classical
  let Z := {b : B // f b = 0}
  let Y := {b : B // b ∈ U ∧ f b = 0}
  let s : Set Z := {b | b.val ∈ U}
  let φ : Z → D.Moduli X x z := fun b ↦
    if h : b.val ∈ U then moduliPoint D X x z (repr ⟨b.val, h, b.property⟩)
    else moduliPoint D X x z (repr b₀)
  have hφ (b : Z) (h : b.val ∈ U) : φ b = moduliPoint D X x z (repr ⟨b.val, h, b.property⟩) :=
    dite_eq_left h
  let g : s → Y := fun b ↦ ⟨b.val.val, b.property, b.val.property⟩
  have hg : Continuous g :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hres : s.domRestrict φ = moduliPoint D X x z ∘ repr ∘ g := by
    funext b
    exact hφ b.val b.property
  have hinjOn : InjOn φ s := by
    intro b hb c hc h
    rw [hφ b hb, hφ c hc] at h
    have := congrArg Subtype.val (hinj _ _ h)
    exact Subtype.ext this
  have : Nonempty Z := ⟨⟨b₀.val, b₀.property.2⟩⟩
  let e : PartialEquiv Z (D.Moduli X x z) := hinjOn.toPartialEquiv φ s
  have hs : IsOpen s := hU.preimage continuous_subtype_val
  have hc : ContinuousOn e e.source := by
    change ContinuousOn φ s
    rw [continuousOn_iff_continuous_domRestrict, hres]
    exact (continuous_moduliPoint D X x z).comp (hcont.comp hg)
  -- `g` is an open map: both sides carry the topology induced from `B`.
  have hgOpen : IsOpenMap g := by
    intro N hN
    have hIndS : IsInducing (Subtype.val ∘ Subtype.val : s → B) :=
      (IsInducing.subtypeVal (t := {b : B | f b = 0})).comp
        (IsInducing.subtypeVal (t := s))
    obtain ⟨W, hW, hWN⟩ := hIndS.isOpen_iff.1 hN
    have hEq : g '' N = (fun y : Y ↦ y.val) ⁻¹' W := by
      ext y
      constructor
      · rintro ⟨b, hb, rfl⟩
        change b.val.val ∈ W
        rw [← hWN] at hb
        exact hb
      · intro hy
        refine ⟨⟨⟨y.val, y.property.2⟩, y.property.1⟩, ?_, rfl⟩
        rw [← hWN]
        exact hy
    rw [hEq]
    exact hW.preimage continuous_subtype_val
  have ho' : IsOpenMap (s.domRestrict φ) := by
    rw [hres]
    intro N hN
    rw [image_comp, image_comp]
    have hpre : IsOpen (moduliPoint D X x z ⁻¹' (moduliPoint D X x z '' (repr '' (g '' N)))) := by
      rw [preimage_moduliPoint_image]
      exact hopen _ (hgOpen N hN)
    exact (isQuotientMap_quotient_mk' (s := D.configurationSetoid X x z)).isOpen_preimage.1 hpre
  have ho : IsOpenMap (e.source.domRestrict e) := ho'
  let chart := OpenPartialHomeomorph.ofContinuousOpenRestrict e hc ho hs
  refine ⟨chart, rfl, fun b ↦ hφ ⟨b.val, b.property.2⟩ b.property.1, fun u hu ↦ ?_⟩
  obtain ⟨b, hb, hbu⟩ := hu
  exact ⟨⟨b.val, hb, b.property⟩, (hφ b hb).symm.trans hbu⟩

/-- **(O) from local coverage.** If the quotient map `D.Configurations → D.Moduli` is open and
every configuration close to the representative of a zero `c` is equivalent to the
representative of a zero in any prescribed neighbourhood of `c`, then saturations of open
sets of zeros are open. -/
theorem isOpen_saturation_of_local_coverage {Y : Type*} [TopologicalSpace Y]
    (repr : Y → D.Configurations X x z)
    (hquot : IsOpenMap (moduliPoint D X x z))
    (hcover : ∀ c : Y, ∀ N ∈ 𝓝 c, ∀ᶠ v in 𝓝 (repr c),
      ∃ c' ∈ N, moduliPoint D X x z (repr c') = moduliPoint D X x z v)
    (N : Set Y) (hN : IsOpen N) :
    IsOpen {v : D.Configurations X x z |
      ∃ b ∈ N, moduliPoint D X x z (repr b) = moduliPoint D X x z v} := by
  rw [← preimage_moduliPoint_image]
  apply IsOpen.preimage (continuous_moduliPoint D X x z)
  rw [isOpen_iff_mem_nhds]
  rintro q ⟨v, ⟨c, hc, rfl⟩, rfl⟩
  obtain ⟨A, hA, hAopen, hcA⟩ :=
    (eventually_nhds_iff).1 (hcover c N (hN.mem_nhds hc))
  refine Filter.mem_of_superset ((hquot A hAopen).mem_nhds ⟨repr c, hcA, rfl⟩) ?_
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨c', hc', hc'w⟩ := hA w hw
  exact ⟨repr c', ⟨c', hc', rfl⟩, hc'w⟩

/-- **(I) for transported chart data.** Representatives on a slice of domains, presenting maps
`T.map b.1 ∘ σ b.2` from a value tube over the tube region, have injective moduli points. -/
theorem moduliPoint_injective_of_transported [FiniteDimensional ℝ E] [CompleteSpace E]
    {d₀ : PolygonDomain n} {S : SobolevData} {Fp : Fin (n + 1) → ℂ → Submodule ℝ E}
    {pe : ℝ≥0∞} [Fact (1 ≤ pe)] (T : PolygonValueTube (I := I) (M := M) d₀ S Fp pe)
    (hS : S.Valid d₀) {P : Type} {Q : Set P}
    (dom : P → PolygonDomain n) (σ : P → ℂ → ℂ)
    (hslice : ∀ p ∈ Q, ∀ q ∈ Q, ∀ f : DiscAutomorphism,
      (∀ i, f.toFun ((dom p).puncture i) = (dom q).puncture i) →
        p = q ∧ EqOn f.toFun id closedDisc)
    (hσ : ∀ p ∈ Q, SurjOn (σ p) (dom p).surface d₀.surface)
    {Zs : Set (PolygonW1p S d₀ Fp pe × P)} (hZs : Zs ⊆ T.region Q)
    (repr : Zs → D.Configurations X x z)
    (hdom : ∀ b : Zs, (repr b).val.1 = dom b.val.2)
    (hmap : ∀ b : Zs, EqOn (repr b).val.2.solution.toFun (T.map b.val.1 ∘ σ b.val.2)
      (dom b.val.2).surface)
    (b c : Zs) (h : moduliPoint D X x z (repr b) = moduliPoint D X x z (repr c)) : b = c := by
  have hr := (moduliPoint_eq_iff D X x z _ _).1 h
  exact Subtype.ext (eq_of_reparametrization D T hS dom σ hslice hσ (hZs b.2) (hZs c.2)
    (repr b) (repr c) (hdom b) (hdom c) (hmap b) (hmap c) hr.1)

end JainFirst.Unconditional.Polygon.Lift
