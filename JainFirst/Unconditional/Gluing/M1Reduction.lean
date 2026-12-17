module

public import JainFirst.Unconditional.Gluing.SliceCoverage
public import JainFirst.Unconditional.Gluing.GluedConvergence
public import JainFirst.Unconditional.Gluing.NativeConvergenceTail
import all JainFirst.Floer.Strip
import all JainFirst.NativeInterface.V2.Strips

/-!
# Gate 4, M1: `GluingAtFace` from the strip-level gluing package (assembly skeleton)

For the M1 model (unary families, `input ≠ output`, one broken-strip face `f`), the class fibre
`D.OneDimensionalPolygons X x z B` is transported injectively into the native strip quotient
`StripModuli input output` (`π = unaryConfigurationModuliHomeomorph ∘ val ∘ val`, under `hData`).
This file reduces `GluingAtFace F f` to strip-level statements:

* `ModuliBrokenConverges`: Floer convergence of moduli points to the broken pair, through some
  strip representatives (`StripBrokenConverges` is translation-invariant, so the choice is
  immaterial);
* `stripTranslation_of_eqOn_shift`: strips whose maps agree after a translation are
  translation-equivalent;
* `moduliCover_of_stripCover`: strip coverage (`stripCover_of_sliceCloseness`) in moduli form;
* `gluingAtFace_of_stripGluing`: `GluingAtFace F f` from a continuous injective glued family whose
  transport is the strip-level glued family, strip-level convergence and coverage, and the two
  directions of the native ↔ strip dictionary (gate3b: `ParametrizedConverges` of strip chains;
  reading of `FullConverges` to `positiveFaceBuilding f`).

Intermediate result: every analytic statement is a named hypothesis here.
-/

@[expose] public noncomputable section

open Filter Function Set Topology TauCeti JainFirst.Floer
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.Gluing

open JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction

set_option autoImplicit false

section Strip

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (A : StripData form) {L₀ L₁ : Set M}
  {input middle output : HamiltonianChord A L₀ L₁}

/-- Floer convergence of a sequence of moduli points to the broken pair `(v, u)`, through strip
representatives. -/
def ModuliBrokenConverges (s : ℕ → StripModuli input output) (u : Strip A middle output)
    (v : Strip A input middle) : Prop :=
  ∃ w : ℕ → {w : Strip A input output // w.Nonstationary},
    (∀ m, stripPoint A input output (w m) = s m) ∧
      StripBrokenConverges A (fun m ↦ (w m).val) u v

/-- Strips whose maps agree on the closed strip after a longitudinal translation are
translation-equivalent. -/
theorem stripTranslation_of_eqOn_shift {g w : {w : Strip A input output // w.Nonstationary}}
    {a : ℝ} (h : ∀ z ∈ closedStrip, stripMap g.val.map z = stripMap w.val.map (z + (a, 0))) :
    (stripTranslation input output).r g w := by
  refine ⟨a, fun s t ↦ ?_⟩
  have hz : ((s, (t : ℝ)) : ℝ × ℝ) ∈ closedStrip := t.2
  have h' := h _ hz
  simp only [stripMap, Prod.mk_add_mk, add_zero, projIcc_val] at h'
  exact h'

/-- **Strip coverage in moduli form.** If glued strips `G R` have the maps `(C R).map (sol R)`
and every broken-convergent strip sequence is eventually a translate of `(C R).map (sol R)` with
`R` large (`stripCover_of_sliceCloseness`), then every broken-convergent sequence of moduli points
is eventually the glued point `[G R]` with `R` large. -/
theorem moduliCover_of_stripCover {u : Strip A middle output} {v : Strip A input middle}
    {R₀ : ℝ} (G : ℝ → {w : Strip A input output // w.Nonstationary})
    (gmap : ℝ → C(ChordInterval × ChordInterval, M)) (hG : ∀ R, R₀ < R → (G R).val.map = gmap R)
    (hcover : ∀ w : ℕ → Strip A input output, StripBrokenConverges A w u v → ∀ R₁ : ℝ,
      ∀ᶠ m in atTop, ∃ R, R₀ < R ∧ R₁ < R ∧ ∃ a : ℝ, ∀ z ∈ closedStrip,
        stripMap (gmap R) z = stripMap (w m).map (z + (a, 0))) :
    ∀ s : ℕ → StripModuli input output, ModuliBrokenConverges A s u v → ∀ R₁ : ℝ,
      ∀ᶠ m in atTop, ∃ R, R₀ < R ∧ R₁ < R ∧ stripPoint A input output (G R) = s m := by
  rintro s ⟨w, hw, hconv⟩ R₁
  filter_upwards [hcover (fun m ↦ (w m).val) hconv R₁] with m hm
  obtain ⟨R, hR₀, hR₁, a, hmap⟩ := hm
  refine ⟨R, hR₀, hR₁, ?_⟩
  rw [← hw m]
  unfold NativeInterface.V2.stripPoint
  apply Quotient.sound
  refine stripTranslation_of_eqOn_shift A (a := a) fun z hz ↦ ?_
  rw [hG R hR₀]
  exact hmap z hz

end Strip

section Native

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {μ : ∀ a, DiscClass (L a) → ℤ}
  {n : ℕ} {X : Fin (n + 1) → O}
  {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
  {z : D.Generators (X 0) (X (Fin.last n))} {B : NativeInterface.RelativeClass L}

/-- **`GluingAtFace` from the strip-level gluing package (M1 skeleton).** Let `π` transport the
class fibre injectively into the strip quotient of a pair `A` (for M1:
`unaryConfigurationModuliHomeomorph ∘ val ∘ val`). Given a continuous injective glued family
`glue` on `Ioi R₀` whose transport is the strip-level glued family `gs`, strip-level convergence
(`hconvS`) and coverage (`hcoverS`) at the broken pair `(v, u)`, and the native ↔ strip
dictionary (`hdictConv`, `hdictRead`), the Gate 4 obligation at the face holds. -/
theorem gluingAtFace_of_stripGluing {E' H' M' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [MetricSpace M'] [ChartedSpace H' M']
    [IsManifold I' ∞ M'] {form' : SmoothTwoForm I' M'} (A : StripData form') {L₀ L₁ : Set M'}
    {input middle output : HamiltonianChord A L₀ L₁}
    (u : Strip A middle output) (v : Strip A input middle)
    (F : FaceBuildings D J μ) (f : FacesOfClass D J μ X x z B)
    (π : D.OneDimensionalPolygons X x z B → StripModuli input output) (hπ : Injective π)
    (R₀ : ℝ) (hR₀ : 0 < R₀) (glue : ℝ → D.OneDimensionalPolygons X x z B)
    (hcont : ContinuousOn glue (Ioi R₀)) (hinj : InjOn glue (Ioi R₀))
    (gs : ℝ → StripModuli input output) (hgs : ∀ R, R₀ < R → π (glue R) = gs R)
    (hdictConv : ∀ seq : ℕ → D.OneDimensionalPolygons X x z B,
      ModuliBrokenConverges A (fun m ↦ π (seq m)) u v → nativeConv F X x z B seq (Sum.inr f))
    (hdictRead : ∀ seq : ℕ → D.OneDimensionalPolygons X x z B,
      nativeConv F X x z B seq (Sum.inr f) → ModuliBrokenConverges A (fun m ↦ π (seq m)) u v)
    (hconvS : ∀ R : ℕ → ℝ, (∀ m, R₀ < R m) → Tendsto R atTop atTop →
      ModuliBrokenConverges A (fun m ↦ gs (R m)) u v)
    (hcoverS : ∀ s : ℕ → StripModuli input output, ModuliBrokenConverges A s u v →
      ∀ R₁ : ℝ, ∀ᶠ m in atTop, ∃ R, R₀ < R ∧ R₁ < R ∧ gs R = s m) :
    GluingAtFace F f := by
  refine gluingAtFace_of_convergence_and_coverage F f R₀ hR₀ glue hcont hinj
    (fun R hR hRt ↦ hdictConv _ ?_) (fun seq hseq R₁ ↦ ?_)
  · have h : (fun m ↦ π (glue (R m))) = fun m ↦ gs (R m) :=
      funext fun m ↦ hgs (R m) (hR m)
    rw [h]
    exact hconvS R hR hRt
  · filter_upwards [hcoverS _ (hdictRead seq hseq) R₁] with m hm
    obtain ⟨R, hR₀', hR₁, hgsR⟩ := hm
    exact ⟨R, hR₀', hR₁, hπ ((hgs R hR₀').trans hgsR)⟩

end Native

end JainFirst.Unconditional.Gluing
