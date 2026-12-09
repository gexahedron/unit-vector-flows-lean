module

public import JainFirst.Unconditional.Gluing.CollarAcceptance
import all JainFirst.NativeInterface.V2.Analysis

/-!
# Gate 4, package G4-D: tail invariance of native convergence and the gluing reduction

The fixed native convergence `NativeInterface.V2.ParametrizedConverges` is a conjunction of
clauses each of which only involves the tail of the sequence (uniform limits along `atTop`,
eventual statements, limits of energies and punctures). This file proves that it, `FullConverges`
and the literal one-dimensional relation `nativeConv` are invariant under eventual equality.

With it, the Gate 4 obligation `GluingAt` on a class fibre reduces to two analytic statements
about a continuous injective gluing family (`gluingAt_of_convergence_and_coverage`):

* **convergence**: for lengths `R m → ∞`, the glued points converge natively to the face;
* **coverage** (surjectivity of gluing): a sequence converging natively to the face is
  eventually glued, with lengths tending to infinity.
-/

@[expose] public noncomputable section

open Filter Function Set Topology TauCeti JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Gluing

open JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {μ : ∀ a, DiscClass (L a) → ℤ}

omit [IsManifold I ∞ M] in
theorem allChartMapConverges_congr {source source' : ℕ → OnePoint ℂ → M}
    {target : OnePoint ℂ → M} {r : ℕ → Floer.SphereAutomorphism} {locus : Set (OnePoint ℂ)}
    (h : ∀ᶠ m in atTop, source m = source' m)
    (hc : AllChartMapConverges (I := I) source target r locus) :
    AllChartMapConverges (I := I) source' target r locus := by
  intro σ K hK hσ y hy k
  have hk := hc σ K hK hσ y hy k
  dsimp only at hk ⊢
  exact hk.congr (h.mono fun m hm w _ ↦ by simp only [hm])

theorem equationConverges_congr {source source' : ℕ → ℂ → ℂ → M → ℝ}
    {sourceJ sourceJ' : ℕ → ℂ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x}
    {target : ℂ → ℂ → M → ℝ}
    {targetJ : ℂ → (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x}
    {r : ℕ → Floer.SphereAutomorphism} {locus : Set ℂ}
    (h : ∀ᶠ m in atTop, source m = source' m ∧ sourceJ m = sourceJ' m)
    (hc : EquationConverges source sourceJ target targetJ r locus) :
    EquationConverges source' sourceJ' target targetJ r locus := by
  intro x K hK hKs k
  obtain ⟨h1, h2⟩ := hc x K hK hKs k
  refine ⟨fun v hv ↦ ?_, h2.congr (h.mono fun m hm w _ ↦ by simp only [hm.2])⟩
  have hv' := h1 v hv
  dsimp only at hv' ⊢
  exact hv'.congr (h.mono fun m hm w _ ↦ by simp only [hm.1])

variable {n : ℕ} {X : Fin (n + 1) → O}
  {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
  {z : D.Generators (X 0) (X (Fin.last n))}

/-- The fixed parametrized convergence only depends on the tail of the sequence. -/
theorem parametrizedConverges_congr {u u' : ℕ → D.Configurations X x z}
    (h : ∀ᶠ m in atTop, u m = u' m) {c : ParametrizedBuilding D J}
    (hc : ParametrizedConverges D J X x z u c) : ParametrizedConverges D J X x z u' c := by
  obtain ⟨r, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hc
  refine ⟨r, fun v ↦ allChartMapConverges_congr (h.mono fun m hm ↦ by rw [hm]) (h1 v),
    ?_, ?_, h4, ?_, h6, ?_, ?_, ?_, ?_, ?_⟩
  · intro v K hK hKs
    filter_upwards [h2 v K hK hKs, h] with m hm hu
    rwa [← hu]
  · intro v K hK hKs hnodes y hy k
    exact (h3 v K hK hKs hnodes y hy k).congr (h.mono fun m hm w _ ↦ by rw [hm])
  · intro v K hK hKs
    filter_upwards [h5 v K hK hKs, h] with m hm hu
    rwa [← hu]
  · obtain ⟨external, hinj, hends, hall, hpunct, hroot⟩ := h7
    exact ⟨external, hinj, hends, hall, fun i q hq ↦
      (hpunct i q hq).congr' (h.mono fun m hm ↦ by dsimp only; rw [hm]), hroot⟩
  · intro v a K hK hKs hside
    filter_upwards [h8 v a K hK hKs hside, h] with m hm hu
    rwa [← hu]
  · intro v
    exact equationConverges_congr
      (h.mono fun m hm ↦ ⟨by rw [hm], by rw [hm]⟩) (h9 v)
  · exact h10.congr' (h.mono fun m hm ↦ by dsimp only; rw [hm])
  · filter_upwards [h11, h] with m hm hu
    rwa [← hu]

/-- Full native convergence only depends on the tail of the sequence. -/
theorem fullConverges_congr {u u' : ℕ → D.Configurations X x z}
    (h : ∀ᶠ m in atTop, u m = u' m) {b : FullBuilding D J}
    (hb : FullConverges D J X x z u b) : FullConverges D J X x z u' b := by
  obtain ⟨c, hc, hconv⟩ := hb
  exact ⟨c, hc, parametrizedConverges_congr h hconv⟩

variable {B : NativeInterface.RelativeClass L}

/-- The literal one-dimensional native convergence only depends on the tail of the sequence. -/
theorem nativeConv_congr (F : FaceBuildings D J μ)
    {seq seq' : ℕ → D.OneDimensionalPolygons X x z B} (h : ∀ᶠ m in atTop, seq m = seq' m)
    {c : Floer.V2.StableCompactification D J μ X x z B}
    (hc : nativeConv F X x z B seq c) : nativeConv F X x z B seq' c := by
  obtain ⟨u, hu, hconv⟩ := hc
  choose w hw using fun m ↦ moduliPoint_surjective X x z (seq' m).val.val
  classical
  let u' : ℕ → D.Configurations X x z := fun m ↦ if seq m = seq' m then u m else w m
  refine ⟨u', fun m ↦ ?_, fullConverges_congr (h.mono fun m hm ↦ ?_) hconv⟩
  · by_cases hm : seq m = seq' m
    · rw [show u' m = u m from ite_eq_left hm, hu m, hm]
    · rw [show u' m = w m from ite_eq_right hm]
      exact hw m
  · exact (ite_eq_left hm).symm

/-- **Gate 4 obligation at one face (open).** A gluing family of one-dimensional points,
continuous and injective for gluing lengths `R > R₀`, such that native convergence to the face
building is exactly eventual gluing with lengths tending to infinity. A single boundary model
(e.g. one strip breaking) closes exactly this statement for its face. -/
def GluingAtFace (F : FaceBuildings D J μ) (f : FacesOfClass D J μ X x z B) : Prop :=
  ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ glue : ℝ → D.OneDimensionalPolygons X x z B,
    ContinuousOn glue (Ioi R₀) ∧ InjOn glue (Ioi R₀) ∧
    ∀ seq, nativeConv F X x z B seq (Sum.inr f) ↔
      ∀ R₁ : ℝ, ∀ᶠ m in atTop, ∃ R, R₀ < R ∧ R₁ < R ∧ glue R = seq m

/-- The fibre obligation `GluingAt` is the conjunction of the face obligations. -/
theorem gluingAt_of_faces (F : FaceBuildings D J μ)
    (h : ∀ f : FacesOfClass D J μ X x z B, GluingAtFace F f) : GluingAt F X x z B := by
  choose R₀ hR₀ glue hcont hinj hconv using h
  exact ⟨R₀, glue, hR₀, hcont, hinj, fun seq f ↦ hconv f seq⟩

/-- **G4-D, the gluing reduction at one face.** A gluing family continuous and injective for
lengths `R > R₀`, whose glued points converge natively to the face as `R → ∞` (convergence),
and which contains eventually every sequence converging natively to the face, with lengths
tending to infinity (coverage), closes `GluingAtFace`. -/
theorem gluingAtFace_of_convergence_and_coverage (F : FaceBuildings D J μ)
    (f : FacesOfClass D J μ X x z B) (R₀ : ℝ) (hR₀ : 0 < R₀)
    (glue : ℝ → D.OneDimensionalPolygons X x z B)
    (hcont : ContinuousOn glue (Ioi R₀)) (hinj : InjOn glue (Ioi R₀))
    (hconv : ∀ R : ℕ → ℝ, (∀ m, R₀ < R m) → Tendsto R atTop atTop →
      nativeConv F X x z B (fun m ↦ glue (R m)) (Sum.inr f))
    (hcover : ∀ seq, nativeConv F X x z B seq (Sum.inr f) →
      ∀ R₁ : ℝ, ∀ᶠ m in atTop, ∃ R, R₀ < R ∧ R₁ < R ∧ glue R = seq m) :
    GluingAtFace F f := by
  refine ⟨R₀, hR₀, glue, hcont, hinj, fun seq ↦ ⟨hcover seq, fun H ↦ ?_⟩⟩
  classical
  let R : ℕ → ℝ := fun m ↦
    if hm : ∃ R, R₀ < R ∧ glue R = seq m then hm.choose else R₀ + 1
  have hR : ∀ m, R₀ < R m := by
    intro m
    by_cases hm : ∃ R, R₀ < R ∧ glue R = seq m
    · rw [show R m = hm.choose from dite_eq_left hm]
      exact hm.choose_spec.1
    · rw [show R m = R₀ + 1 from dite_eq_right hm]
      linarith
  have hspec : ∀ m R', R₀ < R' → glue R' = seq m → R m = R' ∧ glue (R m) = seq m := by
    intro m R' hR' hgl
    have hm : ∃ R, R₀ < R ∧ glue R = seq m := ⟨R', hR', hgl⟩
    have hRm : R m = hm.choose := dite_eq_left hm
    refine ⟨?_, ?_⟩
    · rw [hRm]
      exact hinj hm.choose_spec.1 hR' (hm.choose_spec.2.trans hgl.symm)
    · rw [hRm]
      exact hm.choose_spec.2
  have htend : Tendsto R atTop atTop := by
    refine tendsto_atTop.2 fun R₁ ↦ ?_
    filter_upwards [H R₁] with m hm
    obtain ⟨R', hR', hR₁, hgl⟩ := hm
    rw [(hspec m R' hR' hgl).1]
    exact hR₁.le
  refine nativeConv_congr F ?_ (hconv R hR htend)
  filter_upwards [H 0] with m hm
  obtain ⟨R', hR', -, hgl⟩ := hm
  exact (hspec m R' hR' hgl).2

/-- **G4-D on a fibre.** Convergence and coverage at every face give `GluingAt`. -/
theorem gluingAt_of_convergence_and_coverage (F : FaceBuildings D J μ)
    (R₀ : FacesOfClass D J μ X x z B → ℝ)
    (glue : FacesOfClass D J μ X x z B → ℝ → D.OneDimensionalPolygons X x z B)
    (hR₀ : ∀ f, 0 < R₀ f) (hcont : ∀ f, ContinuousOn (glue f) (Ioi (R₀ f)))
    (hinj : ∀ f, InjOn (glue f) (Ioi (R₀ f)))
    (hconv : ∀ f (R : ℕ → ℝ), (∀ m, R₀ f < R m) → Tendsto R atTop atTop →
      nativeConv F X x z B (fun m ↦ glue f (R m)) (Sum.inr f))
    (hcover : ∀ f seq, nativeConv F X x z B seq (Sum.inr f) →
      ∀ R₁ : ℝ, ∀ᶠ m in atTop, ∃ R, R₀ f < R ∧ R₁ < R ∧ glue f R = seq m) :
    GluingAt F X x z B :=
  gluingAt_of_faces F fun f ↦ gluingAtFace_of_convergence_and_coverage F f (R₀ f) (hR₀ f)
    (glue f) (hcont f) (hinj f) (hconv f) (hcover f)

end JainFirst.Unconditional.Gluing
