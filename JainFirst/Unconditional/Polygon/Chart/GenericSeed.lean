module

public import JainFirst.NativeInterface.Analysis
public import JainFirst.Unconditional.Polygon.Chart.CentreLocalization

/-!
# One generic parameter for a countable family of universal charts (G2-E, generic part)

A countable family of parametric sections `f j : P × E j → T j` (parameter first, state second),
each on an open set `U j` on which it is `C^∞`, its state derivative (`∘ inr`) is Fredholm of a
fixed index, and its joint (universal) derivative is surjective, admits a dense set of parameters
`a` at which every zero `(a, b) ∈ U j` is regular: the derivative of the slice `b ↦ f j (a, b)` is
surjective. This is `NativeInterface.allIndexRegularity_of_universal` (Banach Sard–Smale) after the
swap of factors, and the slice-derivative identification.

* `exists_open_universal_of_centre`: openness at one point: surjective joint derivative and
  Fredholm state derivative at `z₀` persist on an open neighbourhood, with the same state index and
  the same index of the state derivative restricted to the first state factor.
* `dense_regularParameters_of_universal`: the dense set of regular parameters.
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Topology

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Chart

/-- **Openness of universal regularity.** -/
theorem exists_open_universal_of_centre {P W B F : Type} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [CompleteSpace P] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : P × (W × B) → F} {U : Set (P × (W × B))} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    {z₀ : P × (W × B)} (hz₀ : z₀ ∈ U)
    (hFixed : (((fderiv ℝ f z₀).comp (ContinuousLinearMap.inr ℝ P (W × B))).comp
      (ContinuousLinearMap.inl ℝ W B)).IsFredholm)
    (hSurj : Surjective (fderiv ℝ f z₀)) :
    ∃ V : Set (P × (W × B)), IsOpen V ∧ z₀ ∈ V ∧ V ⊆ U ∧ ∀ z ∈ V,
      ContDiffAt ℝ ∞ f z ∧ Surjective (fderiv ℝ f z) ∧
      ((fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ P (W × B))).IsFredholm ∧
      ((fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ P (W × B))).index =
        ((fderiv ℝ f z₀).comp (ContinuousLinearMap.inr ℝ P (W × B))).index ∧
      (((fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ P (W × B))).comp
        (ContinuousLinearMap.inl ℝ W B)).IsFredholm ∧
      (((fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ P (W × B))).comp
        (ContinuousLinearMap.inl ℝ W B)).index =
      (((fderiv ℝ f z₀).comp (ContinuousLinearMap.inr ℝ P (W × B))).comp
        (ContinuousLinearMap.inl ℝ W B)).index := by
  have : CompleteSpace B := FiniteDimensional.completeSpace ℝ B
  let ι := ContinuousLinearMap.inr ℝ P (W × B)
  let κ := ContinuousLinearMap.inl ℝ W B
  have hc : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU (by simp)
  have hcA : ContinuousAt (fderiv ℝ f) z₀ := hc.continuousAt (hU.mem_nhds hz₀)
  have hcS : ContinuousAt (fun z ↦ (fderiv ℝ f z).comp ι) z₀ := hcA.clm_comp continuousAt_const
  have hcF : ContinuousAt (fun z ↦ ((fderiv ℝ f z).comp ι).comp κ) z₀ :=
    hcS.clm_comp continuousAt_const
  have hS₀ : ((fderiv ℝ f z₀).comp ι).IsFredholm := by
    have h := (PolygonFredholm.fredholm_index_with_parameters _
      (((fderiv ℝ f z₀).comp ι).comp (ContinuousLinearMap.inr ℝ W B)) hFixed).1
    rwa [coprod_comp_inl_inr] at h
  have h1 := hcS.eventually hS₀.eventually_isFredholm_and_index_eq
  have h2 := hcF.eventually hFixed.eventually_isFredholm_and_index_eq
  have h3 := hcA.eventually (eventually_surjective hSurj)
  have h4 : ∀ᶠ z in 𝓝 z₀, z ∈ U := hU.mem_nhds hz₀
  obtain ⟨V, hVsub, hVopen, hz₀V⟩ := mem_nhds_iff.mp (h1.and (h2.and (h3.and h4)))
  refine ⟨V, hVopen, hz₀V, fun z hz ↦ (hVsub hz).2.2.2, fun z hz ↦ ?_⟩
  obtain ⟨⟨hF, hFi⟩, ⟨hFF, hidx⟩, hSz, hzU⟩ := hVsub hz
  exact ⟨(hf z hzU).contDiffAt (hU.mem_nhds hzU), hSz, hF, hFi, hFF, hidx⟩

/-- The derivative of a slice at a point of differentiability. -/
theorem fderiv_slice_eq {P E F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : P × E → F} {a : P} {b : E} (hf : DifferentiableAt ℝ f (a, b)) :
    fderiv ℝ (fun y ↦ f (a, y)) b = (fderiv ℝ f (a, b)).comp (ContinuousLinearMap.inr ℝ P E) := by
  have hin : HasFDerivAt (fun y : E ↦ (a, y)) (ContinuousLinearMap.inr ℝ P E) b :=
    (hasFDerivAt_const a b).prodMk (hasFDerivAt_id b)
  exact (hf.hasFDerivAt.comp b hin).fderiv

/-- **One generic parameter** for a countable family of universal charts: a dense set of
parameters at which all zeros in the chart domains are regular. -/
theorem dense_regularParameters_of_universal {ι : Type} [Countable ι] {E T : ι → Type} {P : Type}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    [∀ j, NormedAddCommGroup (T j)] [∀ j, NormedSpace ℝ (T j)]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [∀ j, CompleteSpace (E j)] [∀ j, SecondCountableTopology (E j)]
    [∀ j, CompleteSpace (T j)] [CompleteSpace P] [SecondCountableTopology P]
    (f : ∀ j, P × E j → T j) (U : ∀ j, Set (P × E j)) (dimension : ι → ℤ)
    (hsmooth : ∀ j z, z ∈ U j → ContDiffAt ℝ ∞ (f j) z)
    (hFred : ∀ j z, z ∈ U j →
      ((fderiv ℝ (f j) z).comp (ContinuousLinearMap.inr ℝ P (E j))).IsFredholm)
    (hindex : ∀ j z, z ∈ U j →
      ((fderiv ℝ (f j) z).comp (ContinuousLinearMap.inr ℝ P (E j))).index = dimension j)
    (hsurj : ∀ j z, z ∈ U j → Surjective (fderiv ℝ (f j) z)) :
    Dense {a : P | ∀ j (b : E j), (a, b) ∈ U j → f j (a, b) = 0 →
      Surjective (fderiv ℝ (fun y ↦ f j (a, y)) b)} := by
  let sw (j : ι) : E j × P →L[ℝ] P × E j :=
    (ContinuousLinearMap.snd ℝ (E j) P).prod (ContinuousLinearMap.fst ℝ (E j) P)
  let g (j : ι) : E j × P → T j := fun z ↦ f j (z.2, z.1)
  let V (j : ι) : Set (E j × P) := {z | (z.2, z.1) ∈ U j}
  have hg : ∀ j (z : E j × P), z ∈ V j →
      HasFDerivAt (g j) ((fderiv ℝ (f j) (z.2, z.1)).comp (sw j)) z := by
    intro j z hz
    have hd := ((hsmooth j _ hz).differentiableAt (by simp)).hasFDerivAt
    exact hd.comp z (sw j).hasFDerivAt
  have hinl : ∀ j (z : E j × P),
      ((fderiv ℝ (f j) (z.2, z.1)).comp (sw j)).comp (ContinuousLinearMap.inl ℝ (E j) P) =
        (fderiv ℝ (f j) (z.2, z.1)).comp (ContinuousLinearMap.inr ℝ P (E j)) := by
    intro j z
    ext v; simp [sw]
  have hacc := NativeInterface.allIndexRegularity_of_universal g V dimension (fun _ ↦ ∞)
    (fun j z hz _ ↦ (hsmooth j _ hz).comp z (sw j).contDiff.contDiffAt)
    (fun j z hz _ ↦ by rw [(hg j z hz).fderiv, hinl]; exact hFred j _ hz)
    (fun j z hz _ ↦ by rw [(hg j z hz).fderiv, hinl]; exact hindex j _ hz)
    (fun j z hz _ ↦ by
      rw [(hg j z hz).fderiv]
      intro y
      obtain ⟨w, hw⟩ := hsurj j _ hz y
      refine ⟨(w.2, w.1), ?_⟩
      simpa [sw] using hw)
    (fun j ↦ by simp)
  refine hacc.2.mono ?_
  intro a ha j b hb hzero
  have h := isRegularParameterOn_iff.mp (ha.1 j) b hb hzero
  have hd : DifferentiableAt ℝ (f j) (a, b) := (hsmooth j _ hb).differentiableAt (by simp)
  rw [fderiv_slice_eq hd]
  rw [(hg j (b, a) hb).fderiv, hinl] at h
  exact h


/-- **One generic parameter for all covered solutions.** If a countable family of universal charts
covers, at every parameter, every solution `s : Sol a` (by a zero `(a, b) ∈ U j` related to `s`
by `R`), then there is one parameter `a⋆` at which every solution is covered by a regular zero. The
relation `R` is arbitrary (for the selected geometry: `b` represents the normalized native
polygon `s` in the chart `j`). -/
theorem exists_regularParameter_of_cover {ι : Type} [Countable ι] {E T : ι → Type} {P : Type}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    [∀ j, NormedAddCommGroup (T j)] [∀ j, NormedSpace ℝ (T j)]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [∀ j, CompleteSpace (E j)] [∀ j, SecondCountableTopology (E j)]
    [∀ j, CompleteSpace (T j)] [CompleteSpace P] [SecondCountableTopology P]
    (f : ∀ j, P × E j → T j) (U : ∀ j, Set (P × E j)) (dimension : ι → ℤ)
    (hsmooth : ∀ j z, z ∈ U j → ContDiffAt ℝ ∞ (f j) z)
    (hFred : ∀ j z, z ∈ U j →
      ((fderiv ℝ (f j) z).comp (ContinuousLinearMap.inr ℝ P (E j))).IsFredholm)
    (hindex : ∀ j z, z ∈ U j →
      ((fderiv ℝ (f j) z).comp (ContinuousLinearMap.inr ℝ P (E j))).index = dimension j)
    (hsurj : ∀ j z, z ∈ U j → Surjective (fderiv ℝ (f j) z))
    {Sol : P → Type} (R : ∀ a, Sol a → ∀ j, E j → Prop)
    (hcover : ∀ a (s : Sol a), ∃ j b, (a, b) ∈ U j ∧ f j (a, b) = 0 ∧ R a s j b) :
    ∃ a : P, ∀ s : Sol a, ∃ j b, (a, b) ∈ U j ∧ f j (a, b) = 0 ∧ R a s j b ∧
      Surjective (fderiv ℝ (fun y ↦ f j (a, y)) b) := by
  obtain ⟨a, ha⟩ := (dense_regularParameters_of_universal f U dimension hsmooth hFred hindex
    hsurj).nonempty
  refine ⟨a, fun s ↦ ?_⟩
  obtain ⟨j, b, hb, hz, hR⟩ := hcover a s
  exact ⟨j, b, hb, hz, hR, ha j b hb hz⟩

end JainFirst.Unconditional.Polygon.Chart
