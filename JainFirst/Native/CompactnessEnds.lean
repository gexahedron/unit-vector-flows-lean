module

public import JainFirst.Native.CompactnessEnergy
import all JainFirst.Native.CompactnessEnergy

/-!
# Zero Hamiltonian coefficients on the boundary and the strip-like tails

For literal polygon data, compact interior support is initially stated on the open disc.
Smoothness on the punctured closed disc forces the same vanishing on its boundary.
Uniform convergence of each strip-like chart to its puncture then gives a tail on which
both coefficients vanish for every target point and every time, including boundary times.
The perturbed derivative on that tail is the ordinary map derivative.

These statements use no graph, Morse data, target compactness or monotonicity. In
particular they apply in the compact monotone setting and to `(S²)^N`. They provide local
zero-K regions, rather than imposing globally zero K on the actual polygon equation.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeCompactness

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {d : Floer.PolygonDomain n} {form : SmoothTwoForm I M}

private theorem coefficient_zero_on_surface {f : ℂ → ℝ} {C : Set ℂ}
    (hf : ContinuousOn f d.surface) (hC : IsClosed C)
    (hzero : ∀ z ∈ Floer.openDisc, z ∉ C → f z = 0) :
    ∀ z ∈ d.surface, z ∉ C → f z = 0 := by
  have heq : EqOn f (fun _ ↦ 0) (Floer.openDisc \ C) :=
    fun z hz ↦ hzero z hz.1 hz.2
  have hsub : Floer.openDisc \ C ⊆ d.surface \ C :=
    fun z hz ↦ ⟨openDisc_subset_surface d hz.1, hz.2⟩
  have hclosure : d.surface \ C ⊆ closure (Floer.openDisc \ C) := by
    intro z hz
    have hz' : z ∈ closure Floer.openDisc := by
      rw [closure_ball _ one_ne_zero]
      exact hz.1.1
    exact hC.isOpen_compl.closure_inter ⟨hz', hz.2⟩
  exact fun z hz hc ↦ heq.of_subset_closure (hf.mono sdiff_subset)
    continuousOn_const hsub hclosure ⟨hz, hc⟩

/-- Vanishing outside the compact core extends from the interior to the whole
punctured surface, including its unpunctured boundary. -/
theorem hamiltonian_zero_off_support (D : Floer.PolygonData d form)
    {C : Set ℂ} (hC : IsClosed C)
    (hzero : ∀ z ∈ Floer.openDisc, z ∉ C → ∀ p,
      D.hamiltonianReal z p = 0 ∧ D.hamiltonianImag z p = 0) :
    ∀ z ∈ d.surface, z ∉ C → ∀ p,
      D.hamiltonianReal z p = 0 ∧ D.hamiltonianImag z p = 0 := by
  intro z hz hc p
  have hmap : MapsTo (fun w : ℂ ↦ (w, p)) d.surface (d.surface ×ˢ univ) :=
    fun w hw ↦ ⟨hw, mem_univ _⟩
  have hs : ContinuousOn (fun w ↦ D.hamiltonianReal w p) d.surface :=
    D.smoothReal.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hmap
  have ht : ContinuousOn (fun w ↦ D.hamiltonianImag w p) d.surface :=
    D.smoothImag.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hmap
  exact ⟨coefficient_zero_on_surface hs hC (fun w hw hcw ↦ (hzero w hw hcw p).1) z hz hc,
    coefficient_zero_on_surface ht hC (fun w hw hcw ↦ (hzero w hw hcw p).2) z hz hc⟩

private theorem boundary_not_mem_support {C : Set ℂ} (hCsub : C ⊆ Floer.openDisc)
    {z : ℂ} (hz : z ∈ Floer.discBoundary) : z ∉ C := by
  intro hc
  have hnorm := mem_sphere_zero_iff_norm.1 hz
  have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp (hCsub hc)
  linarith

/-- Compact interior support forces both coefficients to vanish at every regular
boundary point, with no separate boundary-vanishing assumption. -/
theorem hamiltonian_zero_on_boundary (D : Floer.PolygonData d form)
    (hK : InteriorSupport D) {z : ℂ} (hz : z ∈ d.surface)
    (hboundary : z ∈ Floer.discBoundary) (p : M) :
    D.hamiltonianReal z p = 0 ∧ D.hamiltonianImag z p = 0 := by
  obtain ⟨C, hC, hCsub, hzero⟩ := hK
  exact hamiltonian_zero_off_support D hC.isClosed hzero z hz
    (boundary_not_mem_support hCsub hboundary) p

private theorem eventually_halfStrip (out : Bool) :
    ∀ᶠ s : ℝ in Floer.endFilter out, ∀ t ∈ Icc (0 : ℝ) 1,
      (s, t) ∈ Floer.endHalfStrip out := by
  cases out with
  | false => exact (eventually_ge_atTop (0 : ℝ)).mono fun _ hs _ ht ↦ ⟨hs, ht⟩
  | true => exact (eventually_le_atBot (0 : ℝ)).mono fun _ hs _ ht ↦ ⟨hs, ht⟩

/-- Every strip-like end has a zero-K tail, uniformly over all target points and
all times in the closed unit interval. Interior K may remain nonzero on the core. -/
theorem hamiltonian_eventually_zero_on_end (D : Floer.PolygonData d form)
    (hK : InteriorSupport D) (i : Fin (n + 1)) :
    ∀ᶠ s : ℝ in Floer.endFilter (decide (i = 0)), ∀ t ∈ Icc (0 : ℝ) 1, ∀ p,
      D.hamiltonianReal ((D.endChart i).toFun (s, t)) p = 0 ∧
      D.hamiltonianImag ((D.endChart i).toFun (s, t)) p = 0 := by
  obtain ⟨C, hC, hCsub, hzero⟩ := hK
  have hp : d.puncture i ∈ Cᶜ :=
    boundary_not_mem_support hCsub (d.puncture_mem_discBoundary i)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hC.isClosed.isOpen_compl _ hp
  have hlim := Metric.tendstoUniformlyOn_iff.1 (D.endChart i).tendsTo_puncture ε hε
  filter_upwards [hlim, eventually_halfStrip (decide (i = 0))] with s hs hhalf
  intro t ht p
  have hdist : dist ((D.endChart i).toFun (s, t)) (d.puncture i) < ε := by
    simpa only [dist_comm] using hs t ht
  exact hamiltonian_zero_off_support D hC.isClosed hzero _
    ((D.endChart i).mapsTo_surface (hhalf t ht)) (hball hdist) p

/-- On a sufficiently long tail the actual perturbed derivative equals the
ordinary map derivative. No polygon equation or limiting map is assumed. -/
theorem derivative_eventually_unperturbed_on_end (D : Floer.PolygonData d form)
    (hK : InteriorSupport D) (i : Fin (n + 1)) (u : ℂ → M) :
    ∀ᶠ s : ℝ in Floer.endFilter (decide (i = 0)), ∀ t ∈ Icc (0 : ℝ) 1, ∀ v,
      D.derivative u ((D.endChart i).toFun (s, t)) v =
        mfderiv 𝓘(ℝ, ℂ) I u ((D.endChart i).toFun (s, t)) v := by
  filter_upwards [hamiltonian_eventually_zero_on_end D hK i] with s hs
  intro t ht v
  have hs₀ : D.hamiltonianReal ((D.endChart i).toFun (s, t)) = fun _ ↦ 0 :=
    funext fun p ↦ (hs t ht p).1
  have ht₀ : D.hamiltonianImag ((D.endChart i).toFun (s, t)) = fun _ ↦ 0 :=
    funext fun p ↦ (hs t ht p).2
  simp only [Floer.PolygonData.derivative, hs₀, ht₀,
    SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, smul_zero, sub_zero]

end JainFirst.NativeCompactness
