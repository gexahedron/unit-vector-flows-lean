module

public import JainFirst.Floer.V5_1.Regularity
public import JainFirst.PolygonFredholmSlice
public import JainFirst.ParametricTransversality
import all JainFirst.Floer.V5_1.Regularity

/-!
# Native slice derivatives and the index of an isolated native orbit

The native operator is the derivative of its nonlinear section. A smooth slice and
an equality of nonlinear equations therefore determine the slice derivative by the
chain rule. No independent derivative-identification premise is needed.

Isolation is taken in the actual classwise native quotient. Continuity of a local
zero-set parametrization and local injectivity on its fibres imply isolation of the
slice level. The existing Fredholm implicit-function theorem then computes the full
index as the dimension of the infinitesimal orbit directions. This allows three
directions per disc and one for a pure trajectory, as required by V5.1.

Existence of these smooth slices, their orbit-coordinate splitting and their local
injectivity are explicit geometric inputs. They are not supplied by Fredholmness.
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.Floer.V5.Native

set_option backward.isDefEq.respectTransparency false

section Isolation

variable {S Y Q : Type*} [TopologicalSpace S] [TopologicalSpace Q]

/-- An isolated orbit gives an isolated slice level when the slice parametrizes that
orbit continuously and is locally injective on its zero-set fibre. -/
theorem isolated_level_of_isolated_orbit {f : S → Y} {a : S} {c : Y}
    (ha : f a = c) (q : {s // f s = c} → Q)
    (hq : ContinuousAt q ⟨a, ha⟩) (hopen : IsOpen ({q ⟨a, ha⟩} : Set Q))
    (hunique : ∃ U ∈ 𝓝 a, ∀ s ∈ U, ∀ hs : f s = c,
      q ⟨s, hs⟩ = q ⟨a, ha⟩ → s = a) :
    ∃ U ∈ 𝓝 a, ∀ s ∈ U, f s = f a → s = a := by
  have hpre : q ⁻¹' {q ⟨a, ha⟩} ∈ 𝓝 (⟨a, ha⟩ : {s // f s = c}) :=
    hq.preimage_mem_nhds (hopen.mem_nhds (mem_singleton _))
  obtain ⟨U, hU, hsub⟩ := (mem_nhds_subtype {s : S | f s = c}
    ⟨a, ha⟩ (q ⁻¹' {q ⟨a, ha⟩})).1 hpre
  obtain ⟨W, hW, huniq⟩ := hunique
  refine ⟨U ∩ W, inter_mem hU hW, ?_⟩
  intro s hs hf
  have hsc : f s = c := hf.trans ha
  exact huniq s hs.2 hsc (hsub (show (⟨s, hsc⟩ : {s // f s = c}) ∈
    Subtype.val ⁻¹' U from hs.1))

end Isolation

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g)
  (K : V5_1.InteriorHamiltonians (E := E)) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (F : FlowData (V := V) (E := E))
  {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
  {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
  {z : D.Generators (X 0) (X (Fin.last n))}
  {S T : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- Realization implies that the native nonlinear section is `C¹` at its centre. -/
theorem native_contDiffAt_of_realizes
    (A : V5_1.NativeOperatorChart (V := V) (E := E) n X)
    {u : V5_1.NativeConfiguration D K φ F n X x z}
    (hA : A.Realizes D K φ F x z u) : ContDiffAt ℝ 1 A.nonlinear 0 := by
  rcases hA with ⟨U, hU, h0, _, _, _, _, _, _, hsmooth, _⟩
  exact hsmooth.contDiffAt (hU.mem_nhds h0)

/-- A nonlinear slice identity proves the exact native derivative restriction, including
a bounded target change. The slice inclusion need not be onto. -/
theorem native_slice_hasStrictFDerivAt
    (A : V5_1.NativeOperatorChart (V := V) (E := E) n X)
    {u : V5_1.NativeConfiguration D K φ F n X x z}
    (hA : A.Realizes D K φ F x z u)
    (σ : S → A.source) (hσ : ContDiffAt ℝ 1 σ 0) (hσ0 : σ 0 = 0)
    (t : A.target ≃L[ℝ] T) (f : S → T)
    (heq : f =ᶠ[𝓝 0] fun s ↦ t (A.nonlinear (σ s))) :
    HasStrictFDerivAt f
      (t.toContinuousLinearMap.comp (A.linearization.comp (fderiv ℝ σ 0))) 0 := by
  have hdA := (native_contDiffAt_of_realizes D K φ F A hA).hasStrictFDerivAt_fderiv
    (by simp)
  have hdσ := hσ.hasStrictFDerivAt_fderiv (by simp)
  have hdA' : HasStrictFDerivAt A.nonlinear A.linearization (σ 0) := by
    simpa only [hσ0] using hdA
  have hd := t.toContinuousLinearMap.hasStrictFDerivAt.comp 0 (hdA'.comp 0 hdσ)
  exact hd.congr_of_eventuallyEq heq.symm

/-- The derivative appearing in native chart coverage follows from the actual equation
on a smooth slice; it is not an additional analytic operator to choose. -/
theorem native_slice_fderiv
    (A : V5_1.NativeOperatorChart (V := V) (E := E) n X)
    {u : V5_1.NativeConfiguration D K φ F n X x z}
    (hA : A.Realizes D K φ F x z u)
    (σ : S → A.source) (hσ : ContDiffAt ℝ 1 σ 0) (hσ0 : σ 0 = 0)
    (t : A.target ≃L[ℝ] T) (f : S → T)
    (heq : f =ᶠ[𝓝 0] fun s ↦ t (A.nonlinear (σ s))) :
    fderiv ℝ f 0 =
      t.toContinuousLinearMap.comp (A.linearization.comp (fderiv ℝ σ 0)) :=
  (native_slice_hasStrictFDerivAt D K φ F A hA σ hσ hσ0 t f heq).hasFDerivAt.fderiv

/-- The actual partial derivative of a universal chart is the native slice restriction.
The chart centre can be arbitrary; its local slice coordinate is translated to zero. -/
theorem native_chart_state_derivative
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (A : V5_1.NativeOperatorChart (V := V) (E := E) n X)
    {u : V5_1.NativeConfiguration D K φ F n X x z}
    (hA : A.Realizes D K φ F x z u)
    (σ : S → A.source) (hσ : ContDiffAt ℝ 1 σ 0) (hσ0 : σ 0 = 0)
    (t : A.target ≃L[ℝ] T) (f : S × P → T) (s : S) (a : P)
    (hf : DifferentiableAt ℝ f (s, a))
    (heq : (fun b ↦ f (s + b, a)) =ᶠ[𝓝 0] fun b ↦ t (A.nonlinear (σ b))) :
    (fderiv ℝ f (s, a)).comp (ContinuousLinearMap.inl ℝ S P) =
      t.toContinuousLinearMap.comp (A.linearization.comp (fderiv ℝ σ 0)) := by
  have htranslate : HasFDerivAt (fun b : S ↦ (s + b, a))
      (ContinuousLinearMap.inl ℝ S P) 0 := by
    exact (((hasFDerivAt_id (0 : S)).const_add s).prodMk
      (hasFDerivAt_const a (0 : S))).congr_fderiv (by ext b <;> rfl)
  have hd : HasFDerivAt (fun b ↦ f (s + b, a))
      ((fderiv ℝ f (s, a)).comp (ContinuousLinearMap.inl ℝ S P)) 0 := by
    have hf' : HasFDerivAt f (fderiv ℝ f (s, a)) (s + 0, a) := by
      simpa only [add_zero] using hf.hasFDerivAt
    exact hf'.comp 0 htranslate
  exact hd.unique
    (native_slice_hasStrictFDerivAt D K φ F A hA σ hσ hσ0 t _ heq).hasFDerivAt

variable [CompleteSpace S]

/-- Isolation in the actual quotient forces the native quotient index to vanish once
regularity and genuine slice coordinates are available. The gauge dimension is the
native tree-dependent one, rather than a fixed single-disc correction. -/
theorem native_quotientIndex_eq_zero_of_isolated_slice
    (A : V5_1.NativeAnalyticData D K φ F)
    (u : V5_1.NativeConfiguration D K φ F n X x z)
    (hreal : (A n X x z u).Realizes D K φ F x z u)
    (hfred : (A n X x z u).linearization.IsFredholm)
    (honto : Surjective (A n X x z u).linearization)
    (σ : S → (A n X x z u).source) (hσ : ContDiffAt ℝ 1 σ 0) (hσ0 : σ 0 = 0)
    (f : S → (A n X x z u).target) (hf0 : f 0 = 0)
    (heq : f =ᶠ[𝓝 0] fun s ↦ (A n X x z u).nonlinear (σ s))
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (e : (A n X x z u).source ≃L[ℝ] (S × P))
    (horbit : (A n X x z u).linearization =
      (((A n X x z u).linearization.comp (fderiv ℝ σ 0)).coprod
        (0 : P →L[ℝ] (A n X x z u).target)).comp e.toContinuousLinearMap)
    (hdim : (Module.finrank ℝ P : ℤ) =
      V5_1.gaugeDimension n X (V5_1.rawConfiguration D K φ F n X x z u))
    (q : {s // f s = 0} → V5_1.NativeModuli D K φ F n X x z)
    (hq : ContinuousAt q ⟨0, hf0⟩) (hq0 : q ⟨0, hf0⟩ = Quotient.mk _ u)
    (hunique : ∃ U ∈ 𝓝 (0 : S), ∀ s ∈ U, ∀ hs : f s = 0,
      q ⟨s, hs⟩ = q ⟨0, hf0⟩ → s = 0)
    (hiso : IsOpen ({Quotient.mk _ u} :
      Set (V5_1.NativeModuli D K φ F n X x z))) :
    V5_1.quotientIndex D K φ F A u = 0 := by
  have hd := native_slice_hasStrictFDerivAt D K φ F (A n X x z u) hreal
    σ hσ hσ0 (ContinuousLinearEquiv.refl ℝ _) f heq
  change HasStrictFDerivAt f
    ((A n X x z u).linearization.comp (fderiv ℝ σ 0)) 0 at hd
  have hiso' := isolated_level_of_isolated_orbit hf0 q hq (by simpa only [hq0] using hiso)
    hunique
  have hi := PolygonFredholm.index_eq_orbit_dimension (A n X x z u).linearization
    ((A n X x z u).linearization.comp (fderiv ℝ σ 0)) e f
    horbit hfred honto hd hiso'
  unfold V5_1.quotientIndex
  rw [hi, hdim, sub_self]

end JainFirst.Floer.V5.Native
