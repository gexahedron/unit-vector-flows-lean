module

public import JainFirst.Floer.V5.Native.Regularity
public import JainFirst.Floer.V5.Native.Regularity2Charts
public import JainFirst.Floer.V5.Native.Regularity2Hamiltonians
public import JainFirst.Floer.V5.Native.Regularity2Representatives
public import JainFirst.Floer.V5.Native.Regularity2Slices
import all JainFirst.Floer.V5_1.Regularity

/-!
# The V5.1 regularity card from actual nonlinear slices

This continuation keeps the exact native target. Smooth slice coordinates and an
equality of nonlinear equations now prove the derivative restriction required by
the original regular-chart bridge. Explicit component rotations give representative
coverage once their preservation of solutions has been established.

The chart parameter still has to be regular, and isolated native orbits still need
genuine local slices of the full gauge dimension. `Regularity2Slices` derives their
index zero from such slices and isolation in the actual native quotient. Countable
extraction of a proposed universal atlas is supplied by `Regularity2Charts`.

No coherent Seidel-consistent parameter family or native weighted nonlinear atlas
is constructed by this bridge. Its remaining hypotheses are explicit below.
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.Floer.V5.Native

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g)
  (K : V5_1.InteriorHamiltonians (E := E)) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (F : FlowData (V := V) (E := E)) (A : V5_1.NativeAnalyticData D K φ F)
  {ι : Type*} {S T : ι → Type*} {P : Type*}
  [∀ j, NormedAddCommGroup (S j)] [∀ j, NormedSpace ℝ (S j)]
  [∀ j, NormedAddCommGroup (T j)] [∀ j, NormedSpace ℝ (T j)]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Exact V5.1 regularity from regular charts whose nonlinear equations are actual native
slice restrictions. The derivative identity and interior representative construction are
proved; rotation invariance, local chart coverage and isolated slice geometry remain open. -/
theorem native_regularity_of_nonlinear_slices
    (f : ∀ j, S j × P → T j) (U : ∀ j, Set (S j × P)) (a : P)
    (hregular : ∀ j, IsRegularParameterOn (f j) (U j) 0 a)
    (hrot : ∀ (n : ℕ) (X : Fin (n + 1) → Option V2.Label) x z
      (u : V5_1.TreeConfiguration D K φ F X x z),
      V5_1.IsTreedSolution D K φ F X x z (interiorRotatedTree u.val))
    (hreal : ∀ n X x z (u : V5_1.NativeConfiguration D K φ F (n + 1) X x z),
      V5_1.GoodRepresentative D K φ F u →
        (A (n + 1) X x z u).Realizes D K φ F x z u)
    (hcover : ∀ n X x z (u : V5_1.NativeConfiguration D K φ F (n + 1) X x z),
      V5_1.GoodRepresentative D K φ F u →
      (IsOpen ({Quotient.mk _ u} : Set (V5_1.NativeModuli D K φ F (n + 1) X x z)) ∨
        V5_1.quotientIndex D K φ F A u = 0 ∨ V5_1.quotientIndex D K φ F A u = 1) →
      ∃ (j : ι) (s : S j), (s, a) ∈ U j ∧ f j (s, a) = 0 ∧
        DifferentiableAt ℝ (f j) (s, a) ∧
        ∃ σ : S j → (A (n + 1) X x z u).source,
          ContDiffAt ℝ 1 σ 0 ∧ σ 0 = 0 ∧
          ∃ t : (A (n + 1) X x z u).target ≃L[ℝ] T j,
            (fun b ↦ f j (s + b, a)) =ᶠ[𝓝 0]
              fun b ↦ t ((A (n + 1) X x z u).nonlinear (σ b)))
    (hisolatedIndex : ∀ n X x z (u : V5_1.NativeConfiguration D K φ F (n + 1) X x z),
      V5_1.GoodRepresentative D K φ F u →
      IsOpen ({Quotient.mk _ u} : Set (V5_1.NativeModuli D K φ F (n + 1) X x z)) →
        V5_1.quotientIndex D K φ F A u = 0) :
    V5_1.Regularity D K φ F A := by
  apply native_regularity_of_regular_charts D K φ F A f U a hregular
    (hasInteriorRepresentatives_of_rotation_preserves_solutions D K φ F hrot)
    _ hisolatedIndex
  intro n X x z u hgood hactive
  obtain ⟨j, s, hsU, hzero, hdiff, σ, hσ, hσ0, t, heq⟩ :=
    hcover n X x z u hgood hactive
  exact ⟨j, s, hsU, hzero, fderiv ℝ σ 0, t,
    native_chart_state_derivative D K φ F (A (n + 1) X x z u)
      (hreal n X x z u hgood) σ hσ hσ0 t (f j) s a hdiff heq⟩

/-- Genuine local orbit slices discharge the isolated-index input of the preceding
bridge. Only geometric slice data, their nonlinear identity, their orbit-coordinate
splitting and local injectivity in the actual quotient are assumed. -/
theorem native_regularity_of_nonlinear_orbit_slices
    [∀ j, CompleteSpace (S j)] {R : ι → Type*}
    [∀ j, NormedAddCommGroup (R j)] [∀ j, NormedSpace ℝ (R j)]
    [∀ j, FiniteDimensional ℝ (R j)]
    (f : ∀ j, S j × P → T j) (U : ∀ j, Set (S j × P)) (a : P)
    (hregular : ∀ j, IsRegularParameterOn (f j) (U j) 0 a)
    (hrot : ∀ (n : ℕ) (X : Fin (n + 1) → Option V2.Label) x z
      (u : V5_1.TreeConfiguration D K φ F X x z),
      V5_1.IsTreedSolution D K φ F X x z (interiorRotatedTree u.val))
    (hreal : ∀ n X x z (u : V5_1.NativeConfiguration D K φ F (n + 1) X x z),
      V5_1.GoodRepresentative D K φ F u →
        (A (n + 1) X x z u).Realizes D K φ F x z u)
    (hfred : ∀ n X x z (u : V5_1.NativeConfiguration D K φ F (n + 1) X x z),
      V5_1.GoodRepresentative D K φ F u →
        (A (n + 1) X x z u).linearization.IsFredholm)
    (hcover : ∀ n X x z (u : V5_1.NativeConfiguration D K φ F (n + 1) X x z),
      V5_1.GoodRepresentative D K φ F u →
      (IsOpen ({Quotient.mk _ u} : Set (V5_1.NativeModuli D K φ F (n + 1) X x z)) ∨
        V5_1.quotientIndex D K φ F A u = 0 ∨ V5_1.quotientIndex D K φ F A u = 1) →
      ∃ (j : ι) (s : S j), (s, a) ∈ U j ∧ f j (s, a) = 0 ∧
        DifferentiableAt ℝ (f j) (s, a) ∧
        ∃ σ : S j → (A (n + 1) X x z u).source,
          ContDiffAt ℝ 1 σ 0 ∧ σ 0 = 0 ∧
          ∃ t : (A (n + 1) X x z u).target ≃L[ℝ] T j,
            (fun b ↦ f j (s + b, a)) =ᶠ[𝓝 0]
              fun b ↦ t ((A (n + 1) X x z u).nonlinear (σ b)))
    (hslices : ∀ n X x z (u : V5_1.NativeConfiguration D K φ F (n + 1) X x z),
      V5_1.GoodRepresentative D K φ F u →
      IsOpen ({Quotient.mk _ u} : Set (V5_1.NativeModuli D K φ F (n + 1) X x z)) →
      ∃ (j : ι) (σ : S j → (A (n + 1) X x z u).source),
        ContDiffAt ℝ 1 σ 0 ∧ σ 0 = 0 ∧
        ∃ g : S j → (A (n + 1) X x z u).target,
          ∃ hg0 : g 0 = 0,
            g =ᶠ[𝓝 0] (fun b ↦ (A (n + 1) X x z u).nonlinear (σ b)) ∧
            ∃ e : (A (n + 1) X x z u).source ≃L[ℝ] (S j × R j),
              (A (n + 1) X x z u).linearization =
                (((A (n + 1) X x z u).linearization.comp (fderiv ℝ σ 0)).coprod
                  (0 : R j →L[ℝ] (A (n + 1) X x z u).target)).comp
                    e.toContinuousLinearMap ∧
              (Module.finrank ℝ (R j) : ℤ) = V5_1.gaugeDimension (n + 1) X
                (V5_1.rawConfiguration D K φ F (n + 1) X x z u) ∧
              ∃ q : {b // g b = 0} → V5_1.NativeModuli D K φ F (n + 1) X x z,
                ContinuousAt q ⟨0, hg0⟩ ∧ q ⟨0, hg0⟩ = Quotient.mk _ u ∧
                ∃ W ∈ 𝓝 (0 : S j), ∀ b ∈ W, ∀ hb : g b = 0,
                  q ⟨b, hb⟩ = q ⟨0, hg0⟩ → b = 0) :
    V5_1.Regularity D K φ F A := by
  have honto n X x z (u : V5_1.NativeConfiguration D K φ F (n + 1) X x z)
      (hgood : V5_1.GoodRepresentative D K φ F u)
      (hactive : IsOpen ({Quotient.mk _ u} :
        Set (V5_1.NativeModuli D K φ F (n + 1) X x z)) ∨
        V5_1.quotientIndex D K φ F A u = 0 ∨ V5_1.quotientIndex D K φ F A u = 1) :
      Surjective (A (n + 1) X x z u).linearization := by
    obtain ⟨j, s, hsU, hzero, hdiff, σ, hσ, hσ0, t, heq⟩ :=
      hcover n X x z u hgood hactive
    have hd := native_chart_state_derivative D K φ F (A (n + 1) X x z u)
      (hreal n X x z u hgood) σ hσ hσ0 t (f j) s a hdiff heq
    intro y
    obtain ⟨b, hb⟩ := (isRegularParameterOn_iff.1 (hregular j)) s hsU hzero (t y)
    refine ⟨fderiv ℝ σ 0 b, t.injective ?_⟩
    rw [hd] at hb
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using hb
  apply native_regularity_of_nonlinear_slices D K φ F A f U a
    hregular hrot hreal hcover
  intro n X x z u hgood hiso
  obtain ⟨j, σ, hσ, hσ0, g, hg0, heq, e, horbit, hdim, q, hq, hq0, huniq⟩ :=
    hslices n X x z u hgood hiso
  exact native_quotientIndex_eq_zero_of_isolated_slice D K φ F A u
    (hreal n X x z u hgood) (hfred n X x z u hgood)
    (honto n X x z u hgood (Or.inl hiso)) σ hσ hσ0 g hg0 heq e horbit hdim
    q hq hq0 huniq hiso

end JainFirst.Floer.V5.Native
