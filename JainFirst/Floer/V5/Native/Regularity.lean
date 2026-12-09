module

public import JainFirst.Floer.V5.Native.RegularityGhosts
public import JainFirst.Floer.V5.Native.RegularityHamiltonian
public import JainFirst.Floer.V5.Native.RegularityUniversal
public import JainFirst.Floer.V5_1.Regularity
import all JainFirst.Floer.V5_1.Regularity

/-!
# Passage from regular universal charts to the V5.1 native regularity card

The conclusion below is exactly `V5_1.Regularity`. Its interior marked-domain
representatives are covered by actual universal equations with exact restrictions
of the native derivatives. Coverage is needed only for isolated or
quotient-index-zero/one solutions, after moving off the artificial output-angle cut.
The state map may be an infinitesimal slice inclusion; it need not be surjective.
In particular, no surjectivity is required at arbitrary higher-dimensional strata.

`RegularityUniversal` supplies regular parameters for completed polygon charts under
its precise analytic hypotheses. Neither that theorem nor the bridge here constructs
the native weighted chart family, a coherent global (K,J) parameter space, or the
finite-dimensional orbit slices needed for the isolated-index assertion. Thus the
`native_regularity` card remains open until those displayed inputs are discharged.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V5.Native

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g)
  (K : V5_1.InteriorHamiltonians (E := E)) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (F : FlowData (V := V) (E := E)) (A : V5_1.NativeAnalyticData D K φ F)
  {ι : Type*} {S T : ι → Type*} {P : Type*}
  [∀ j, NormedAddCommGroup (S j)] [∀ j, NormedSpace ℝ (S j)]
  [∀ j, NormedAddCommGroup (T j)] [∀ j, NormedSpace ℝ (T j)]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The exact native regularity card follows from regular universal charts, coverage of
interior representatives with exact derivative restrictions, and isolated-orbit index zero.
Representative coverage includes every isolated orbit, including those on the angle cut. -/
theorem native_regularity_of_regular_charts
    (f : ∀ j, S j × P → T j) (U : ∀ j, Set (S j × P)) (a : P)
    (hregular : ∀ j, IsRegularParameterOn (f j) (U j) 0 a)
    (hrepresentatives : V5_1.HasInteriorRepresentatives D K φ F)
    (hcover : ∀ n X x z (u : V5_1.NativeConfiguration D K φ F (n + 1) X x z),
      V5_1.GoodRepresentative D K φ F u →
      (IsOpen ({Quotient.mk _ u} : Set (V5_1.NativeModuli D K φ F (n + 1) X x z)) ∨
        V5_1.quotientIndex D K φ F A u = 0 ∨ V5_1.quotientIndex D K φ F A u = 1) →
      ∃ (j : ι) (s : S j), (s, a) ∈ U j ∧ f j (s, a) = 0 ∧
        ∃ e : S j →L[ℝ] (A (n + 1) X x z u).source,
        ∃ t : (A (n + 1) X x z u).target ≃L[ℝ] T j,
          (fderiv ℝ (f j) (s, a)).comp (ContinuousLinearMap.inl ℝ (S j) P) =
            t.toContinuousLinearMap.comp
              ((A (n + 1) X x z u).linearization.comp e))
    (hisolatedIndex : ∀ n X x z (u : V5_1.NativeConfiguration D K φ F (n + 1) X x z),
      V5_1.GoodRepresentative D K φ F u →
      IsOpen ({Quotient.mk _ u} : Set (V5_1.NativeModuli D K φ F (n + 1) X x z)) →
        V5_1.quotientIndex D K φ F A u = 0) :
    V5_1.Regularity D K φ F A := by
  have hs : ∀ n X x z (u : V5_1.NativeConfiguration D K φ F (n + 1) X x z),
      V5_1.GoodRepresentative D K φ F u →
      (IsOpen ({Quotient.mk _ u} : Set (V5_1.NativeModuli D K φ F (n + 1) X x z)) ∨
        V5_1.quotientIndex D K φ F A u = 0 ∨ V5_1.quotientIndex D K φ F A u = 1) →
      Surjective (A (n + 1) X x z u).linearization := by
    intro n X x z u hgood hactive
    obtain ⟨j, s, hsU, hzero, e, t, hD⟩ := hcover n X x z u hgood hactive
    intro y
    obtain ⟨b, hb⟩ := (isRegularParameterOn_iff.1 (hregular j)) s hsU hzero (t y)
    refine ⟨e b, t.injective ?_⟩
    rw [hD] at hb
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using hb
  unfold V5_1.HasInteriorRepresentatives at hrepresentatives
  refine ⟨?_, ?_⟩
  · intro n X x z q hq
    obtain ⟨u, hgood, hu⟩ := hrepresentatives n X x z q
    have hiso : IsOpen
        ({Quotient.mk _ u} : Set (V5_1.NativeModuli D K φ F (n + 1) X x z)) := by
      rw [hu]
      exact hq
    exact ⟨u, hu, hgood, hs n X x z u hgood (Or.inl hiso),
      hisolatedIndex n X x z u hgood hiso⟩
  · intro n X x z u hgood hindex
    exact hs n X x z u hgood (Or.inr hindex)

end JainFirst.Floer.V5.Native
