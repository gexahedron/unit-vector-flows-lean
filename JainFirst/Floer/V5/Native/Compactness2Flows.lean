module

public import JainFirst.Floer.V5.FlowTails
public import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import all JainFirst.Floer.V5.FlowFiniteEdges
import all JainFirst.Floer.V5.FlowMorseBreaking
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Sequences

/-!
# Simultaneous compactification of native finite-edge parameters

One strict subsequence simultaneously records every edge length in `[0, ∞]`
and every initial point in its actual compact brane parameter manifold. Finite
lengths give uniform limits of the whole prescribed nonautonomous flow paths;
length zero gives constant paths. Infinite lengths escape to `+∞` in the original
real time coordinate. No independently chosen flow family is substituted.

The existing pure-flow breaking and exact-tail results remain the tools for
infinite edges. Extracting their full broken limits with varying disc endpoints
is not asserted by this parameter compactness theorem.
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Floer.V5_1.NativeCompactness

open V5

variable {V E : Type} [Fintype V] [Fintype E]
  {F : FlowData (V := V) (E := E)}

local instance (A : V2.Label) : CompactSpace (pureFlowModel V E A) :=
  inferInstanceAs (CompactSpace (braneSpace V E A))

local instance (A : V2.Label) : T2Space (pureFlowModel V E A) :=
  inferInstanceAs (T2Space (braneSpace V E A))

/-- The nonnegative-length input of edge parameter compactness is already a
consequence of the actual native tree equations and validity of its shape. -/
theorem native_length_nonneg {G : Graph V E} {g : TorusPlacement E}
    {D : HybridFloerGeometry G g} {K : InteriorHamiltonians (E := E)}
    {φ : ∀ v, Fin 3 ≃ G.Incident v} {n : ℕ}
    {X : Fin (n + 1) → Option V2.Label}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    (u : TreeConfiguration D K φ F X x z) (p : u.val.shape.Port) :
    0 ≤ u.val.length p := by
  rcases u.property with ⟨hshape, -, -, -, hlength, -, -, hattach, -, -⟩
  rcases p with ⟨v, i⟩
  by_cases hi : i = 0
  · subst i
    by_cases hv : v = 0
    · rw [hlength ⟨v, 0⟩ (Or.inr hv)]
    · rcases hshape with ⟨-, -, -, -, -, hparent, -, -, -, -, -⟩
      obtain ⟨w, j, hp, -⟩ := hparent v hv
      exact (hattach v w j hp).2.1.le
  · rw [hlength ⟨v, i⟩ (Or.inl hi)]

/-- All edge lengths and all initial points of a fixed native tree have one
simultaneous convergent subsequence. Every finite edge converges as an entire
ambient path; every zero-length limit is the diagonal; infinite edges have
diverging actual real lengths. Only smoothness and nonnegative lengths are assumed. -/
theorem exists_subseq_all_edge_parameters (hF : SmoothFlows F)
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (g : TorusPlacement E)
    (n : ℕ) (X : Fin (n + 1) → Option V2.Label) (S : TreedShape n)
    (r : ℕ → S.Port → ℝ) (hr : ∀ k p, 0 ≤ r k p)
    (a : ℕ → ∀ p : S.Port, braneSpace V E (V2.decoration (S.left X p))) :
    ∃ (σ : ℕ → ℕ) (length : S.Port → ℝ≥0∞)
      (b : ∀ p : S.Port, braneSpace V E (V2.decoration (S.left X p))),
      StrictMono σ ∧
      (∀ p, Tendsto (fun k ↦ ENNReal.ofReal (r (σ k) p)) atTop (𝓝 (length p))) ∧
      (∀ p, Tendsto (fun k ↦ a (σ k) p) atTop (𝓝 (b p))) ∧
      (∀ p, length p ≠ ⊤ →
        Tendsto (fun k ↦ r (σ k) p) atTop (𝓝 (length p).toReal) ∧
        Tendsto (fun k ↦ hF.finiteEdgePath G φ g n X S p (r (σ k) p) (a (σ k) p))
          atTop (𝓝 (hF.finiteEdgePath G φ g n X S p (length p).toReal (b p)))) ∧
      (∀ p, length p = 0 →
        Tendsto (fun k ↦ hF.finiteEdgePath G φ g n X S p (r (σ k) p) (a (σ k) p))
          atTop (𝓝 (ContinuousMap.const ChordInterval (placedParam G φ g _ (b p))))) ∧
      ∀ p, length p = ⊤ → Tendsto (fun k ↦ r (σ k) p) atTop atTop := by
  let : ∀ p : S.Port,
      FirstCountableTopology (braneSpace V E (V2.decoration (S.left X p))) := fun p ↦ by
    cases V2.decoration (S.left X p) <;> dsimp [braneSpace] <;> infer_instance
  let record (k : ℕ) : (S.Port → ℝ≥0∞) ×
      (∀ p : S.Port, braneSpace V E (V2.decoration (S.left X p))) :=
    (fun p ↦ ENNReal.ofReal (r k p), a k)
  obtain ⟨⟨length, b⟩, σ, hσ, hlim⟩ := CompactSpace.tendsto_subseq record
  change Tendsto (fun k ↦ ((fun p ↦ ENNReal.ofReal (r (σ k) p)), a (σ k))) atTop
    (𝓝 (length, b)) at hlim
  have hlens : Tendsto (fun k ↦ fun p : S.Port ↦ ENNReal.ofReal (r (σ k) p)) atTop
      (𝓝 length) := hlim.fst_nhds
  have hlength p : Tendsto (fun k ↦ ENNReal.ofReal (r (σ k) p)) atTop (𝓝 (length p)) :=
    ((continuous_apply p).tendsto length).comp hlens
  have hpoint p : Tendsto (fun k ↦ a (σ k) p) atTop (𝓝 (b p)) :=
    ((continuous_apply p).tendsto b).comp hlim.snd_nhds
  have hfinite p (hp : length p ≠ ⊤) :
      Tendsto (fun k ↦ r (σ k) p) atTop (𝓝 (length p).toReal) := by
    have h := (ENNReal.tendsto_toReal hp).comp (hlength p)
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (hr _ p)] using h
  refine ⟨σ, length, b, hσ, hlength, hpoint, fun p hp ↦ ⟨hfinite p hp, ?_⟩,
    fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · exact ((hF.continuous_finiteEdgePath G φ g n X S p).tendsto
      ((length p).toReal, b p)).comp ((hfinite p hp).prodMk_nhds (hpoint p))
  · have hl : Tendsto (fun k ↦ r (σ k) p) atTop (𝓝 0) := by
      simpa only [hp, ENNReal.toReal_zero] using hfinite p (by simp [hp])
    exact hF.tendsto_finiteEdgePath_zero G φ g n X S p hl (hpoint p)
  · apply ENNReal.tendsto_ofReal_nhds_top.1
    simpa only [hp] using hlength p

/-- An infinite native edge has an actual initial half-level on a strict
subsequence. It solves the prescribed nonautonomous evolution, is approached
locally uniformly on all finite time windows, and converges to a genuine Morse
critical point. Further outgoing broken levels remain a separate extraction. -/
theorem exists_initial_level_of_infinite_edge {G : Graph V E} {g : TorusPlacement E}
    {D : HybridFloerGeometry G g} (hF : SmoothFlows F) (hM : MorseFlows D F)
    (hC : FlowCoherence F) (φ : ∀ v, Fin 3 ≃ G.Incident v) (n : ℕ)
    (X : Fin (n + 1) → Option V2.Label) (S : TreedShape n) (p : S.Port)
    (hm : IsMorse (braneModel V E (V2.decoration (S.left X p)))
      (D.morse.function (V2.decoration (S.left X p))))
    (hX : IsAdaptedPseudoGradient (pureModelFunction D.morse (V2.decoration (S.left X p)))
      (pureModelVector F (V2.decoration (S.left X p))))
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (a : ℕ → braneSpace V E (V2.decoration (S.left X p))) :
    ∃ (σ : ℕ → ℕ) (b q : braneSpace V E (V2.decoration (S.left X p))),
      StrictMono σ ∧ Tendsto (a ∘ σ) atTop (𝓝 b) ∧
      mfderiv (braneModel V E (V2.decoration (S.left X p))) 𝓘(ℝ)
        (D.morse.function (V2.decoration (S.left X p))) q = 0 ∧
      TendstoLocallyUniformly
        (fun k t ↦ placedParam G φ g _ (edgeFlow F n X S p 0 t (a (σ k))))
        (fun t ↦ placedParam G φ g _ (edgeFlow F n X S p 0 t b)) atTop ∧
      Tendsto (fun t ↦ edgeFlow F n X S p 0 t b) atTop (𝓝 q) ∧
      ∀ T : ℝ, ∀ᶠ k in atTop, ∀ t ∈ Icc (0 : ℝ) T, t ≤ r (σ k) := by
  let : FirstCountableTopology (braneSpace V E (V2.decoration (S.left X p))) := by
    cases V2.decoration (S.left X p) <;> dsimp [braneSpace] <;> infer_instance
  obtain ⟨b, σ, hσ, hb⟩ := CompactSpace.tendsto_subseq a
  obtain ⟨R, hR, htail⟩ := hF.exists_edgeFlow_pureSupport_tail hM hC n X S p hX
  obtain ⟨q, hq, hqflow⟩ := hX.exists_tendsto_atTop (modelFunction_isMorse hm)
    (edgeFlow F n X S p 0 R b)
  have hqflow' : Tendsto (fun t ↦ pureSupportFlow hX t (edgeFlow F n X S p 0 R b))
      atTop (𝓝 q) := hqflow
  have hcrit : mfderiv (braneModel V E (V2.decoration (S.left X p))) 𝓘(ℝ)
      (D.morse.function (V2.decoration (S.left X p))) q = 0 :=
    (BoundarylessModel.mfderiv_source_eq_zero_iff _ _ _ q).1 hq
  have hlocal : TendstoLocallyUniformly
      (fun k t ↦ placedParam G φ g _ (edgeFlow F n X S p 0 t (a (σ k))))
      (fun t ↦ placedParam G φ g _ (edgeFlow F n X S p 0 t b)) atTop := by
    apply tendstoLocallyUniformly_of_forall_continuousAt (q := b) ?_ hb
    intro t
    exact ((contMDiff_placedParam G φ g _).continuous.comp
      ((hF.contMDiff_edgeFlow n X S p).continuous.comp
        ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))).continuousAt
  have hq' : Tendsto (fun t ↦ edgeFlow F n X S p 0 t b) atTop (𝓝 q) := by
    have ht := hqflow'.comp (tendsto_atTop_add_const_right atTop (-R) tendsto_id)
    change Tendsto (fun t ↦ pureSupportFlow hX (t - R) (edgeFlow F n X S p 0 R b))
      atTop (𝓝 q) at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop R] with t ht
    have h := htail (t - R) (sub_nonneg.2 ht) b
    simpa only [add_sub_cancel] using h.symm
  refine ⟨σ, b, q, hσ, hb, hcrit, hlocal, hq', fun T ↦ ?_⟩
  exact ((hr.comp hσ.tendsto_atTop).eventually (eventually_ge_atTop T)).mono
    (fun k hk t ht ↦ ht.2.trans hk)

end JainFirst.Floer.V5_1.NativeCompactness
