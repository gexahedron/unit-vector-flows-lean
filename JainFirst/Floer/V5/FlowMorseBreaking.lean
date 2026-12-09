module

public import JainFirst.Floer.V5.FlowCoherentData
public import TauCeti.Geometry.Manifold.Morse.Gluing.Compactification
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.ModelTransport
public import TauCeti.Geometry.Manifold.Flow.Diffeomorph
import all TauCeti.Geometry.Manifold.ModelTransport.Boundaryless
import all JainFirst.Floer.V5.Geometry
import all JainFirst.Floer.V5.GeometricPremises
import all JainFirst.Floer.V5.TreedDisks
import all JainFirst.Floer.V2.GraphCountConstruction

/-!
# Breaking and gluing of the actual pure fields on brane supports

Tau Ceti proves compactness and gluing for adapted Morse--Smale pseudo-gradients on
self-modelled manifolds. Boundaryless model transport applies those results to the
actual compact brane parameter manifolds, with the same pure field and Morse function.
The transported flow solves the original pure ODE, and its critical points and Morse
indices are the original ones.

Adaptedness and the Morse--Smale condition are explicit open hypotheses. They do not
follow from `MorseFlows`. The gluing statements here concern pure flow components.
Gluing their incidence constraints with discs still requires the joint evaluation
transversality and a native fibre-product chart.
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V5

variable {V E : Type} [Fintype V] [Fintype E]

/-- The canonical self-modelled copy of an actual brane parameter manifold. -/
abbrev pureFlowModel (V E : Type) [Fintype V] [Fintype E] (A : V2.Label) :=
  BoundarylessModel (braneModel V E A) (braneSpace V E A)

local instance (A : V2.Label) : CompactSpace (pureFlowModel V E A) :=
  inferInstanceAs (CompactSpace (braneSpace V E A))

local instance (A : V2.Label) : T2Space (pureFlowModel V E A) :=
  inferInstanceAs (T2Space (braneSpace V E A))

/-- The same Morse function on the canonical self-modelled copy. -/
def pureModelFunction (m : MorseData V E) (A : V2.Label) : pureFlowModel V E A → ℝ :=
  m.function A ∘ (BoundarylessModel.homeomorph (braneModel V E A) (braneSpace V E A)).symm

/-- The actual pure field on a support, with its canonical decoration made explicit. -/
def pureSupportVector (F : FlowData (V := V) (E := E)) (A : V2.Label) :
    (a : braneSpace V E A) → TangentSpace (braneModel V E A) a :=
  F.pure (some A)

/-- The canonical model transport of the actual pure support field. -/
def pureModelVector (F : FlowData (V := V) (E := E)) (A : V2.Label) :
    (a : pureFlowModel V E A) → TangentSpace 𝓘(ℝ, braneModelSpace V E A) a :=
  BoundarylessModel.transportVectorField (braneModel V E A) (pureSupportVector F A)

variable {m : MorseData V E} {F : FlowData (V := V) (E := E)} {A : V2.Label}

/-- The flow on the original parameter space, using its identical underlying topology.
Adaptedness is an explicit hypothesis, not a field of the coordinate data. -/
def pureSupportFlow
    (hX : IsAdaptedPseudoGradient (pureModelFunction m A) (pureModelVector F A)) :
    Flow ℝ (braneSpace V E A) := hX.flow

private theorem modelFunction_isMorse (hm : IsMorse (braneModel V E A) (m.function A)) :
    IsMorse 𝓘(ℝ, braneModelSpace V E A) (pureModelFunction m A) :=
  (BoundarylessModel.isMorse_iff (braneModel V E A) (m.function A)).2 hm

/-- The flow used in the breaking and gluing theorems solves the SAME native pure ODE. -/
theorem isMIntegralCurve_pureSupportFlow
    (hX : IsAdaptedPseudoGradient (pureModelFunction m A) (pureModelVector F A))
    (a : braneSpace V E A) :
    IsMIntegralCurve (fun t ↦ pureSupportFlow hX t a) (pureSupportVector F A) := by
  let e := BoundarylessModel.diffeomorph (braneModel V E A) (M := braneSpace V E A) ∞
  have hpush (a : braneSpace V E A) :
      mfderiv (braneModel V E A) 𝓘(ℝ, braneModelSpace V E A) e a
        (pureSupportVector F A a) = pureModelVector F A (e a) := by
    exact (BoundarylessModel.transportVectorField_apply
      (braneModel V E A) (pureSupportVector F A) a).symm
  have h := (hX.isMIntegralCurve_flow a).isMIntegralCurveOn univ
  have hback := h.map_of_mfderiv_eq (fun _ _ ↦ e.symm.mdifferentiable (by simp) _)
    (fun _ _ ↦ e.mfderiv_symm_apply_eq_of_mfderiv_apply_eq (by simp) hpush _)
  apply isMIntegralCurve_iff_isMIntegralCurveOn.2
  simpa only [e, BoundarylessModel.coe_diffeomorph_symm, Function.comp_def, id_eq,
    BoundarylessModel.homeomorph_symm_apply, pureSupportFlow] using hback

/-- The transported Morse flow is the actual maximal flow of the original pure field.
This identifies the flow in the gluing theorems with the flow appearing in native tails. -/
theorem pureSupportFlow_eq_flowOf (hF : SmoothFlows F)
    (hX : IsAdaptedPseudoGradient (pureModelFunction m A) (pureModelVector F A))
    (t : ℝ) (a : braneSpace V E A) :
    flowOf (pureSupportVector F A) t a = pureSupportFlow hX t a := by
  have hsmooth : ContMDiff (braneModel V E A) (braneModel V E A).tangent 1
      (fun a ↦ (⟨a, pureSupportVector F A a⟩ :
        TangentBundle (braneModel V E A) (braneSpace V E A))) := by
    simpa only [pureSupportVector, V2.decoration] using
      (hF.1 (some A)).of_le (m := 1) (by simp)
  have h := IsMIntegralCurveOn.eqOn_maximalIntegralCurve
    hsmooth
    ((isMIntegralCurve_pureSupportFlow hX a).isMIntegralCurveOn
      (Ioo (-|t| - 1) (|t| + 1)))
    (show (0 : ℝ) ∈ Ioo (-|t| - 1) (|t| + 1) by
      constructor <;> linarith [abs_nonneg t]) (Flow.map_zero_apply (pureSupportFlow hX) a)
  simpa only [flowOf_apply] using h
    (show t ∈ Ioo (-|t| - 1) (|t| + 1) by
      constructor <;> linarith [neg_abs_le t, le_abs_self t])

/-- A sequence of actual pure trajectories has a subsequence with a finite broken
limit. The time gaps diverge, all intermediate points are actual Morse critical points,
and the number of components is bounded by the drop of the original Morse index. -/
theorem exists_subseq_pureFlow_broken
    (hm : IsMorse (braneModel V E A) (m.function A))
    (hX : IsAdaptedPseudoGradient (pureModelFunction m A) (pureModelVector F A))
    (hMS : hX.IsMorseSmale) {p r : braneSpace V E A} (u : ℕ → braneSpace V E A)
    (hu : ∀ j, u j ∈ (pureSupportFlow hX).unstableSet p ∩
      (pureSupportFlow hX).stableSet r) :
    ∃ (k : ℕ) (x : Fin (k + 1) → braneSpace V E A) (z : Fin k → braneSpace V E A)
      (s : Fin k → ℕ → ℝ) (n : ℕ → ℕ),
      StrictMono n ∧ x 0 = p ∧ x (Fin.last k) = r ∧
      (∀ i, mfderiv (braneModel V E A) 𝓘(ℝ) (m.function A) (x i) = 0) ∧
      StrictAnti (fun i ↦ manifoldMorseIndex (braneModel V E A) (m.function A) (x i)) ∧
      (∀ i, z i ∈ (pureSupportFlow hX).unstableSet (x i.castSucc) ∩
        (pureSupportFlow hX).stableSet (x i.succ)) ∧
      (∀ i i', i < i' → Tendsto (fun j ↦ s i' j - s i j) atTop atTop) ∧
      (∀ i, Tendsto (fun j ↦ pureSupportFlow hX (s i j) (u (n j))) atTop (𝓝 (z i))) ∧
      k + manifoldMorseIndex (braneModel V E A) (m.function A) r ≤
        manifoldMorseIndex (braneModel V E A) (m.function A) p := by
  obtain ⟨k, x, z, s, n, hn, hx0, hxk, hcrit, hind, hz, hgap, hlim⟩ :=
    hMS.exists_subseq_tendsto_broken (modelFunction_isMorse hm) u hu
  have hind' : StrictAnti (fun i ↦
      manifoldMorseIndex (braneModel V E A) (m.function A) (x i)) := by
    simpa only [pureModelFunction, BoundarylessModel.manifoldMorseIndex_eq,
      BoundarylessModel.homeomorph_symm_apply] using hind
  refine ⟨k, x, z, s, n, hn, hx0, hxk, ?_, hind', hz, hgap, hlim, ?_⟩
  · intro i
    exact (BoundarylessModel.mfderiv_source_eq_zero_iff (braneModel V E A) 𝓘(ℝ)
      (m.function A) (x i)).1 (hcrit i)
  · have hne (j : Fin k) : x j.castSucc ≠ x j.succ := fun hj ↦
      (hind' (show j.castSucc < j.succ from Fin.castSucc_lt_succ)).ne'
        (congrArg (manifoldMorseIndex (braneModel V E A) (m.function A)) hj)
    have hb := hMS.add_manifoldMorseIndex_le_of_chain (modelFunction_isMorse hm)
      hx0 hxk hne hz
    simpa only [pureModelFunction, BoundarylessModel.manifoldMorseIndex_eq,
      BoundarylessModel.homeomorph_symm_apply] using hb

/-- Finitely many prescribed pure components can be glued through any chosen
neighbourhoods. This is a theorem about the actual pure field; disc incidence constraints
are additional conditions and are not asserted by this result. -/
theorem exists_pureFlow_gluing
    (hm : IsMorse (braneModel V E A) (m.function A))
    (hX : IsAdaptedPseudoGradient (pureModelFunction m A) (pureModelVector F A))
    (hMS : hX.IsMorseSmale) {k : ℕ} {x : Fin (k + 2) → braneSpace V E A}
    {z : Fin (k + 1) → braneSpace V E A}
    (hne : ∀ j : Fin (k + 1), x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin (k + 1), z j ∈ (pureSupportFlow hX).unstableSet (x j.castSucc) ∩
      (pureSupportFlow hX).stableSet (x j.succ))
    {N : Fin (k + 1) → Set (braneSpace V E A)} (hN : ∀ j, N j ∈ 𝓝 (z j)) :
    ∃ a ∈ (pureSupportFlow hX).unstableSet (x 0) ∩
        (pureSupportFlow hX).stableSet (x (Fin.last (k + 1))),
      ∃ s : Fin (k + 1) → ℝ, ∀ j, pureSupportFlow hX (s j) a ∈ N j :=
  hMS.exists_mem_unstableSet_inter_stableSet_forall_flow_mem
    (modelFunction_isMorse hm) hne hz hN

/-- At a once-broken pure trajectory of successive index drops one, gluing gives an
actual half-interval neighbourhood. The neighbourhood inclusion supplies local
surjectivity, and the homeomorphism supplies uniqueness of the gluing parameter. -/
theorem exists_pureFlow_gluing_collar
    (hm : IsMorse (braneModel V E A) (m.function A))
    (hX : IsAdaptedPseudoGradient (pureModelFunction m A) (pureModelVector F A))
    (hMS : hX.IsMorseSmale) {p q r a b : braneSpace V E A}
    (hpq : manifoldMorseIndex (braneModel V E A) (m.function A) p =
      manifoldMorseIndex (braneModel V E A) (m.function A) q + 1)
    (hqr : manifoldMorseIndex (braneModel V E A) (m.function A) q =
      manifoldMorseIndex (braneModel V E A) (m.function A) r + 1)
    (ha : a ∈ (pureSupportFlow hX).unstableSet p ∩ (pureSupportFlow hX).stableSet q)
    (hb : b ∈ (pureSupportFlow hX).unstableSet q ∩ (pureSupportFlow hX).stableSet r) :
    ∃ (N : Set (braneSpace V E A × braneSpace V E A)) (δ : ℝ) (hδ : 0 < δ)
      (e : Ico (0 : ℝ) δ ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hδ⟩ : braneSpace V E A × braneSpace V E A) = (a, b) ∧
      N ⊆ insert (a, b) {w | w.1 ∈ (pureSupportFlow hX).unstableSet p ∩
        (pureSupportFlow hX).stableSet r ∧ m.function A w.1 = m.function A a ∧
        m.function A w.2 = m.function A b ∧ ∃ t, pureSupportFlow hX t w.1 = w.2} ∧
      N ∈ 𝓝[insert (a, b) {w | w.1 ∈ (pureSupportFlow hX).unstableSet p ∩
        (pureSupportFlow hX).stableSet r ∧ m.function A w.1 = m.function A a ∧
        m.function A w.2 = m.function A b ∧ ∃ t, pureSupportFlow hX t w.1 = w.2}] (a, b) := by
  have hpq' : manifoldMorseIndex 𝓘(ℝ, braneModelSpace V E A) (pureModelFunction m A) p =
      manifoldMorseIndex 𝓘(ℝ, braneModelSpace V E A) (pureModelFunction m A) q + 1 := by
    simpa only [pureModelFunction, BoundarylessModel.manifoldMorseIndex_eq,
      BoundarylessModel.homeomorph_symm_apply] using hpq
  have hqr' : manifoldMorseIndex 𝓘(ℝ, braneModelSpace V E A) (pureModelFunction m A) q =
      manifoldMorseIndex 𝓘(ℝ, braneModelSpace V E A) (pureModelFunction m A) r + 1 := by
    simpa only [pureModelFunction, BoundarylessModel.manifoldMorseIndex_eq,
      BoundarylessModel.homeomorph_symm_apply] using hqr
  exact hMS.exists_homeomorph_Ico_of_mem_unstableSet_inter_stableSet
    (modelFunction_isMorse hm) hpq' hqr' ha hb

end JainFirst.Floer.V5
