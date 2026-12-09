module

public import JainFirst.Floer.V5.FlowTails
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
import all JainFirst.Floer.V5.Geometry
import all JainFirst.Floer.V5.FlowMorseBreaking
import all JainFirst.Floer.V5.TreedDisks
import all JainFirst.Floer.V5_1.Native
import all JainFirst.Floer.V5_1.FlowCoherence
import all JainFirst.Floer.V4.Cards.Generators2Branes

/-!
# Critical limits of the actual native pure trajectories

The native equation records its ends through a continuous ambient compactification.
The actual placed parameter maps are embeddings, so these ambient limits imply
limits in the original brane parameter manifold. ODE uniqueness then identifies
the trajectory with the same pure support flow used in FLOW's breaking theorem.
In particular stable/unstable membership is proved from the native solution equation.

Adaptedness of the same pure field and smoothness of the flow family remain explicit
premises. MOR2 constructs both on a common coherent datum. No Morse--Smale or disc
incidence conclusion is inferred here.
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V5

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : TorusPlacement E}

/-- Each actual placed brane parameter map is a topological embedding, for every
smooth torus placement. Thus ambient convergence detects parameter convergence. -/
theorem isEmbedding_placedParam (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (g : TorusPlacement E) (A : V2.Label) :
    Topology.IsEmbedding (placedParam G φ g A) := by
  cases A with
  | vertex => exact V4.isEmbedding_vertexBraneParam G φ
  | edge => exact V4.isEmbedding_edgeBraneParam
  | torus => exact g.toHomeomorph.isEmbedding.comp V4.isEmbedding_torusBraneParam

private theorem log_sigmoid_ratio (s : ℝ) :
    Real.log (Real.sigmoid s / (1 - Real.sigmoid s)) = s := by
  have hpos : 0 < 1 + Real.exp (-s) := by positivity
  have heq : Real.sigmoid s / (1 - Real.sigmoid s) = (Real.exp (-s))⁻¹ := by
    rw [Real.sigmoid_def]
    field_simp [ne_of_gt hpos, Real.exp_ne_zero]
    ring
  rw [heq, Real.log_inv, Real.log_exp, neg_neg]

variable (D : HybridFloerGeometry G g) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {F : FlowData (V := V) (E := E)}
  {X Y : Option V2.Label} (hXY : V2.decoration X = V2.decoration Y)
  {p q : Critical D.morse (V2.decoration X)}
  {u : PureMap (V := V) (E := E) X Y}

/-- The critical endpoints in a native pure solution are genuine limits in the
brane parameter manifold, with the orientation prescribed by its compactification. -/
theorem IsPureSolution.tendsto_ends
    (hu : IsPureSolution D φ F X Y (.inl ⟨q, hXY⟩) (.inl ⟨p, hXY⟩) u) :
    Tendsto u.trajectory atBot (𝓝 p.val) ∧ Tendsto u.trajectory atTop (𝓝 q.val) := by
  rcases hu with ⟨-, -, -, -, hzero, hone, hpath, -⟩
  have heq (s : ℝ) : u.path (unitInterval.sigmoid s) =
      placedParam G φ g _ (u.trajectory s) := by
    rw [hpath _ ⟨Real.sigmoid_pos s, Real.sigmoid_lt_one s⟩]
    exact congrArg (fun t ↦ placedParam G φ g _ (u.trajectory t)) (log_sigmoid_ratio s)
  have hp := (u.path.continuous.tendsto 0).comp unitInterval.tendsto_sigmoid_atBot
  have hq := (u.path.continuous.tendsto 1).comp unitInterval.tendsto_sigmoid_atTop
  rw [(isEmbedding_placedParam G φ g _).tendsto_nhds_iff,
    (isEmbedding_placedParam G φ g _).tendsto_nhds_iff]
  constructor
  · simpa only [comp_def, heq, hzero, generatorPoint] using hp
  · simpa only [comp_def, heq, hone, generatorPoint] using hq

/-- A native pure solution follows the actual support flow at every time. Coherence
is used only to identify the two torus decorations with the canonical support field. -/
theorem IsPureSolution.eq_pureSupportFlow (hF : SmoothFlows F)
    (hC : V5_1.FlowCoherence F)
    (hA : IsAdaptedPseudoGradient (pureModelFunction D.morse (V2.decoration X))
      (pureModelVector F (V2.decoration X)))
    (hu : IsPureSolution D φ F X Y (.inl ⟨q, hXY⟩) (.inl ⟨p, hXY⟩) u)
    (s : ℝ) : u.trajectory s = pureSupportFlow hA s (u.trajectory 0) := by
  have hP : F.pure X = pureSupportVector F (V2.decoration X) := by
    change F.pure X = F.pure (some (V2.decoration X))
    exact eq_of_heq (hC.1 X (some (V2.decoration X)) rfl)
  have hcurve : IsMIntegralCurve u.trajectory (F.pure X) := by
    intro t
    have hd := (hu.2.1.mdifferentiable (by simp) t).hasMFDerivAt
    have he : mfderiv 𝓘(ℝ) (braneModel V E (V2.decoration X)) u.trajectory t =
        (1 : ℝ →L[ℝ] ℝ).smulRight (F.pure X (u.trajectory t)) := by
      apply ContinuousLinearMap.ext
      intro r
      change ℝ at r
      change mfderiv 𝓘(ℝ) (braneModel V E (V2.decoration X)) u.trajectory t r =
        r • F.pure X (u.trajectory t)
      rw [← hu.2.2.1 t, ← map_smul]
      simp
    rwa [he] at hd
  have hsmooth := (hF.1 X).of_le (m := 1) (by simp)
  have heq := flowOf_eq_of_isMIntegralCurve hsmooth hcurve s
  rw [hP, pureSupportFlow_eq_flowOf hF hA] at heq
  exact heq.symm

/-- Stable/unstable membership for a native solution is a theorem of its actual
ODE and compactified endpoints, rather than an additional breaking hypothesis. -/
theorem IsPureSolution.mem_pureSupportFlow (hF : SmoothFlows F)
    (hC : V5_1.FlowCoherence F)
    (hA : IsAdaptedPseudoGradient (pureModelFunction D.morse (V2.decoration X))
      (pureModelVector F (V2.decoration X)))
    (hu : IsPureSolution D φ F X Y (.inl ⟨q, hXY⟩) (.inl ⟨p, hXY⟩) u) :
    u.trajectory 0 ∈ (pureSupportFlow hA).unstableSet p.val ∩
      (pureSupportFlow hA).stableSet q.val := by
  obtain ⟨hp, hq⟩ := hu.tendsto_ends D φ hXY
  have heq : (fun s ↦ pureSupportFlow hA s (u.trajectory 0)) = u.trajectory :=
    funext fun s ↦ (hu.eq_pureSupportFlow D φ hXY hF hC hA s).symm
  constructor
  · apply Flow.mem_unstableSet.2
    rw [heq]
    exact hp
  · apply Flow.mem_stableSet.2
    rw [heq]
    exact hq

end JainFirst.Floer.V5
