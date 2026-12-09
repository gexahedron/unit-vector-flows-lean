module

public import JainFirst.Floer.V5.FlowCoherentData
public import TauCeti.Geometry.Manifold.Flow.TimeDependent
import all JainFirst.Floer.V5.GeometricPremises
import all JainFirst.Floer.V5.Geometry
import all JainFirst.Floer.V5.TreedDisks
import all JainFirst.Floer.V5_1.Native
import all JainFirst.Floer.V4.Cards.Generators2Branes

/-!
# Native finite edges and their collapse

The finite edge equation is the actual nonautonomous ODE on a compact brane parameter
manifold. Smoothness alone gives a complete suspension, a smooth two-time evolution,
uniqueness and invertible time maps. Each internal edge in a V5.1 native solution is
identified with this evolution, including its actual disc endpoint evaluations.

Convergent finite lengths give compactness of edge endpoints, and length zero gives the
diagonal. Infinite-length breaking, incidence transversality and disc-node gluing require
additional Morse and analytic arguments; they are not consequences of these statements.
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V5

variable {V E : Type} [Fintype V] [Fintype E]
  {F : FlowData (V := V) (E := E)}

/-- The two-time evolution of the prescribed native edge field. -/
def edgeFlow (F : FlowData (V := V) (E := E)) (n : ℕ)
    (X : Fin (n + 1) → Option V2.Label) (S : TreedShape n) (p : S.Port)
    (s t : ℝ) (a : braneSpace V E (V2.decoration (S.left X p))) :=
  timeDependentFlowOf (F.vector n X S p) s t a

/-- Every smooth native edge field has a complete suspension, since its spatial
parameter manifold is compact. No boundedness in the time direction is required. -/
theorem SmoothFlows.complete_edgeSuspension (hF : SmoothFlows F) (n : ℕ)
    (X : Fin (n + 1) → Option V2.Label) (S : TreedShape n) (p : S.Port) :
    IsCompleteVectorField (timeDependentSuspensionField (F.vector n X S p)) := by
  exact isCompleteVectorField_timeDependentSuspensionField
    ((hF.2 n X S p).of_le (by simp)) isCompact_univ
    (fun _ _ h ↦ (h (mem_univ _)).elim)

/-- The actual native edge evolution is smooth in both times and its initial point. -/
theorem SmoothFlows.contMDiff_edgeFlow (hF : SmoothFlows F) (n : ℕ)
    (X : Fin (n + 1) → Option V2.Label) (S : TreedShape n) (p : S.Port) :
    ContMDiff ((𝓘(ℝ).prod 𝓘(ℝ)).prod
      (braneModel V E (V2.decoration (S.left X p))))
      (braneModel V E (V2.decoration (S.left X p))) ∞
      (fun a : (ℝ × ℝ) × braneSpace V E (V2.decoration (S.left X p)) ↦
        edgeFlow F n X S p a.1.1 a.1.2 a.2) :=
  contMDiff_timeDependentFlowOf (hF.complete_edgeSuspension n X S p) (by simp)
    (hF.2 n X S p)

/-- A finite native edge time map is an actual smooth diffeomorphism. Its inverse is
the evolution with its two time arguments interchanged. -/
def SmoothFlows.edgeFlowDiffeomorph (hF : SmoothFlows F) (n : ℕ)
    (X : Fin (n + 1) → Option V2.Label) (S : TreedShape n) (p : S.Port) (s t : ℝ) :
    braneSpace V E (V2.decoration (S.left X p)) ≃ₘ⟮
      braneModel V E (V2.decoration (S.left X p)),
      braneModel V E (V2.decoration (S.left X p))⟯
      braneSpace V E (V2.decoration (S.left X p)) :=
  timeDependentFlowDiffeomorph (hF.complete_edgeSuspension n X S p) (by simp)
    (hF.2 n X S p) s t

/-- A native trajectory satisfying the specified ODE is exactly the two-time evolution.
This identifies solutions rather than choosing a preferred subset of trajectories. -/
theorem SmoothFlows.edgeFlow_eq_trajectory (hF : SmoothFlows F) (n : ℕ)
    (X : Fin (n + 1) → Option V2.Label) (S : TreedShape n) (p : S.Port)
    {γ : ℝ → braneSpace V E (V2.decoration (S.left X p))}
    (hγ : ContMDiff 𝓘(ℝ) (braneModel V E (V2.decoration (S.left X p))) ∞ γ)
    (hODE : ∀ u, mfderiv 𝓘(ℝ) (braneModel V E (V2.decoration (S.left X p)))
      γ u 1 = F.vector n X S p u (γ u)) (s t : ℝ) :
    edgeFlow F n X S p s t (γ s) = γ t := by
  have hderiv u : HasMFDerivAt 𝓘(ℝ)
      (braneModel V E (V2.decoration (S.left X p))) γ u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (F.vector n X S p u (γ u))) := by
    have h := (hγ.mdifferentiable (by simp) u).hasMFDerivAt
    have heq : mfderiv 𝓘(ℝ) (braneModel V E (V2.decoration (S.left X p))) γ u =
        (1 : ℝ →L[ℝ] ℝ).smulRight (F.vector n X S p u (γ u)) := by
      apply ContinuousLinearMap.ext
      intro r
      change ℝ at r
      change mfderiv 𝓘(ℝ) (braneModel V E (V2.decoration (S.left X p))) γ u r =
        r • F.vector n X S p u (γ u)
      rw [← hODE u, ← map_smul]
      simp
    rwa [heq] at h
  exact timeDependentFlowOf_eq_of_hasMFDerivAt
    ((hF.2 n X S p).of_le (by simp)) (a := min s t - 1) (b := max s t + 1)
    (fun u _ ↦ hderiv u)
    ⟨by linarith [min_le_left s t], by linarith [le_max_left s t]⟩
    ⟨by linarith [min_le_right s t], by linarith [le_max_right s t]⟩

/-- Internal edges of the SAME K-perturbed native tree satisfy the finite-dimensional
endpoint equation between the two actual disc evaluations. -/
theorem internal_edge_endpoint_eq {G : Graph V E} {g : TorusPlacement E}
    {D : HybridFloerGeometry G g} {K : V5_1.InteriorHamiltonians (E := E)}
    {φ : ∀ v, Fin 3 ≃ G.Incident v} (hF : SmoothFlows F) {n : ℕ}
    {X : Fin (n + 1) → Option V2.Label}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))} {u : TreedMap (V := V) (E := E) X}
    (hu : V5_1.IsTreedSolution D K φ F X x z u)
    {v w : Fin (u.shape.extraVertices + 1)} {i : Fin (u.shape.arity w)}
    (hp : u.shape.parent v = some ⟨w, i⟩) :
    u.mark ⟨w, i.succ⟩ = placedParam G φ g _ (u.trajectory ⟨v, 0⟩ 0) ∧
      u.mark ⟨v, 0⟩ = placedParam G φ g _
        (edgeFlow F n X u.shape ⟨v, 0⟩ 0 (u.length ⟨v, 0⟩)
          (u.trajectory ⟨v, 0⟩ 0)) := by
  rcases hu with ⟨-, -, -, -, -, -, htraj, hattach, -, -⟩
  obtain ⟨hdecor, -, hstart, hend, hparam⟩ := hattach v w i hp
  obtain ⟨hsmooth, hODE⟩ := htraj ⟨v, 0⟩ (Or.inl rfl) hdecor
  have heq := hF.edgeFlow_eq_trajectory n X u.shape ⟨v, 0⟩ hsmooth hODE
    0 (u.length ⟨v, 0⟩)
  constructor
  · exact hstart.symm.trans (by simpa using hparam 0)
  · rw [heq]
    exact hend.symm.trans (by simpa using hparam 1)

/-- Collapse of a finite native edge gives the diagonal, with varying initial point.
No positivity restriction on the approximating lengths is needed for this limit. -/
theorem SmoothFlows.tendsto_edgeFlow_zero (hF : SmoothFlows F) (n : ℕ)
    (X : Fin (n + 1) → Option V2.Label) (S : TreedShape n) (p : S.Port)
    {α : Type*} {l : Filter α} {r : α → ℝ}
    {a : α → braneSpace V E (V2.decoration (S.left X p))}
    {b : braneSpace V E (V2.decoration (S.left X p))}
    (hr : Tendsto r l (𝓝 0)) (ha : Tendsto a l (𝓝 b)) :
    Tendsto (fun j ↦ edgeFlow F n X S p 0 (r j) (a j)) l (𝓝 b) := by
  have h := ((hF.contMDiff_edgeFlow n X S p).continuous.tendsto ((0, 0), b)).comp
    ((tendsto_const_nhds.prodMk_nhds hr).prodMk_nhds ha)
  simpa only [Function.comp_def, edgeFlow, timeDependentFlowOf_self] using h

/-- The actual brane parametrization remains smooth after tilting the torus. -/
theorem contMDiff_placedParam (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (g : TorusPlacement E) (A : V2.Label) :
    ContMDiff (braneModel V E A) (sphereProductModel (Dart E)) ∞ (placedParam G φ g A) := by
  cases A with
  | vertex => exact V4.contMDiff_vertexBraneParam G φ
  | edge => exact V4.contMDiff_edgeBraneParam
  | torus => exact g.contMDiff.comp V4.contMDiff_torusBraneParam

/-- A finite native edge as an actual ambient path with its prescribed orientation. -/
def SmoothFlows.finiteEdgePath (hF : SmoothFlows F) (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (g : TorusPlacement E) (n : ℕ)
    (X : Fin (n + 1) → Option V2.Label) (S : TreedShape n) (p : S.Port)
    (r : ℝ) (a : braneSpace V E (V2.decoration (S.left X p))) :
    C(ChordInterval, Dart E → UnitSphere) :=
  ⟨fun t ↦ placedParam G φ g _ (edgeFlow F n X S p 0 (r * (t : ℝ)) a),
    (contMDiff_placedParam G φ g _).continuous.comp
      ((hF.contMDiff_edgeFlow n X S p).continuous.comp
        (show Continuous (fun t : ChordInterval ↦ ((0, r * (t : ℝ)), a)) by fun_prop))⟩

/-- Continuous dependence of the whole finite ambient path in the native path topology.
Since `ChordInterval` is compact, this controls uniform convergence, not just endpoints. -/
theorem SmoothFlows.continuous_finiteEdgePath (hF : SmoothFlows F) (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (g : TorusPlacement E) (n : ℕ)
    (X : Fin (n + 1) → Option V2.Label) (S : TreedShape n) (p : S.Port) :
    Continuous (fun a : ℝ × braneSpace V E (V2.decoration (S.left X p)) ↦
      hF.finiteEdgePath G φ g n X S p a.1 a.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (contMDiff_placedParam G φ g _).continuous.comp
    ((hF.contMDiff_edgeFlow n X S p).continuous.comp
      (show Continuous (fun a : (ℝ × braneSpace V E
          (V2.decoration (S.left X p))) × ChordInterval ↦
        ((0, a.1.1 * (a.2 : ℝ)), a.1.2)) by fun_prop))

/-- A length-zero native finite edge is the constant ambient path at its initial point. -/
@[simp] theorem SmoothFlows.finiteEdgePath_zero (hF : SmoothFlows F) (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (g : TorusPlacement E) (n : ℕ)
    (X : Fin (n + 1) → Option V2.Label) (S : TreedShape n) (p : S.Port)
    (a : braneSpace V E (V2.decoration (S.left X p))) :
    hF.finiteEdgePath G φ g n X S p 0 a =
      ContinuousMap.const ChordInterval (placedParam G φ g _ a) := by
  apply ContinuousMap.ext
  intro t
  simp [SmoothFlows.finiteEdgePath, edgeFlow]

/-- Every internal ambient path of a K-perturbed native solution is exactly the path
of the prescribed finite ODE evolution, including all its intermediate points. -/
theorem internal_edge_path_eq {G : Graph V E} {g : TorusPlacement E}
    {D : HybridFloerGeometry G g} {K : V5_1.InteriorHamiltonians (E := E)}
    {φ : ∀ v, Fin 3 ≃ G.Incident v} (hF : SmoothFlows F) {n : ℕ}
    {X : Fin (n + 1) → Option V2.Label}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))} {u : TreedMap (V := V) (E := E) X}
    (hu : V5_1.IsTreedSolution D K φ F X x z u)
    {v w : Fin (u.shape.extraVertices + 1)} {i : Fin (u.shape.arity w)}
    (hp : u.shape.parent v = some ⟨w, i⟩) :
    u.path ⟨v, 0⟩ = hF.finiteEdgePath G φ g n X u.shape ⟨v, 0⟩
      (u.length ⟨v, 0⟩) (u.trajectory ⟨v, 0⟩ 0) := by
  rcases hu with ⟨-, -, -, -, -, -, htraj, hattach, -, -⟩
  obtain ⟨hdecor, -, -, -, hparam⟩ := hattach v w i hp
  obtain ⟨hsmooth, hODE⟩ := htraj ⟨v, 0⟩ (Or.inl rfl) hdecor
  apply ContinuousMap.ext
  intro t
  change u.path ⟨v, 0⟩ t = placedParam G φ g _ _
  rw [hF.edgeFlow_eq_trajectory n X u.shape ⟨v, 0⟩ hsmooth hODE]
  exact hparam t

/-- As a native finite edge collapses, its whole ambient path converges to the
constant path at the limiting initial point. -/
theorem SmoothFlows.tendsto_finiteEdgePath_zero (hF : SmoothFlows F) (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (g : TorusPlacement E) (n : ℕ)
    (X : Fin (n + 1) → Option V2.Label) (S : TreedShape n) (p : S.Port)
    {α : Type*} {l : Filter α} {r : α → ℝ}
    {a : α → braneSpace V E (V2.decoration (S.left X p))}
    {b : braneSpace V E (V2.decoration (S.left X p))}
    (hr : Tendsto r l (𝓝 0)) (ha : Tendsto a l (𝓝 b)) :
    Tendsto (fun j ↦ hF.finiteEdgePath G φ g n X S p (r j) (a j)) l
      (𝓝 (ContinuousMap.const ChordInterval (placedParam G φ g _ b))) := by
  have h := ((hF.continuous_finiteEdgePath G φ g n X S p).tendsto (0, b)).comp
    (hr.prodMk_nhds ha)
  simpa only [Function.comp_def, SmoothFlows.finiteEdgePath_zero] using h

/-- Finite-length edge compactness in the native uniform path topology. The only
analytic hypothesis is smoothness of the actual edge fields. -/
theorem SmoothFlows.exists_subseq_finiteEdgePath (hF : SmoothFlows F) (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (g : TorusPlacement E) (n : ℕ)
    (X : Fin (n + 1) → Option V2.Label) (S : TreedShape n) (p : S.Port)
    {r : ℕ → ℝ} {r₀ : ℝ} (hr : Tendsto r atTop (𝓝 r₀))
    (a : ℕ → braneSpace V E (V2.decoration (S.left X p))) :
    ∃ (b : braneSpace V E (V2.decoration (S.left X p))) (j : ℕ → ℕ),
      StrictMono j ∧ Tendsto (a ∘ j) atTop (𝓝 b) ∧
      Tendsto (fun k ↦ hF.finiteEdgePath G φ g n X S p (r (j k)) (a (j k))) atTop
        (𝓝 (hF.finiteEdgePath G φ g n X S p r₀ b)) := by
  let : FirstCountableTopology (braneSpace V E (V2.decoration (S.left X p))) := by
    cases V2.decoration (S.left X p) <;> dsimp [braneSpace] <;> infer_instance
  obtain ⟨b, j, hj, ha⟩ := CompactSpace.tendsto_subseq a
  refine ⟨b, j, hj, ha, ?_⟩
  have h := ((hF.continuous_finiteEdgePath G φ g n X S p).tendsto (r₀, b)).comp
    ((hr.comp hj.tendsto_atTop).prodMk_nhds ha)
  simpa only [Function.comp_def] using h

end JainFirst.Floer.V5
