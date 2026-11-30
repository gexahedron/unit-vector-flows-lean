module

public import JainFirst.Floer.V5.FlowFiniteEdges
public import TauCeti.Geometry.Manifold.RegularValue
import all JainFirst.Floer.V5.FlowFiniteEdges
import all JainFirst.Floer.V5.Geometry
import all JainFirst.Floer.V5.TreedDisks
import all JainFirst.Floer.V5_1.Native
import all TauCeti.Geometry.Manifold.Flow.TimeDependent

/-!
# Smooth finite native edge equations in actual brane charts

The equation is the chart difference between the prescribed two-time evolution
and its target endpoint. It is smooth near each matching pair, including length
zero. Its derivative in the independent initial-point coordinates is onto.
No smoothness or parameter-spanning hypothesis is assumed for this equation.

These are the free edge equations. For a native tree, initial points are disc
evaluations subject to other incidences. Joint transversality after imposing those
constraints is a separate obligation; the free initial-point parameter is not a
substitute for coherent perturbation directions on a constrained tree.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V5

variable {V E : Type} [Fintype V] [Fintype E]
  {F : FlowData (V := V) (E := E)}
  (n : ℕ) (X : Fin (n + 1) → Option V2.Label) (S : TreedShape n) (p : S.Port)

local notation "A" => V2.decoration (S.left X p)
local notation "Iₗ" => braneModel V E A
local notation "L" => braneSpace V E A
local notation "B" => braneModelSpace V E A

/-- The finite-edge endpoint residual in charts on the original brane manifold.
The first variable is length; the second is the initial point's chart coordinate. -/
def edgeEndpointEquation (F : FlowData (V := V) (E := E)) (a b : L)
    (z : ℝ × B) : B :=
  extChartAt Iₗ b (edgeFlow F n X S p 0 z.1 ((extChartAt Iₗ a).symm z.2)) -
    extChartAt Iₗ b b

/-- At a matching pair the actual endpoint residual vanishes. -/
@[simp] theorem edgeEndpointEquation_center (r : ℝ) (a : L) :
    edgeEndpointEquation n X S p F a (edgeFlow F n X S p 0 r a)
      (r, extChartAt Iₗ a a) = 0 := by
  simp [edgeEndpointEquation]

/-- Within its output chart, residual zero is exactly the prescribed native
endpoint equation. This does not select a subset of edge solutions. -/
theorem edgeEndpointEquation_eq_zero_iff (a b : L) (z : ℝ × B)
    (hb : edgeFlow F n X S p 0 z.1 ((extChartAt Iₗ a).symm z.2) ∈
      (extChartAt Iₗ b).source) :
    edgeEndpointEquation n X S p F a b z = 0 ↔
      edgeFlow F n X S p 0 z.1 ((extChartAt Iₗ a).symm z.2) = b := by
  rw [edgeEndpointEquation, sub_eq_zero]
  exact ⟨fun h ↦ (extChartAt Iₗ b).injOn hb (mem_extChartAt_source b) h,
    fun h ↦ congrArg (extChartAt Iₗ b) h⟩

/-- The actual endpoint equation is smooth at every matching pair, jointly in
length and initial-point coordinates. This also applies to a collapsed edge. -/
theorem SmoothFlows.contDiffAt_edgeEndpointEquation (hF : SmoothFlows F) (r : ℝ) (a : L) :
    ContDiffAt ℝ ∞
      (edgeEndpointEquation n X S p F a (edgeFlow F n X S p 0 r a))
      (r, extChartAt Iₗ a a) := by
  rw [← contMDiffAt_iff_contDiffAt]
  have hs : ContMDiffAt 𝓘(ℝ, B) Iₗ ∞ (extChartAt Iₗ a).symm
      (extChartAt Iₗ a a) :=
    (contMDiffOn_extChartAt_symm a).contMDiffAt (extChartAt_target_mem_nhds a)
  have hinput : ContMDiffAt 𝓘(ℝ, ℝ × B) ((𝓘(ℝ).prod 𝓘(ℝ)).prod Iₗ) ∞
      (fun z : ℝ × B ↦ (((0 : ℝ), z.1), (extChartAt Iₗ a).symm z.2))
      (r, extChartAt Iₗ a a) := by
    exact ((contMDiffAt_const.prodMk contDiffAt_fst.contMDiffAt).prodMk
      (hs.comp (r, extChartAt Iₗ a a) contDiffAt_snd.contMDiffAt))
  have hflow := (hF.contMDiff_edgeFlow n X S p).contMDiffAt.comp
    (r, extChartAt Iₗ a a) hinput
  have hc : ContMDiffAt 𝓘(ℝ, ℝ × B) 𝓘(ℝ, B) ∞
      (fun z : ℝ × B ↦ extChartAt Iₗ (edgeFlow F n X S p 0 r a)
        (edgeFlow F n X S p 0 z.1 ((extChartAt Iₗ a).symm z.2)))
      (r, extChartAt Iₗ a a) := by
    apply ContMDiffAt.comp_of_eq contMDiffAt_extChartAt hflow
    simp
  exact hc.sub contMDiffAt_const

/-- The independent initial-point parameter spans the full finite-edge target.
Onto-ness follows from the actual flow diffeomorphism and the actual brane charts. -/
theorem SmoothFlows.surjective_edgeEndpointEquation_parameter (hF : SmoothFlows F)
    (r : ℝ) (a : L) :
    Surjective ((fderiv ℝ
      (edgeEndpointEquation n X S p F a (edgeFlow F n X S p 0 r a))
      (r, extChartAt Iₗ a a)).comp (ContinuousLinearMap.inr ℝ ℝ B)) := by
  let b := edgeFlow F n X S p 0 r a
  let e := hF.edgeFlowDiffeomorph n X S p 0 r
  have he : IsRegularPoint Iₗ Iₗ e a :=
    isRegularPoint_iff.2 (e.isInvertible_mfderiv (by simp)).surjective
  have hc : IsRegularPoint Iₗ 𝓘(ℝ, B) (extChartAt Iₗ b) b :=
    isRegularPoint_iff.2 (isInvertible_mfderiv_extChartAt
      (mem_extChartAt_source b)).surjective
  have hreg : IsRegularPoint Iₗ 𝓘(ℝ, B) (extChartAt Iₗ b ∘ e) a := hc.comp he
  have hon := hreg.surjective_fderiv_comp_extChartAt_symm
  have hdiff := hF.contDiffAt_edgeEndpointEquation n X S p r a
  have hd := hdiff.differentiableAt (by simp)
  have hpartial := hd.hasFDerivAt.comp (extChartAt Iₗ a a)
    (hasFDerivAt_prodMk_right r (extChartAt Iₗ a a))
  have hrewrite : (fun y : B ↦ edgeEndpointEquation n X S p F a b (r, y)) =
      (fun y ↦ (extChartAt Iₗ b ∘ e ∘ (extChartAt Iₗ a).symm) y -
        extChartAt Iₗ b b) := rfl
  change HasFDerivAt (fun y : B ↦ edgeEndpointEquation n X S p F a b (r, y)) _ _ at hpartial
  rw [hrewrite] at hpartial
  have heq := hpartial.fderiv
  rw [fderiv_sub_const] at heq
  rw [← heq]
  exact hon

/-- Every nonroot vertex of an actual native tree has its prescribed parent and
matching finite-edge coordinates. The free coordinate equation is smooth and its
initial-point partial derivative is onto; no parent or endpoint premise is supplied. -/
theorem internal_edge_chart_realization {G : Graph V E} {g : TorusPlacement E}
    {D : HybridFloerGeometry G g} {K : V5_1.InteriorHamiltonians (E := E)}
    {φ : ∀ v, Fin 3 ≃ G.Incident v} (hF : SmoothFlows F) {m : ℕ}
    {Y : Fin (m + 1) → Option V2.Label}
    {x : ∀ i : Fin m, D.Generators (Y i.castSucc) (Y i.succ)}
    {z : D.Generators (Y 0) (Y (Fin.last m))} {u : TreedMap (V := V) (E := E) Y}
    (hu : V5_1.IsTreedSolution D K φ F Y x z u)
    {v : Fin (u.shape.extraVertices + 1)} (hv : v ≠ 0) :
    ∃ (w : Fin (u.shape.extraVertices + 1)) (i : Fin (u.shape.arity w))
      (a b : braneSpace V E (V2.decoration (u.shape.left Y ⟨v, 0⟩))),
      u.shape.parent v = some ⟨w, i⟩ ∧
      u.mark ⟨w, i.succ⟩ = placedParam G φ g _ a ∧
      u.mark ⟨v, 0⟩ = placedParam G φ g _ b ∧
      edgeEndpointEquation m Y u.shape ⟨v, 0⟩ F a b
        (u.length ⟨v, 0⟩,
          extChartAt (braneModel V E (V2.decoration (u.shape.left Y ⟨v, 0⟩))) a a) = 0 ∧
      ContDiffAt ℝ ∞ (edgeEndpointEquation m Y u.shape ⟨v, 0⟩ F a b)
        (u.length ⟨v, 0⟩,
          extChartAt (braneModel V E (V2.decoration (u.shape.left Y ⟨v, 0⟩))) a a) ∧
      Surjective ((fderiv ℝ (edgeEndpointEquation m Y u.shape ⟨v, 0⟩ F a b)
        (u.length ⟨v, 0⟩,
          extChartAt (braneModel V E (V2.decoration (u.shape.left Y ⟨v, 0⟩))) a a)).comp
          (ContinuousLinearMap.inr ℝ ℝ
            (braneModelSpace V E (V2.decoration (u.shape.left Y ⟨v, 0⟩))))) := by
  obtain ⟨w, i, hp, -⟩ := hu.1.2.2.2.2.2.1 v hv
  obtain ⟨ha, hb⟩ := internal_edge_endpoint_eq hF hu hp
  refine ⟨w, i, u.trajectory ⟨v, 0⟩ 0,
    edgeFlow F m Y u.shape ⟨v, 0⟩ 0 (u.length ⟨v, 0⟩)
      (u.trajectory ⟨v, 0⟩ 0), hp, ha, hb, ?_, ?_, ?_⟩
  · exact edgeEndpointEquation_center m Y u.shape ⟨v, 0⟩ _ _
  · exact hF.contDiffAt_edgeEndpointEquation m Y u.shape ⟨v, 0⟩ _ _
  · exact hF.surjective_edgeEndpointEquation_parameter m Y u.shape ⟨v, 0⟩ _ _

end JainFirst.Floer.V5
