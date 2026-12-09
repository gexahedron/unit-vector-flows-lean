module

public import JainFirst.Unconditional.DesignatedBrokenPairLimits.NullaryAwayFromFlags
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.EquationCurlLimit
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Core
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Unconditional.NativeRetainedUnaryGeometry.Core
import all JainFirst.Floer.ConsecutiveBlockFloerGeometry
import all JainFirst.Floer.HarmonicPreparedFloerGeometry

/-! Exclude actual nullary main components of the retained geometry
from literal native limits of unary configurations, by the equation jet. -/

@[expose] public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits

open Floer NativeInterface.V2 Floer.StableEndHamiltonians
open JainFirst.Unconditional.NativeRetainedUnaryGeometry JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5300000
set_option synthInstance.maxHeartbeats 180000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

private def building_node_flags {L : O → Set M} {D : NativeInterface.Geometry (form := form) L}
    {J : O → SmoothAlmostComplexStructure I M}
    (B : ParametrizedBuilding D J) (v : Fin (B.val.edges+1)) : Set ℂ :=
  {z | ∃ e p q,B.val.link e = .node p q ∧
    ((B.val.parent e = v ∧ (z : OnePoint ℂ) = p) ∨ (e.succ = v ∧ (z : OnePoint ℂ) = q))}

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem building_node_flags_finite {L : O → Set M} {D : NativeInterface.Geometry (form := form) L}
    {J : O → SmoothAlmostComplexStructure I M}
    (B : ParametrizedBuilding D J) (v : Fin (B.val.edges+1)) :
    (building_node_flags B v).Finite := by
  have hsub : building_node_flags B v ⊆ ⋃ e : Fin B.val.edges, {z : ℂ | ∃ p q,
      B.val.link e = .node p q ∧ ((z : OnePoint ℂ) = p ∨ (z : OnePoint ℂ) = q)} := by
    rintro z ⟨e,p,q,he,h⟩
    exact mem_iUnion.2 ⟨e,p,q,he,h.imp And.right And.right⟩
  have hs : ∀ c : OnePoint ℂ,{z : ℂ | (z : OnePoint ℂ) = c}.Finite := fun c ↦
    Subsingleton.finite fun _ hx _ hy ↦ OnePoint.coe_injective (hx.trans hy.symm)
  refine (finite_iUnion fun e ↦ ?_).subset hsub
  cases hl : B.val.link e with
  | node p₀ q₀ =>
    refine ((hs p₀).union (hs q₀)).subset ?_
    rintro z ⟨p,q,he,hz⟩
    obtain ⟨rfl,rfl⟩ := BuildingLink.node.inj he
    exact hz
  | breaking i j =>
    refine finite_empty.subset ?_
    rintro z ⟨p,q,he,_⟩
    exact BuildingLink.noConfusion he

variable (L : O → Set M) (A : StripData form) (J₀ : SmoothAlmostComplexStructure I M)
  (hJ₀ : form.Compatible J₀) (J : O → SmoothAlmostComplexStructure I M)

local notation "D" => geometry L A J₀ hJ₀

/-- Literal one-ended main datum versus the limit of closed unary
equations. The cutoff's nonzero curl survives removing the finite
actual flags; convergence would force it to vanish at that same point. -/
theorem native_retained_no_nullary_main
    {a b : O} {input output : (D).Generators a b}
    {u : ℕ → (D).Configurations ![a,b] (unaryInputs D a b input) output}
    {B : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J ![a,b] (unaryInputs D a b input) output u B)
    (x : M) {c : ℝ} (hc : c ≠ 0) (hH : ∀ t,A.hamiltonian (t,x) = c)
    (v : Fin (B.val.edges+1)) {Y : Fin 1 → O}
    {y : ∀ i : Fin 0,(D).Generators (Y i.castSucc) (Y i.succ)}
    {o : (D).Generators (Y 0) (Y (Fin.last 0))}
    {d : PolygonDomain 0}
    (w : FilledPolygon ((D).expand 0 Y d) (L ∘ FloerGeometry.sideLabels Y) ((D).endPaths Y y o)) :
    B.val.component v ≠ .main 0 Y y o d w := by
  intro hv
  let F := building_node_flags B v
  have hF : F.Finite := building_node_flags_finite B v
  let C := stableRadialEnds d
  obtain ⟨z,hz,hCurl⟩ := nullary_actual_curl_nonzero_off_finite C A hJ₀ x hc hH hF
  have hO : IsOpen (openDisc \ F) := isOpen_ball.inter hF.isClosed.isOpen_compl
  have hU : openDisc \ F ⊆ smoothBuildingLocus D J B v := by
    intro p hp
    refine ⟨?_,fun e p₀ q₀ he ↦ ⟨?_,?_⟩⟩
    · rw [hv]
      exact ⟨p,DiscBoundaryExpansion.openDisc_subset_surface d hp.1,rfl⟩
    · exact fun hv' hEq ↦ hp.2 ⟨e,p₀,q₀,he,Or.inl ⟨hv',hEq⟩⟩
    · exact fun hv' hEq ↦ hp.2 ⟨e,p₀,q₀,he,Or.inr ⟨hv',hEq⟩⟩
  have hL := Filter.mem_of_superset (hO.mem_nhds hz) hU
  have hd : d.surface ∈ 𝓝 z :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hz.1) (DiscBoundaryExpansion.openDisc_subset_surface d)
  obtain ⟨r,_,_,_,_,hMap,_,_,_,hEq,_,_⟩ := h
  obtain ⟨ρ,hρ,hBall⟩ := Metric.mem_nhds_iff.mp hL
  have hcb := (closedBall_subset_ball (half_lt_self hρ)).trans hBall
  have hMaps : ∀ᶠ m in atTop,∀ᶠ p : ℂ in 𝓝 z,r v m (p : OnePoint ℂ) ∈
      (fun q : ℂ ↦ (q : OnePoint ℂ)) '' (u m).val.1.surface := by
    filter_upwards [hMap v (closedBall z (ρ/2)) (isCompact_closedBall z (ρ/2)) hcb] with m hm
    filter_upwards [closedBall_mem_nhds z (half_pos hρ)] with p hp
    exact hm p hp
  have hEq' := hEq v
  rw [hv] at hEq'
  change EquationConverges
    (fun m ↦ NativeInterface.oneForm ((D).polygonData 1 ![a,b] (u m).val.1))
    (fun m p x ↦ (((D).polygonData 1 ![a,b] (u m).val.1).complexStructure p).toEndomorphism x)
    (NativeInterface.oneForm ((D).polygonData 0 Y d))
    (fun p x ↦ (((D).polygonData 0 Y d).complexStructure p).toEndomorphism x)
    (r v) (smoothBuildingLocus D J B v) at hEq'
  have e₀ : (D).polygonData 0 Y d = C.singlePuncturePolygonData A hJ₀ := rfl
  have e₁ (d' : PolygonDomain 1) : (D).polygonData 1 ![a,b] d' = UnaryStrip.polygonData A d' := rfl
  simp only [e₀,e₁] at hEq'
  exact hCurl (native_curl_zero_of_autonomous_unary_equation_limit A
    (fun m ↦ (u m).val.1) (C.singlePuncturePolygonData A hJ₀) hEq' hL hd x hH hMaps)

end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.native_retained_no_nullary_main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.native_retained_no_nullary_main
