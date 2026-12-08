module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.RawPresentation
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.Pruning
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.NativeBubbleLeaf
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.BoundaryNodes
import all JainFirst.NativeInterface.V2.Boundary

/-! Saturation of the original index budget leaves no other vertices:
the true native convergence rules out every constant ghost, even a
two-valent disc with hypothetical interior flags. Both orientations of
the existing rooted numbering are kept explicit. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open Floer JainFirst.NativeInterface.V2
open JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}

/-- The same two component nodes and the same physical attachment,
without silently identifying a wrongly rooted representative. -/
structure NativeOneDiscShape (B : ParametrizedBuilding D J) (a b k : O)
    (d : HolomorphicDisc I (L k) (J k)) (vDisc : Fin (B.val.edges+1)) where
  principal : Fin (B.val.edges+1)
  strip : NativeRawUnaryMain a b (B.val.component principal)
  main_energy_zero : (B.val.component principal).energy D J = 0
  disc_component : B.val.component vDisc = .disc k d
  edge : Fin B.val.edges
  main_mark : OnePoint ℂ
  disc_mark : OnePoint ℂ
  main_mark_boundary : main_mark ∈ (B.val.component principal).boundary D J
  disc_mark_boundary : disc_mark ∈ (B.val.component vDisc).boundary D J
  original_orientation :
    (B.val.parent edge = principal ∧ edge.succ = vDisc ∧
      B.val.link edge = .node main_mark disc_mark) ∨
    (B.val.parent edge = vDisc ∧ edge.succ = principal ∧
      B.val.link edge = .node disc_mark main_mark)
  native_mark_value :
    (B.val.component principal).map D J main_mark = (B.val.component vDisc).map D J disc_mark
  inherited_label : ∃ j, main_mark ∈ (B.val.component principal).side D J j ∧
    disc_mark ∈ (B.val.component vDisc).side D J j
  only_vertices : ∀ v, v = principal ∨ v = vDisc
  one_edge : B.val.edges = 1
  unchanged_energy : B.energy D J = d.val.area form
  unchanged_integral_class : B.class D J =
    (B.val.component principal).class D J + (B.val.component vDisc).class D J

/-- Once the actual Fredholm budget has forced stationary main maps and
one nonconstant disc, the exact geometric limit has two, and only two,
vertices. Every old ghost is eliminated by its own native stability and
its actual convergence gauges. -/
theorem native_prune_saturated_bubbled_limit
    {a b : O} {input output : D.Generators a b}
    {u : ℕ → D.Configurations ![a,b] (unaryInputs D a b input) output}
    {B : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J ![a,b] (unaryInputs D a b input) output u B)
    (hU : UnaryMarkedStripData D)
    (hNoOne : ∀ v, ((B.val.component v).ends D J).length ≠ 1)
    (MainRaw : ∀ v, ((B.val.component v).ends D J).length = 2 →
      Nonempty (NativeRawUnaryMain a b (B.val.component v)))
    (hZero : ∀ v, ((B.val.component v).ends D J).length = 2 →
      (B.val.component v).energy D J = 0)
    (vDisc : Fin (B.val.edges+1)) (k : O) (d : HolomorphicDisc I (L k) (J k))
    (hDisc : B.val.component vDisc = .disc k d)
    (hGhost : ∀ v, v ≠ vDisc → ((B.val.component v).ends D J).length = 0 →
      ∃ y, ∀ w ∈ (B.val.component v).source D J,(B.val.component v).map D J w = y) :
    Nonempty (NativeOneDiscShape B a b k d vDisc) := by
  classical
  obtain ⟨hLen,hBreak,_,first,hFirst,hImage⟩ := unary_bubbled_main_spine h hNoOne
  let Main : Finset (Fin (B.val.edges+1)) :=
    Finset.univ.filter (fun v ↦ 0 < ((B.val.component v).ends D J).length)
  let Break := breakingEdges B.val
  have hMem (v : Fin (B.val.edges+1)) :
      v ∈ Main ↔ ((B.val.component v).ends D J).length = 2 := by
    simp only [Main,Finset.mem_filter,Finset.mem_univ,true_and]
    rcases hLen v with h | h <;> simp [h]
  have hFirstM := (hMem first).2 hFirst
  have hDiscM : vDisc ∉ Main := by simp [hMem,hDisc,BuildingComponent.ends]
  have hBreakPar (e : Fin B.val.edges) (he : e ∈ Break) : B.val.parent e ∈ Main := by
    have hmatch := B.property.2.1 e
    rw [hBreak e he] at hmatch
    obtain ⟨_,_,q,hi,_⟩ := hmatch
    have ht := (List.getElem?_eq_some_iff.1 hi).choose
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,(Nat.zero_le _).trans_lt ht⟩
  have hNativeNode (v : Fin (B.val.edges+1)) (hv : v ∈ Main) :
      ∃ e p q, B.val.link e = .node p q ∧ (B.val.parent e = v ∨ e.succ = v) :=
    native_zero_energy_main_has_ordinary_node hU B v ((MainRaw v ((hMem v).1 hv)).some)
      (hZero v ((hMem v).1 hv))
  have hNode (v : Fin (B.val.edges+1)) (hv : v ∈ Main) :
      ∃ e ∉ Break,B.val.parent e = v ∨ e.succ = v := by
    obtain ⟨e,p,q,he,hV⟩ := hNativeNode v hv
    refine ⟨e,?_,hV⟩
    intro hB
    exact BuildingLink.noConfusion (he.symm.trans (hBreak e hB))
  have hLenZero (v : Fin (B.val.edges+1)) (hv : v ∉ Main) :
      ((B.val.component v).ends D J).length = 0 := (hLen v).resolve_right (fun h₂ ↦ hv ((hMem v).2 h₂))
  obtain ⟨hSingle,_,_,_,hDegree⟩ := stationary_bubbled_spine_pruning B.property.1 Main Break
    first vDisc hFirstM hDiscM hImage hBreakPar hNode
    (fun v hV hN ↦ native_constant_bubble_degree_ge_two B v (hLenZero v hV)
      (hGhost v hN (hLenZero v hV)))
  have hMainFirst (v : Fin (B.val.edges+1)) (hv : v ∈ Main) : v = first := by
    rw [hSingle] at hv
    exact Finset.mem_singleton.1 hv
  have hNoSphere (v : Fin (B.val.edges+1)) (l : O) (Q : SmoothAlmostComplexStructure I M)
      (s : HolomorphicSphere Q) : B.val.component v ≠ .sphere l Q s := by
    intro hv
    have hVDisc : v ≠ vDisc := by
      intro h
      subst v
      have he : (.disc k d : BuildingComponent D J) = .sphere l Q s := hDisc.symm.trans hv
      cases he
    have hVMain : v ∉ Main := by simp [hMem,hv,BuildingComponent.ends]
    have hVFirst : v ≠ first := fun h ↦ hVMain (h ▸ hFirstM)
    have hvD := hDegree v hVFirst hVDisc
    have hZ := hLenZero v hVMain
    have hge := native_constant_sphere_degree_ge_three B v (by rw [hv]; rfl)
      hZ (hGhost v hVDisc hZ)
    omega
  let Samples (v : Fin (B.val.edges+1)) : NativeBoundarySampleFamily (B.val.component v) := by
    cases hv : B.val.component v with
    | main n X x z dom f =>
      have hl := hLen v
      rw [hv,BuildingComponent.ends,List.length_ofFn] at hl
      have hn : n = 1 := by omega
      subst n
      exact nativeBoundarySamples_main dom f
    | disc a f => exact nativeBoundarySamples_disc a f
    | sphere l Q s => exact (hNoSphere v l Q s hv).elim
  have hAll (v : Fin (B.val.edges+1)) : v = first ∨ v = vDisc := by
    by_contra hne
    have hV₀ : v ≠ first := fun h ↦ hne (Or.inl h)
    have hV₁ : v ≠ vDisc := fun h ↦ hne (Or.inr h)
    have hNoM : v ∉ Main := fun hv ↦ hV₀ (hMainFirst v hv)
    have hZ := hLenZero v hNoM
    have hFlags (w : OnePoint ℂ) (hw : w ∈ nativeNodeFlags B v) :
        w ∈ (B.val.component v).boundary D J := by
      obtain ⟨e,p,q,he,hv⟩ := (mem_nativeNodeFlags_iff B v w).1 hw
      have hb := native_bordered_node_flags_are_boundary h e he (Samples (B.val.parent e)) (Samples e.succ)
      rcases hv with ⟨hEq,rfl⟩ | ⟨hEq,rfl⟩
      · exact hEq ▸ hb.1
      · exact hEq ▸ hb.2
    have hDeg := native_constant_boundary_ghost_degree_ge_three B v hZ (hGhost v hV₁ hZ) hFlags
    have hTwo := hDegree v hV₀ hV₁
    omega
  have hne : first ≠ vDisc := fun h ↦ hDiscM (h ▸ hFirstM)
  have hV : (Finset.univ : Finset (Fin (B.val.edges+1))) = {first,vDisc} := by
    ext v
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    exact hAll v
  have hN : B.val.edges = 1 := by
    have hc := congrArg Finset.card hV
    rw [Finset.card_univ,Fintype.card_fin,Finset.card_pair hne] at hc
    omega
  have hrE : B.energy D J = d.val.area form := by
    unfold ParametrizedBuilding.energy
    rw [hV,Finset.sum_pair hne,hZero first hFirst,hDisc,zero_add]
    rfl
  have hrC : B.class D J = (B.val.component first).class D J + (B.val.component vDisc).class D J := by
    unfold ParametrizedBuilding.class
    rw [hV,Finset.sum_pair hne]
  obtain ⟨e,p,q,he,hIncident⟩ := hNativeNode first hFirstM
  have hb := native_bordered_node_flags_are_boundary h e he (Samples (B.val.parent e)) (Samples e.succ)
  have hValid := B.property.2.1 e
  rw [he] at hValid
  obtain ⟨_,_,hValue,_,hSide,_⟩ := hValid
  rcases hIncident with hParent | hChild
  · have hc : e.succ = vDisc := (hAll e.succ).resolve_left (fun hh ↦
      (ne_of_lt (B.property.1 e)) (hParent.trans hh.symm))
    have hLabel := hSide hb.1
    rw [hParent,hc] at hValue hLabel hb
    exact ⟨⟨first,(MainRaw first hFirst).some,hZero first hFirst,hDisc,e,p,q,hb.1,hb.2,
      Or.inl ⟨hParent,hc,he⟩,hValue,hLabel,hAll,hN,hrE,hrC⟩⟩
  · have hp : B.val.parent e = vDisc := (hAll (B.val.parent e)).resolve_left (fun hh ↦
      (ne_of_lt (B.property.1 e)) (hh.trans hChild.symm))
    have hLabel := hSide hb.1
    rw [hp,hChild] at hValue hLabel hb
    obtain ⟨k',h₀,h₁⟩ := hLabel
    exact ⟨⟨first,(MainRaw first hFirst).some,hZero first hFirst,hDisc,e,q,p,hb.2,hb.1,
      Or.inr ⟨hp,hChild,he⟩,hValue.symm,⟨k',h₁,h₀⟩,hAll,hN,hrE,hrC⟩⟩

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.native_prune_saturated_bubbled_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.native_prune_saturated_bubbled_limit
