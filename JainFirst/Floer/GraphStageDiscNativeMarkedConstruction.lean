module

public import JainFirst.Floer.GraphStageDiscNativeMarkedAssembly
public import JainFirst.Floer.GraphStageDiscActiveMarkedReference
public import JainFirst.Floer.GraphStageDiscActiveMarkedConstruction
public import JainFirst.Floer.GraphConstantDiscMarkedRound
public import JainFirst.Floer.GraphConstantDiscMarkedEquatorPair
public import JainFirst.Floer.GraphStageDiscTube
import all JainFirst.Floer.GraphStageDiscNativeMarkedAssembly
import all JainFirst.Floer.GraphStageDiscActiveMarkedReference
import all JainFirst.Floer.GraphStageDiscActiveMarkedFactor
import all JainFirst.Floer.GraphConstantDiscMarkedRound
import all JainFirst.Floer.GraphConstantDiscMarkedEquatorPair
import all JainFirst.Floer.GraphConstantDiscMarkedSection
import all JainFirst.Floer.GraphStageDiscTube
import all JainFirst.Floer.GraphStageDiscNativeMarked
import all JainFirst.Floer.GraphStageDiscNativeMarkedGeometry
import all JainFirst.Floer.GraphCliffordDiscTube
import all JainFirst.Floer.RoundDiscProductEquatorNativeTube

/-!
# Constructed marked nonlinear sections for the original graph stages

The actual active hemisphere pair and every inactive antidiagonal or
equator pair are selected once. Their original physical sections feed
both the whole native CR operator and the whole original conformal
quotient chart. No independent analytic acceptance witness is selected.
-/

public noncomputable section

open Complex Function Manifold MeasureTheory Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open scoped BigOperators ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 180000

variable {E : Type} [Fintype E] [DecidableEq E]
  {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "J₂" => discProductStructure TiltedTorus.sphereStructure TiltedTorus.sphereStructure

/-- The original full-stage representative inserts the selected active
one-edge reference and keeps each original complementary edge point. -/
abbrev graphStageNativeMarkedReference (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s) :=
  graphStageNativeMarkedProduct s e he b k p₀
    (graphStageActiveMarkedReference s e he b k p₀)
    (fun j ↦ graphStageNativeBoundaryHomeomorph s p₀ j.val)

private theorem stageActivePacket
    (s : Finset E) (e : E) (he : e ∉ s) (b k : Bool) (p₀ : edgeStage s)
    (a : GraphStageDiscActiveMarkedFactor (q := q) s e he b k p₀)
    (P : ℂ → Submodule ℝ (F × F)) (centre : ℂ → UnitSphere × UnitSphere) (κ : ℤ)
    (hP : P = graphStageEquatorPairPlanes e b e)
    (hc : centre = fun z ↦
      ((graphStageActiveMarkedReference s e he b k p₀).map.val z ((),false),
       (graphStageActiveMarkedReference s e he b k p₀).map.val z ((),true)))
    (hκ : κ = 4) :
    ∃ d : GraphDiscRegularSection (p := (q : ℝ≥0∞)) P J₂ centre
        (graphStageNativeEdgeSupport s e) κ,
      ∃ N : GraphDiscSliceNormalization d.linearization,
        (∀ l : Fin 2, GraphDiscPhysicalOrbit P (d.map 0) (d.frame 0)
          (graphDiscNormalizationOrbit N l) (graphDiscMarkedSource l)) ∧
        ∃ α : OpenPartialHomeomorph {x : N.slice.ker // d.residual x.val = 0}
            (DiscModuli (potentialProductStructure (Dart Unit)) 1
              (graphStageNativeActiveClass s e he b k p₀)),
          α.source = {x | x.val.val ∈ d.U} ∧
          α ⟨0, d.residual_zero⟩ = Quotient.mk _ (graphStageActiveMarkedReference s e he b k p₀) ∧
          ∀ x ∈ α.source,
            ∃ u : MarkedDisc (potentialProductStructure (Dart Unit)) 1
                (graphStageNativeActiveClass s e he b k p₀),
              u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
              EqOn (fun z ↦ (u.map.val z ((),false), u.map.val z ((),true)))
                (d.map x.val.val) closedDisc ∧ α x = Quotient.mk _ u := by
  subst P
  subst centre
  subst κ
  let A : GraphDiscPhysicalSlicedSection (p := (q : ℝ≥0∞))
      (graphStageEquatorPairPlanes e b e) J₂
      (fun z ↦ ((graphStageActiveMarkedReference s e he b k p₀).map.val z ((),false),
        (graphStageActiveMarkedReference s e he b k p₀).map.val z ((),true)))
      (graphStageNativeEdgeSupport s e) 4 := {
    a.toGraphDiscPhysicalSlicedSection with
    map_zero := a.map_zero.trans (graphStageActiveMarkedReference_map s e he b k p₀).symm
    boundary := by
      intro x hx w
      simpa only [graphStageNativeEdgeSupport, mem_ofPred_eq, ite_eq_right he, mem_prod]
        using a.boundary x hx w }
  exact ⟨A.toGraphDiscSlicedRegularSection.toGraphDiscRegularSection,
    A.normalization, A.physical_orbit, a.zeroChart, a.zeroChart_source,
    a.zeroChart_at_zero, a.zeroChart_physical⟩

private theorem stageConstantPacket
    (Q : Submodule ℝ (F × F)) (y : UnitSphere × UnitSphere) (S : Set (UnitSphere × UnitSphere))
    (a : GraphConstantDiscMarkedSection (p := (q : ℝ≥0∞)) Q J₂ y S 2)
    (P : ℂ → Submodule ℝ (F × F)) (centre : ℂ → UnitSphere × UnitSphere) (κ : ℤ)
    (hP : P = fun _ : ℂ ↦ Q) (hc : centre = fun _ : ℂ ↦ y) (hκ : κ = 2) :
    ∃ d : GraphDiscRegularSection (p := (q : ℝ≥0∞)) P J₂ centre S κ,
      ∃ g : OpenPartialHomeomorph {x : RealCompactDiscW1p (p := (q : ℝ≥0∞)) P //
          d.residual x = 0} S,
        g.source = {x | x.val ∈ d.U} ∧ (g ⟨0, d.residual_zero⟩).val = y ∧
        ∀ x ∈ g.source, ∀ z ∈ closedDisc, d.map x.val z = (g x).val := by
  subst P
  subst centre
  subst κ
  exact ⟨a.toGraphDiscRegularSection, a.zeroChart, a.zeroChart_source,
    a.zeroChart_at_zero, a.zeroChart_physical⟩

/-- Assemble the whole original marked section from the actual active
edge packet, constructing every inactive factor internally. -/
theorem exists_graphStageDiscNativeMarkedSection_of_active (hq : 2 < q)
    (s : Finset E) (e : E) (he : e ∉ s) (b k : Bool) (p₀ : edgeStage s)
    (a₀ : GraphStageDiscActiveMarkedFactor (q := q) s e he b k p₀) :
    Nonempty (GraphDiscNativeMarkedSection (p := (q : ℝ≥0∞))
      (graphStageDiscPlanes s e b p₀) (potentialProductStructure (Dart E))
      (graphStageNativeMarkedReference s e he b k p₀) (2 * (Fintype.card E : ℤ) + 2)) := by
  let P := graphStageDiscFactorPlanes s e b p₀
  let κ : E → ℤ := fun j ↦ if j = e then 4 else 2
  let u₀ := graphStageActiveMarkedReference s e he b k p₀
  let Core (j : E) := GraphDiscRegularSection (p := (q : ℝ≥0∞)) (P j) J₂
    (fun z ↦ if j = e then (u₀.map.val z ((),false), u₀.map.val z ((),true))
      else (p₀.val (j,false), p₀.val (j,true)))
    (graphStageNativeEdgeSupport s j) (κ j)
  let Active (j : E) (d : Core j) : Prop :=
    ∃ N : GraphDiscSliceNormalization d.linearization,
      (∀ l : Fin 2, GraphDiscPhysicalOrbit (P j) (d.map 0) (d.frame 0)
        (graphDiscNormalizationOrbit N l) (graphDiscMarkedSource l)) ∧
      ∃ α : OpenPartialHomeomorph {x : N.slice.ker // d.residual x.val = 0}
          (DiscModuli (potentialProductStructure (Dart Unit)) 1
            (graphStageNativeActiveClass s e he b k p₀)),
        α.source = {x | x.val.val ∈ d.U} ∧
        α ⟨0, d.residual_zero⟩ = Quotient.mk _ u₀ ∧
        ∀ x ∈ α.source,
          ∃ u : MarkedDisc (potentialProductStructure (Dart Unit)) 1
              (graphStageNativeActiveClass s e he b k p₀),
            u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
            EqOn (fun z ↦ (u.map.val z ((),false), u.map.val z ((),true)))
              (d.map x.val.val) closedDisc ∧ α x = Quotient.mk _ u
  let Inactive (j : E) (d : Core j) : Prop :=
    ∃ g : OpenPartialHomeomorph {x : RealCompactDiscW1p (p := (q : ℝ≥0∞)) (P j) //
        d.residual x = 0} (graphStageNativeEdgeSupport s j),
      g.source = {x | x.val ∈ d.U} ∧
      (g ⟨0, d.residual_zero⟩).val = (p₀.val (j,false), p₀.val (j,true)) ∧
      ∀ x ∈ g.source, ∀ z ∈ closedDisc, d.map x.val z = (g x).val
  have hex (j : E) : ∃ d : Core j, (j = e → Active j d) ∧ (j ≠ e → Inactive j d) := by
    by_cases hje : j = e
    · subst j
      have hP : P e = graphStageEquatorPairPlanes e b e := by
        simp only [P, graphStageDiscFactorPlanes, ite_eq_right he]
      have hκ : κ e = 4 := by simp only [κ, ite_true]
      have hc : (fun z ↦ if e = e then (u₀.map.val z ((),false), u₀.map.val z ((),true))
          else (p₀.val (e,false), p₀.val (e,true))) =
          (fun z ↦ (u₀.map.val z ((),false), u₀.map.val z ((),true))) := by simp only [ite_true]
      obtain ⟨d, N, hN, α, hαS, hα₀, hα⟩ := stageActivePacket s e he b k p₀ a₀
        (P e) _ (κ e) hP hc hκ
      exact ⟨d, fun _ ↦ ⟨N, hN, α, hαS, hα₀, hα⟩, fun h ↦ False.elim (h rfl)⟩
    · let Q : Submodule ℝ (F × F) := if j ∈ s then
        graphConstantAntidiagonalPlanes (p₀.val (j,false)) 0
        else (roundDiscEquatorNativePlanes 0).prod (roundDiscEquatorNativePlanes 0)
      have hP : P j = fun _ : ℂ ↦ Q := by
        funext z
        by_cases hj : j ∈ s
        · simp only [P, graphStageDiscFactorPlanes, Q, ite_eq_left hj]
          rfl
        · simp only [P, graphStageDiscFactorPlanes, Q, ite_eq_right hj,
            graphStageEquatorPairPlanes, Prod.mk.injEq, hje, false_and, decide_false]
          rfl
      have ha : Nonempty (GraphConstantDiscMarkedSection (p := (q : ℝ≥0∞)) Q J₂
          (p₀.val (j,false), p₀.val (j,true)) (graphStageNativeEdgeSupport s j) 2) := by
        by_cases hj : j ∈ s
        · have hs : {y : UnitSphere × UnitSphere | y.2 = -y.1} = graphStageNativeEdgeSupport s j := by
            ext y
            simp only [graphStageNativeEdgeSupport, mem_ofPred_eq, ite_eq_left hj]
            constructor
            · intro h
              simpa only [coe_neg_sphere] using congrArg Subtype.val h
            · intro h
              apply Subtype.ext
              simpa only [coe_neg_sphere] using h
          have hp : p₀.val (j,true) = -p₀.val (j,false) := by
            apply Subtype.ext
            simpa only [edgeStage, mem_ofPred_eq, ite_eq_left hj, coe_neg_sphere] using p₀.property j
          simp only [Q, ite_eq_left hj]
          rw [← hs, hp]
          exact exists_graphConstantAntidiagonalDiscMarkedSection hq (p₀.val (j,false))
        · have hs : {y : UnitSphere × UnitSphere |
              y.1 ∈ roundDiscSphereEquator ∧ y.2 ∈ roundDiscSphereEquator} =
              graphStageNativeEdgeSupport s j := by
            ext y
            simp only [graphStageNativeEdgeSupport, mem_ofPred_eq, ite_eq_right hj]
          have hp : p₀.val (j,false) ∈ roundDiscSphereEquator ∧
              p₀.val (j,true) ∈ roundDiscSphereEquator := by
            have h : ∀ a : Bool, (p₀.val (j,a) : Vec3) 2 = 0 := by
              simpa only [ite_eq_right hj] using p₀.property j
            exact ⟨h false, h true⟩
          simp only [Q, ite_eq_right hj]
          rw [← hs]
          exact exists_graphConstantEquatorPairDiscMarkedSection hq
            ⟨(p₀.val (j,false), p₀.val (j,true)), hp⟩
      obtain ⟨a⟩ := ha
      have hκ : κ j = 2 := by simp only [κ, ite_eq_right hje]
      have hc : (fun z ↦ if j = e then (u₀.map.val z ((),false), u₀.map.val z ((),true))
          else (p₀.val (j,false), p₀.val (j,true))) =
          (fun _ : ℂ ↦ (p₀.val (j,false), p₀.val (j,true))) := by simp only [ite_eq_right hje]
      obtain ⟨d, g, hgS, hg₀, hg⟩ := stageConstantPacket Q
        (p₀.val (j,false), p₀.val (j,true)) (graphStageNativeEdgeSupport s j) a
        (P j) _ (κ j) hP hc hκ
      exact ⟨d, fun h ↦ False.elim (hje h), fun _ ↦ ⟨g, hgS, hg₀, hg⟩⟩
  choose d hA hI using hex
  obtain ⟨N, hN, α, hαS, hα₀, hα⟩ := hA e rfl
  have hi (j : {j : E // j ≠ e}) := hI j.val j.property
  choose g hgS hg₀ hg using hi
  have h := graphStageNativeMarkedSectionOfFactors s P e he b k p₀ u₀
    (graphStageActiveMarkedReference_mark s e he b k p₀) κ d N hN α hαS hα₀ hα g hgS hg₀ hg
  have hk (j : E) : κ j = 2 + (if j = e then (2 : ℤ) else 0) := by
    simp only [κ]
    split_ifs <;> norm_num
  have hsum : (∑ j, κ j) = 2 * (Fintype.card E : ℤ) + 2 := by
    simp_rw [hk]
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq', mul_comm]
  simpa only [hsum, graphStageDiscPlanes, P, graphStageNativeMarkedReference, u₀] using h

/-- Every original hemisphere branch on every mixed graph stage has its
actual native marked section. The active pair and all constant pairs
are constructed, with no supplied regularity or quotient-chart premise. -/
theorem exists_graphStageDiscNativeMarkedSection (hq : 2 < q)
    (s : Finset E) (e : E) (he : e ∉ s) (b k : Bool) (p₀ : edgeStage s) :
    Nonempty (GraphDiscNativeMarkedSection (p := (q : ℝ≥0∞))
      (graphStageDiscPlanes s e b p₀) (potentialProductStructure (Dart E))
      (graphStageNativeMarkedReference s e he b k p₀) (2 * (Fintype.card E : ℤ) + 2)) := by
  obtain ⟨a⟩ := exists_graphStageDiscActiveMarkedFactor hq s e he b k p₀
  exact exists_graphStageDiscNativeMarkedSection_of_active hq s e he b k p₀ a

end JainFirst.NativeInterface.V2
