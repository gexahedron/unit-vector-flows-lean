module

public import JainFirst.Floer.GraphStageDiscIntrinsicEvaluationAssembly
public import JainFirst.Floer.GraphStageDiscIntrinsicEvaluationActive
public import JainFirst.Floer.GraphConstantDiscIntrinsicRound
public import JainFirst.Floer.GraphConstantDiscIntrinsicEquatorPair
public import JainFirst.Floer.GraphStageDiscNativeMarkedConstruction
public import JainFirst.Floer.GraphStageDiscNativeMarkedAssembly
public import JainFirst.Floer.GraphStageDiscActiveMarkedReference
public import JainFirst.Floer.GraphStageDiscActiveMarkedConstruction
public import JainFirst.Floer.GraphConstantDiscMarkedRound
public import JainFirst.Floer.GraphConstantDiscMarkedEquatorPair
public import JainFirst.Floer.GraphStageDiscTube
import all JainFirst.Floer.GraphStageDiscIntrinsicEvaluationAssembly
import all JainFirst.Floer.GraphStageDiscIntrinsicEvaluationActive
import all JainFirst.Floer.GraphConstantDiscIntrinsicRound
import all JainFirst.Floer.GraphConstantDiscIntrinsicEquatorPair
import all JainFirst.Floer.GraphStageDiscNativeMarkedConstruction
import all JainFirst.Floer.GraphDiscNativeEvaluation
import all JainFirst.EquatorRelativeArea
import all JainFirst.TiltedTorusRotations
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.Floer.RoundDiscProductConstantEquator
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
# Intrinsic evaluation on the same constructed original graph-stage section

The actual active hemisphere pair and every inactive antidiagonal or
equator pair are selected once. Their original physical sections feed
the whole native CR operator, original conformal quotient chart, and
literal intrinsic marked evaluation. Every kernel rank statement refers
to the same selected physical section and normalization.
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

local instance graphStageIntrinsicConstructionSliceNormedSpace
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) : NormedSpace ℝ S :=
  SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ) S

private theorem stageIntrinsicEquatorEmbedding :
    Prod.map (fun z : Circle ↦ (roundDiscSphereEquatorPoint z).val)
      (fun z : Circle ↦ (roundDiscSphereEquatorPoint z).val) =
      (fun z : Circle × Circle ↦ (equatorBraneParam z.1, equatorBraneParam z.2)) := by
  have h (z : Circle) : (roundDiscSphereEquatorPoint z).val = equatorBraneParam z := by
    change roundRiemannSphere ((z : ℂ) : OnePoint ℂ) =
      OnePoint.homeomorphSphere ((z : ℂ) : OnePoint ℂ)
    exact roundRiemannSphere_apply _
  funext z
  exact Prod.ext (h z.1) (h z.2)

variable {E : Type} [Fintype E] [DecidableEq E]
  {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "J₂" => discProductStructure TiltedTorus.sphereStructure TiltedTorus.sphereStructure

private theorem stageIntrinsicActivePacket
    (s : Finset E) (e : E) (he : e ∉ s) (b k : Bool) (p₀ : edgeStage s)
    (a : GraphStageDiscActiveMarkedFactor (q := q) s e he b k p₀)
    (ea : GraphDiscNativeEvaluation (X := a.normalization.slice.ker) ((𝓡 1).prod (𝓡 1))
      (fun z : Circle × Circle ↦ (equatorBraneParam z.1, equatorBraneParam z.2))
      (Subtype.val ⁻¹' a.U) (fun x z ↦ a.map x.val z)
      (a.linearization.comp a.normalization.slice.ker.subtypeL))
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
        Nonempty (GraphDiscNativeEvaluation (X := N.slice.ker) ((𝓡 1).prod (𝓡 1))
          (fun z : Circle × Circle ↦ (equatorBraneParam z.1, equatorBraneParam z.2))
          (Subtype.val ⁻¹' d.U) (fun x z ↦ d.map x.val z)
          (d.linearization.comp N.slice.ker.subtypeL)) ∧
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
    A.normalization, A.physical_orbit, ⟨ea⟩, a.zeroChart, a.zeroChart_source,
    a.zeroChart_at_zero, a.zeroChart_physical⟩

omit [Fintype E] [DecidableEq E] in
private theorem stageIntrinsicConstantPacket
    (s : Finset E) (j : E)
    (Q : Submodule ℝ (F × F)) (y : UnitSphere × UnitSphere) (S : Set (UnitSphere × UnitSphere))
    (a : GraphConstantDiscMarkedSection (p := (q : ℝ≥0∞)) Q J₂ y S 2)
    (eS : j ∈ s → Nonempty (GraphDiscNativeEvaluation (𝓡 2)
      (fun z : UnitSphere ↦ (z, -z)) a.U a.map a.linearization))
    (eC : j ∉ s → Nonempty (GraphDiscNativeEvaluation ((𝓡 1).prod (𝓡 1))
      (fun z : Circle × Circle ↦ (equatorBraneParam z.1, equatorBraneParam z.2))
      a.U a.map a.linearization))
    (P : ℂ → Submodule ℝ (F × F)) (centre : ℂ → UnitSphere × UnitSphere) (κ : ℤ)
    (hP : P = fun _ : ℂ ↦ Q) (hc : centre = fun _ : ℂ ↦ y) (hκ : κ = 2) :
    ∃ d : GraphDiscRegularSection (p := (q : ℝ≥0∞)) P J₂ centre S κ,
      (j ∈ s → Nonempty (GraphDiscNativeEvaluation (𝓡 2)
        (fun z : UnitSphere ↦ (z, -z)) d.U d.map d.linearization)) ∧
      (j ∉ s → Nonempty (GraphDiscNativeEvaluation ((𝓡 1).prod (𝓡 1))
        (fun z : Circle × Circle ↦ (equatorBraneParam z.1, equatorBraneParam z.2))
        d.U d.map d.linearization)) ∧
      ∃ g : OpenPartialHomeomorph {x : RealCompactDiscW1p (p := (q : ℝ≥0∞)) P //
          d.residual x = 0} S,
        g.source = {x | x.val ∈ d.U} ∧ (g ⟨0, d.residual_zero⟩).val = y ∧
        ∀ x ∈ g.source, ∀ z ∈ closedDisc, d.map x.val z = (g x).val := by
  subst P
  subst centre
  subst κ
  exact ⟨a.toGraphDiscRegularSection, eS, eC, a.zeroChart, a.zeroChart_source,
    a.zeroChart_at_zero, a.zeroChart_physical⟩

/-- Assemble the whole original marked section from the actual active
edge packet, constructing every inactive factor internally. -/
theorem exists_graphStageDiscIntrinsicSection_of_active (hq : 2 < q)
    (s : Finset E) (e : E) (he : e ∉ s) (b k : Bool) (p₀ : edgeStage s)
    (a₀ : GraphStageDiscActiveMarkedFactor (q := q) s e he b k p₀)
    (ea₀ : GraphDiscNativeEvaluation (X := a₀.normalization.slice.ker) ((𝓡 1).prod (𝓡 1))
      (fun z : Circle × Circle ↦ (equatorBraneParam z.1, equatorBraneParam z.2))
      (Subtype.val ⁻¹' a₀.U) (fun x z ↦ a₀.map x.val z)
      (a₀.linearization.comp a₀.normalization.slice.ker.subtypeL)) :
    ∃ D : GraphDiscNativeMarkedSection (p := (q : ℝ≥0∞))
      (graphStageDiscPlanes s e b p₀) (potentialProductStructure (Dart E))
      (graphStageNativeMarkedReference s e he b k p₀) (2 * (Fintype.card E : ℤ) + 2),
      Nonempty (GraphDiscNativeEvaluation (X := D.normalization.slice.ker)
        (nativeStageModel s) (nativeStageParam s)
        (Subtype.val ⁻¹' D.U) (fun x z ↦ D.map x.val z)
        (D.linearization.comp D.normalization.slice.ker.subtypeL)) := by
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
      Nonempty (GraphDiscNativeEvaluation (X := N.slice.ker) ((𝓡 1).prod (𝓡 1))
        (fun z : Circle × Circle ↦ (equatorBraneParam z.1, equatorBraneParam z.2))
        (Subtype.val ⁻¹' d.U) (fun x z ↦ d.map x.val z)
        (d.linearization.comp N.slice.ker.subtypeL)) ∧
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
    (j ∈ s → Nonempty (GraphDiscNativeEvaluation (𝓡 2)
      (fun z : UnitSphere ↦ (z, -z)) d.U d.map d.linearization)) ∧
    (j ∉ s → Nonempty (GraphDiscNativeEvaluation ((𝓡 1).prod (𝓡 1))
      (fun z : Circle × Circle ↦ (equatorBraneParam z.1, equatorBraneParam z.2))
      d.U d.map d.linearization)) ∧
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
      obtain ⟨d, hd⟩ := stageIntrinsicActivePacket s e he b k p₀ a₀ ea₀
        (P e) _ (κ e) hP hc hκ
      exact ⟨d, fun _ ↦ hd, fun h ↦ False.elim (h rfl)⟩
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
      let Input (R : Submodule ℝ (F × F)) : Prop :=
        ∃ a : GraphConstantDiscMarkedSection (p := (q : ℝ≥0∞)) R J₂
          (p₀.val (j,false), p₀.val (j,true)) (graphStageNativeEdgeSupport s j) 2,
          (j ∈ s → Nonempty (GraphDiscNativeEvaluation (𝓡 2)
            (fun z : UnitSphere ↦ (z, -z)) a.U a.map a.linearization)) ∧
          (j ∉ s → Nonempty (GraphDiscNativeEvaluation ((𝓡 1).prod (𝓡 1))
            (fun z : Circle × Circle ↦ (equatorBraneParam z.1, equatorBraneParam z.2))
            a.U a.map a.linearization))
      have ha : Input Q := by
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
          have hQ : Q = graphConstantAntidiagonalPlanes (p₀.val (j,false)) 0 := by
            simp only [Q, ite_eq_left hj]
          rw [hQ]
          dsimp only [Input]
          rw [← hs, hp]
          obtain ⟨a, _, ea⟩ := exists_graphConstantAntidiagonalDiscIntrinsicSection hq (p₀.val (j,false))
          exact ⟨a, fun _ ↦ ea, fun h ↦ False.elim (h hj)⟩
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
          have hQ : Q = (roundDiscEquatorNativePlanes 0).prod (roundDiscEquatorNativePlanes 0) := by
            simp only [Q, ite_eq_right hj]
          rw [hQ]
          dsimp only [Input]
          rw [← hs]
          have hp' : (p₀.val (j,false), p₀.val (j,true)) ∈
              Set.prod roundDiscSphereEquator roundDiscSphereEquator := hp
          obtain ⟨a, ea⟩ := exists_graphConstantEquatorPairDiscIntrinsicSection hq
            ⟨(p₀.val (j,false), p₀.val (j,true)), hp'⟩
          have hEmbed : (fun z : Circle × Circle ↦
              ((roundDiscSphereEquatorPoint z.1).val, (roundDiscSphereEquatorPoint z.2).val)) =
              (fun z : Circle × Circle ↦ (equatorBraneParam z.1, equatorBraneParam z.2)) :=
            stageIntrinsicEquatorEmbedding
          rw [hEmbed] at ea
          exact ⟨a, fun h ↦ False.elim (hj h), fun _ ↦ ea⟩
      obtain ⟨a, eS, eC⟩ := ha
      have hκ : κ j = 2 := by simp only [κ, ite_eq_right hje]
      have hc : (fun z ↦ if j = e then (u₀.map.val z ((),false), u₀.map.val z ((),true))
          else (p₀.val (j,false), p₀.val (j,true))) =
          (fun _ : ℂ ↦ (p₀.val (j,false), p₀.val (j,true))) := by simp only [ite_eq_right hje]
      obtain ⟨d, hd⟩ := stageIntrinsicConstantPacket s j Q
        (p₀.val (j,false), p₀.val (j,true)) (graphStageNativeEdgeSupport s j) a eS eC
        (P j) _ (κ j) hP hc hκ
      exact ⟨d, fun h ↦ False.elim (hje h), fun _ ↦ hd⟩
  choose d hA hI using hex
  obtain ⟨N, hN, ⟨eA⟩, α, hαS, hα₀, hα⟩ := hA e rfl
  have hi (j : {j : E // j ≠ e}) := hI j.val j.property
  let eIS (j : {j : E // j ≠ e}) (hj : j.val ∈ s) := Classical.choice ((hi j).1 hj)
  let eIC (j : {j : E // j ≠ e}) (hj : j.val ∉ s) := Classical.choice ((hi j).2.1 hj)
  choose g hgS hg₀ hg using fun j ↦ (hi j).2.2
  have h := graphStageIntrinsicSectionOfFactors s P e he b k p₀ u₀
    (graphStageActiveMarkedReference_mark s e he b k p₀) κ d N hN α hαS hα₀ hα g hgS hg₀ hg
    eA eIS eIC
  have hk (j : E) : κ j = 2 + (if j = e then (2 : ℤ) else 0) := by
    simp only [κ]
    split_ifs <;> norm_num
  have hsum : (∑ j, κ j) = 2 * (Fintype.card E : ℤ) + 2 := by
    simp_rw [hk]
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq', mul_comm]
  rw [hsum] at h
  simpa only [graphStageDiscPlanes, P, graphStageNativeMarkedReference, u₀] using h

/-- Every original hemisphere branch on every mixed graph stage has its
actual native marked section. The active pair and all constant pairs
are constructed, with no supplied regularity or quotient-chart premise. -/
theorem exists_graphStageDiscIntrinsicSection (hq : 2 < q)
    (s : Finset E) (e : E) (he : e ∉ s) (b k : Bool) (p₀ : edgeStage s) :
    ∃ D : GraphDiscNativeMarkedSection (p := (q : ℝ≥0∞))
      (graphStageDiscPlanes s e b p₀) (potentialProductStructure (Dart E))
      (graphStageNativeMarkedReference s e he b k p₀) (2 * (Fintype.card E : ℤ) + 2),
      Nonempty (GraphDiscNativeEvaluation (X := D.normalization.slice.ker)
        (nativeStageModel s) (nativeStageParam s)
        (Subtype.val ⁻¹' D.U) (fun x z ↦ D.map x.val z)
        (D.linearization.comp D.normalization.slice.ker.subtypeL)) := by
  obtain ⟨a, ⟨ea⟩⟩ := exists_graphStageDiscActiveIntrinsicFactor hq s e he b k p₀
  rw [stageIntrinsicEquatorEmbedding] at ea
  exact exists_graphStageDiscIntrinsicSection_of_active hq s e he b k p₀ a ea

end JainFirst.NativeInterface.V2
