module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardCompactTube
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardCompactValues
public import JainFirst.Floer.V4.PairExistence.SpatialSpliceFeatureBackground

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Continuity of the **original physical glued map** on the
compactified closed strip. The moving coordinate representative is
read in its actual source gauge. The buffered middle has the exact
finite Darboux formula from the retained tube; the actual native map
uses the same tube, not a homotopic continuation or a new selection. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
open TauCeti.Floer (pregluingCutoff contDiff_pregluingCutoff)

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Mid" => (Set.prod (Ioo (-2 : ℝ) 2) (Icc (0 : ℝ) 1))
local instance forwardPhysicalMapFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] {δ : ℝ}
  {PL PR : Bool → ℝ → Submodule ℝ E}
  (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
  (S : SpatialStripTube I (M := M) δ PL) (T : SpatialStripTube I (M := M) δ PR)
  (eL eR : E ≃L[ℝ] E)

local notation "F" ℓ:max => (tube ψ S T eL eR ℓ)
local notation "Φ" ℓ:max => (coordinate ψ S T eL eR ℓ)
local notation "K" ℓ:max => (compactifiedTube ψ S T eL eR ℓ)

/-- All the same finite-buffer equalities produced by the retained neck
geometry give joint middle continuity, including the two seams. There
is no assumption of joint continuity of the completed native tubes or
of their weak solutions. -/
theorem continuousOn_cylindrical_middleTube_of_retainedFeature
    {α X Y : Type} [TopologicalSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (len : α → ℝ) (hlen : Continuous len) {r : ℝ}
    (L : Point → X) (R : Point → Y) (hL : ContDiffOn ℝ ∞ L closedStrip)
    (hR : ContDiffOn ℝ ∞ R closedStrip)
    (Λ : (X × Y × ℝ) × E → E) (O : Set ((X × Y × ℝ) × E)) (hΛ : ContinuousOn Λ O)
    (hDom : ∀ p z, z ∈ Mid → ∀ x ∈ ball (0 : E) r,
      (spatialSpliceMiddleFeature L R (len p) z,x) ∈ O)
    (hΦ : ∀ p z, z ∈ Mid → ∀ x ∈ ball (0 : E) r,
      (Φ (len p)) z x = Λ (spatialSpliceMiddleFeature L R (len p) z,x))
    (hTarget : ∀ p z, z ∈ Mid → ∀ x ∈ ball (0 : E) r, (Φ (len p)) z x ∈ ψ.target)
    (hLeft : ∀ p z, z ∈ Mid → ∀ x ∈ ball (0 : E) r, z.1 ≤ -1 →
      (fibreJacobian ψ S T (len p) z).1.IsInvertible ∧ S.tube (z+(len p,0),eL x) ∈ ψ.source)
    (hRight : ∀ p z, z ∈ Mid → ∀ x ∈ ball (0 : E) r, 1 ≤ z.1 →
      (fibreJacobian ψ S T (len p) z).2.IsInvertible ∧ T.tube (z-(len p,0),eR x) ∈ ψ.source) :
    ContinuousOn (fun p : α × (Point × E) ↦ (F (len p.1)) p.2)
      (univ ×ˢ (Mid ×ˢ ball 0 r)) := by
  let V : Set (α × (Point × E)) := univ ×ˢ (Mid ×ˢ ball 0 r)
  let a (p : α × (Point × E)) : ℝ × Point := (len p.1,p.2.1)
  have ha : Continuous a := (hlen.comp continuous_fst).prodMk continuous_snd.fst
  let plus (p : ℝ × Point) : Point := p.2 + (p.1, 0)
  let minus (p : ℝ × Point) : Point := p.2 - (p.1, 0)
  have hp : Continuous plus := continuous_snd.add (continuous_fst.prodMk continuous_const)
  have hm : Continuous minus := continuous_snd.sub (continuous_fst.prodMk continuous_const)
  have hps : MapsTo plus (univ ×ˢ closedStrip) closedStrip := by
    intro p hz
    simpa [plus] using hz.2
  have hms : MapsTo minus (univ ×ˢ closedStrip) closedStrip := by
    intro p hz
    simpa [minus] using hz.2
  have hc : Continuous (fun p : ℝ × Point ↦ pregluingCutoff p.2.1) :=
    (contDiff_pregluingCutoff (n := (⊤ : ℕ∞))).continuous.comp continuous_snd.fst
  have hz : ContinuousOn (fun p : ℝ × Point ↦ spatialSpliceMiddleFeature L R p.1 p.2)
      (univ ×ˢ closedStrip) :=
    (hL.continuousOn.comp hp.continuousOn hps).prodMk
      ((hR.continuousOn.comp hm.continuousOn hms).prodMk hc.continuousOn)
  have hζ := hz.comp ha.continuousOn (fun p (hp : p ∈ V) ↦ ⟨mem_univ _,hp.2.1.2⟩)
  let b (p : α × (Point × E)) := (spatialSpliceMiddleFeature L R (len p.1) p.2.1,p.2.2)
  have hb : ContinuousOn b V := hζ.prodMk continuous_snd.snd.continuousOn
  have hB := hΛ.comp hb (fun p hp ↦ hDom p.1 p.2.1 hp.2.1 p.2.2 hp.2.2)
  have hC : MapsTo (Λ ∘ b) V ψ.target := by
    intro p hp
    change Λ (spatialSpliceMiddleFeature L R (len p.1) p.2.1,p.2.2) ∈ ψ.target
    rw [← hΦ p.1 p.2.1 hp.2.1 p.2.2 hp.2.2]
    exact hTarget p.1 p.2.1 hp.2.1 p.2.2 hp.2.2
  have hD := ψ.contMDiffOn_invFun.continuousOn.comp hB hC
  refine hD.congr ?_
  intro p hp
  exact (tube_eq_buffered_chartCoordinate ψ S T eL eR (len p.1) p.2.1 p.2.2
    (hLeft p.1 p.2.1 hp.2.1 p.2.2 hp.2.2)
    (hRight p.1 p.2.1 hp.2.1 p.2.2 hp.2.2)).trans
      (congrArg (fun z : E ↦ ψ.symm z) (hΦ p.1 p.2.1 hp.2.1 p.2.2 hp.2.2))

variable {α : Type} [TopologicalSpace α] {a₀ : α}
  {P : α → Bool → ℝ → Submodule ℝ E}
local notation "Source" p:max => (StripW1p δ (P p) 4)

/-- A continuous state family in its exact fixed-base gauge yields
continuity of the very same completed native physical maps. A stored
equality of compactified tubes is unnecessary: uniqueness of the
continuous compactified readout follows from their literal equality
on every finite physical strip point. -/
theorem continuous_cylindrical_originalPhysicalMaps_of_gauge
    (G : ContinuousWeightedSourceGaugeFamily P a₀) (hδ : 0 ≤ δ)
    (T₀ : SpatialStripTube I (M := M) δ (P a₀))
    (len : G.neighborhood → ℝ)
    (U : ∀ p : G.neighborhood, SpatialStripTube I (M := M) δ (P p.val))
    (x : G.neighborhood → Source a₀) (hx : Continuous x) {r : ℝ}
    (hRad : ∀ p, (U p).radius = r)
    (hRegion : ∀ p, (G.gauge p).sourceEquiv δ hδ 4 (x p) ∈ (U p).region)
    (hTube : ∀ p, (U p).tube = F (len p))
    (hCompact : ContinuousOn (fun q : G.neighborhood × (Square × E) ↦ (K (len q.1)) q.2)
      (univ ×ˢ ((univ : Set Square) ×ˢ ball (0 : E) r))) :
    Continuous (fun p ↦ (U p).map ((G.gauge p).sourceEquiv δ hδ 4 (x p))) := by
  let y (p : G.neighborhood) := (G.gauge p).sourceEquiv δ hδ 4 (x p)
  let cv (p : G.neighborhood) := (U p).compactValues (y p)
  have hcv : Continuous cv := continuous_iff_continuousAt.2 (fun p ↦
    continuousAt_cylindrical_compactValues_of_gauge G hδ T₀ U x p hx.continuousAt
      (hRegion p) (Eventually.of_forall hRegion))
  have hBall (p : G.neighborhood) (q : Square) : cv p q ∈ ball (0 : E) r := by
    rw [← hRad p]
    exact (U p).compactValues_ball (y p) q
  let g (p : G.neighborhood × Square) : G.neighborhood × (Square × E) :=
    (p.1,p.2,cv p.1 p.2)
  have hg : Continuous g := continuous_fst.prodMk
    (continuous_snd.prodMk (continuous_eval.comp ((hcv.comp continuous_fst).prodMk continuous_snd)))
  have hTot := hCompact.comp_continuous hg (fun p ↦ ⟨mem_univ _,mem_univ _,hBall p.1 p.2⟩)
  let gC (p : G.neighborhood) : C(Square,M) :=
    ⟨fun z ↦ (K (len p)) (z,cv p z),hTot.comp (continuous_const.prodMk continuous_id)⟩
  have hgC : Continuous gC := ContinuousMap.continuous_of_continuous_uncurry gC hTot
  apply hgC.congr
  intro p
  apply compactStripMap_ext
  intro s t
  have hT : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
  change (K (len p)) ((stripParameter s,t),cv p (stripParameter s,t)) =
    (U p).compactTube ((stripParameter s,t),cv p (stripParameter s,t))
  rw [← hT, compactifiedTube_pullback ψ S T eL eR (len p) (s,(t : ℝ)),
      (U p).compactTube_pullback (s,(t : ℝ)), hTube p]

/-- The selected correction is normally transported in a gauge
centred at this one reference length only. The literal same physical
map is nonetheless continuous *at that length*. The open-radius
constraint on compactified fibres holds whenever its every point
lies in the original fibre ball, using compactness of the square. -/
theorem continuousAt_cylindrical_originalPhysicalMaps_of_gauge
    (G : ContinuousWeightedSourceGaugeFamily P a₀) (hδ : 0 ≤ δ)
    (T₀ : SpatialStripTube I (M := M) δ (P a₀))
    (len : G.neighborhood → ℝ)
    (U : ∀ p : G.neighborhood, SpatialStripTube I (M := M) δ (P p.val))
    (x : G.neighborhood → Source a₀) (q : G.neighborhood) (hx : ContinuousAt x q) {r : ℝ}
    (hRad : ∀ p, (U p).radius = r)
    (hq : (G.gauge q).sourceEquiv δ hδ 4 (x q) ∈ (U q).region)
    (hRegion : ∀ᶠ p in 𝓝 q, (G.gauge p).sourceEquiv δ hδ 4 (x p) ∈ (U p).region)
    (hTube : ∀ p, (U p).tube = F (len p))
    (hCompact : ContinuousOn (fun p : G.neighborhood × (Square × E) ↦ (K (len p.1)) p.2)
      (univ ×ˢ ((univ : Set Square) ×ˢ ball (0 : E) r))) :
    ContinuousAt (fun p ↦ (U p).map ((G.gauge p).sourceEquiv δ hδ 4 (x p))) q := by
  let y (p : G.neighborhood) := (G.gauge p).sourceEquiv δ hδ 4 (x p)
  let cv (p : G.neighborhood) := (U p).compactValues (y p)
  have hcv : ContinuousAt cv q :=
    continuousAt_cylindrical_compactValues_of_gauge G hδ T₀ U x q hx hq hRegion
  have hBall (p : G.neighborhood) (z : Square) : cv p z ∈ ball (0 : E) r := by
    rw [← hRad p]
    exact (U p).compactValues_ball (y p) z
  let V : Set C(Square,E) := ball 0 r
  have hcvV (p : G.neighborhood) : cv p ∈ V := by
    obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty :
      ((univ : Set Square)).Nonempty) (cv p).continuous.norm.continuousOn
    have hc : ‖cv p‖ ≤ ‖cv p z‖ :=
      (ContinuousMap.norm_le (cv p) (norm_nonneg _)).2 (fun w ↦ hz (mem_univ w))
    exact mem_ball_zero_iff.mpr (hc.trans_lt (mem_ball_zero_iff.mp (hBall p z)))
  let F' (p : (G.neighborhood × V) × Square) : M :=
    (K (len p.1.1)) (p.2,(p.1.2.val : C(Square,E)) p.2)
  have hF' : Continuous F' := by
    let g (p : (G.neighborhood × V) × Square) : G.neighborhood × (Square × E) :=
      (p.1.1,p.2,(p.1.2.val : C(Square,E)) p.2)
    have hg : Continuous g := continuous_fst.fst.prodMk (continuous_snd.prodMk
      (continuous_eval.comp ((continuous_subtype_val.comp continuous_fst.snd).prodMk continuous_snd)))
    exact hCompact.comp_continuous hg (fun p ↦ ⟨mem_univ _,mem_univ _,
      mem_ball_zero_iff.mpr (((p.1.2.val).norm_coe_le_norm _).trans_lt
        (mem_ball_zero_iff.mp p.1.2.property))⟩)
  let f (p : G.neighborhood × V) : C(Square,M) :=
    ⟨fun z ↦ F' (p,z),hF'.comp (continuous_const.prodMk continuous_id)⟩
  have hf : Continuous f := ContinuousMap.continuous_of_continuous_uncurry f hF'
  have hSub : ContinuousAt (fun p ↦ (⟨cv p,hcvV p⟩ : V)) q :=
    ((show Topology.IsInducing (Subtype.val : V → C(Square,E)) from Topology.IsInducing.induced _).continuousAt_iff).2 hcv
  have hRead : ContinuousAt (fun p ↦ f (p,⟨cv p,hcvV p⟩)) q :=
    hf.continuousAt.comp (continuousAt_id.prodMk hSub)
  have hSame (p : G.neighborhood) : f (p,⟨cv p,hcvV p⟩) = (U p).map (y p) := by
    apply compactStripMap_ext
    intro s t
    have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
    change (K (len p)) ((stripParameter s,t),cv p (stripParameter s,t)) =
      (U p).compactTube ((stripParameter s,t),cv p (stripParameter s,t))
    rw [← ht, compactifiedTube_pullback ψ S T eL eR (len p) (s,(t : ℝ)),
      (U p).compactTube_pullback (s,(t : ℝ)), hTube p]
  exact hRead.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ (hSame p).symm)

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice.continuousOn_cylindrical_middleTube_of_retainedFeature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice.continuousOn_cylindrical_middleTube_of_retainedFeature

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice.continuous_cylindrical_originalPhysicalMaps_of_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice.continuous_cylindrical_originalPhysicalMaps_of_gauge

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice.continuousAt_cylindrical_originalPhysicalMaps_of_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.DirectSplice.continuousAt_cylindrical_originalPhysicalMaps_of_gauge
