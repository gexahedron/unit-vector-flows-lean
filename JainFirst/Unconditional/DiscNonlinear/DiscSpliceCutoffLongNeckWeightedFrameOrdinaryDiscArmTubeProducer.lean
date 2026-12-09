module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckWeightedFrameOrdinaryDiscArmReadback
public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.TubeSmooth
public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.CompactJets
public import JainFirst.Floer.GraphDiscSection

/-! The actual finite tube carried by the original old disc section produces
its smooth ambient vertical differential on the signed held-scale disc arm.
Its state derivative is that of the original map family on the original
Sobolev source. No geometry, new representative, or frame identity is
supplied at this layer; the downstream original endpoint geometry identifies
the returned derivative with the old inverse frame. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1950000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Pt" => (D → UnitSphere)
local notation "Ambient" => (D → Vec3)
local notation "ι" => sphereProductInclusion D
local notation "J₀" => potentialProductStructure D
local notation "hω" => (sphereProductForm_isSymplectic D).isNondegenerate

variable (s : Finset E) (c : RetainedOrdinaryDiscCarrier P s)

local notation "side" => c.2.1
local notation "a" => c.2.2
local notation "Lside" => sideBrane G.vertexConstraint (edgeStage s) side

variable (old : MarkedDisc (L := sideBrane G.vertexConstraint (edgeStage s) c.2.1)
    (potentialProductStructure (Dart E)) 1 c.2.2.1.val)
  {planesD : ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}
  (S : GraphDiscSection (p := 4) planesD (potentialProductStructure (Dart E))
    old.map.val.toFun (sideBrane G.vertexConstraint (edgeStage s) c.2.1))

local notation "Vdisc" => RealCompactDiscW1p (p := 4) planesD
local notation "μdisc" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jetDisc" => surfaceJet compactDiscNorm Floer.closedDisc

variable (f : DiscAutomorphism) (node ε : ℝ)

local notation "qD" => ordinaryMarkedDiscArmSource s c f node ε
local notation "g" => chordFlow (P.data s) (sideTime side)

/-- Produce the smooth ambient differential from `S.tube` before any
represented variation. Its state derivative acts on the exact old map
`S.map (t • v)`; no smooth spatial germ of a frame is assumed. -/
theorem exists_ordinaryMarkedDiscArm_oldTube_stateDerivative
    (hqSm : ContDiffOn ℝ ∞ qD Floer.closedStrip)
    (hq : MapsTo qD Floer.closedStrip Floer.closedDisc) :
    ∃ A : Point → Fibre →L[ℝ] Ambient,
      ContDiffOn ℝ ∞ A Floer.closedStrip ∧
      ∀ (ξ : ℂ → Fibre) (v : Vdisc), ContDiffOn ℝ ∞ ξ Floer.closedDisc →
        (v.val : ℂ → Fibre × Fibre × Fibre) =ᵐ[μdisc] jetDisc ξ →
        ∀ z ∈ Floer.closedStrip,
          HasFDerivAt (fun t : ℝ ↦ ι (g z.2 (S.map (t • v) (qD z))))
            ((1 : ℝ →L[ℝ] ℝ).smulRight (A z (ξ (qD z)))) 0 := by
  obtain ⟨value,tube,r,hr,hValue,_,hTube,hMap,_⟩ := S.tube
  have h0 : (0 : Vdisc) ∈ S.U := S.core_subset S.zero_core
  let Ω : Set (Point × Fibre) := Floer.closedStrip ×ˢ ball (0 : Fibre) r
  let emb (p : Point × Fibre) : (Fin 0 → ℝ) × ℂ × Fibre := (0,qD p.1,p.2)
  let τ (p : Point × Fibre) : Ambient :=
    ι (g p.1.2 (tube (emb p)))
  have hqProd : ContDiffOn ℝ ∞ (fun p : Point × Fibre ↦ qD p.1) Ω :=
    hqSm.comp contDiffOn_fst fun _ hp ↦ hp.1
  have hEmb : ContDiffOn ℝ ∞ emb Ω :=
    contDiffOn_const.prodMk (hqProd.prodMk contDiffOn_snd)
  have hTube' : ContMDiffOn 𝓘(ℝ, Point × Fibre) Iₛ ∞ (tube ∘ emb) Ω :=
    hTube.comp hEmb.contMDiffOn fun p hp ↦
      ⟨⟨0,h0,rfl⟩,hq hp.1,mem_ball_zero_iff.mp hp.2⟩
  have ht : ContMDiff 𝓘(ℝ, Point × Fibre) 𝓘(ℝ) ∞ (fun p : Point × Fibre ↦ p.1.2) :=
    (contDiff_snd.comp contDiff_fst).contMDiff
  have hTime : ContMDiffOn 𝓘(ℝ, Point × Fibre) (𝓘(ℝ).prod 𝓘(ℝ)) ∞
      (fun p : Point × Fibre ↦ (sideTime side,p.1.2)) Ω :=
    ((contMDiff_const (c := sideTime side)).prodMk ht).contMDiffOn
  have hτ : ContDiffOn ℝ ∞ τ Ω := by
    have hFlow := (chordFlow_contMDiff (P.data s) hω).comp_contMDiffOn (hTime.prodMk hTube')
    exact ((sphereProductInclusion_contMDiff D).comp_contMDiffOn hFlow).contDiffOn
  let A (z : Point) : Fibre →L[ℝ] Ambient := vertical τ z 0
  have hA : ContDiffOn ℝ ∞ A Floer.closedStrip :=
    contDiffOn_vertical_along hτ uniqueDiffOn_closedStrip contDiffOn_const
      (fun _ _ ↦ mem_ball_self hr)
  refine ⟨A,hA,?_⟩
  intro ξ v hξ hJet z hz
  let w : Floer.closedDisc := ⟨qD z,hq hz⟩
  let x : Fibre := ξ w
  have hU : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t • v ∈ S.U := by
    have hc : Continuous (fun t : ℝ ↦ t • v) := continuous_id.smul continuous_const
    exact hc.continuousAt.preimage_mem_nhds (S.open_U.mem_nhds (by simpa using h0))
  have hEq : (fun t : ℝ ↦ ι (g z.2 (S.map (t • v) w))) =ᶠ[𝓝 0] fun t ↦ τ (z,t • x) := by
    filter_upwards [hU] with t ht
    have hm := (hMap (t • v) ht w).2
    have hV : value v w = x := hValue ξ v hξ hJet w
    have hm' : S.map (t • v) w = tube ((0 : Fin 0 → ℝ),qD z,t • x) := by
      change S.map (t • v) w = tube ((0 : Fin 0 → ℝ),qD z,value (t • v) w) at hm
      simpa only [map_smul,ContinuousMap.smul_apply,hV] using hm
    exact congrArg (fun y ↦ ι (g z.2 y)) hm'
  have hSlice : ContDiffOn ℝ ∞ (fun y : Fibre ↦ τ (z,y)) (ball 0 r) :=
    hτ.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy ↦ ⟨hz,hy⟩
  have hV : HasFDerivAt (fun y : Fibre ↦ τ (z,y)) (A z) 0 :=
    ((hSlice.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))).differentiableAt (by simp)).hasFDerivAt
  have hLine : HasFDerivAt (fun t : ℝ ↦ t • x) ((1 : ℝ →L[ℝ] ℝ).smulRight x) 0 :=
    (hasFDerivAt_id (0 : ℝ)).smul_const x
  have hV' : HasFDerivAt (fun y : Fibre ↦ τ (z,y)) (A z) ((fun t : ℝ ↦ t • x) 0) := by
    simpa only [zero_smul] using hV
  have hFromTube := (hV'.comp (0 : ℝ) hLine).congr_of_eventuallyEq hEq
  have hLin : (A z).comp ((1 : ℝ →L[ℝ] ℝ).smulRight x) =
      ((1 : ℝ →L[ℝ] ℝ).smulRight (A z x)) := by
    apply ContinuousLinearMap.ext
    intro t
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,map_smul]
  simpa only [hLin,w,x] using hFromTube

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryMarkedDiscArm_oldTube_stateDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryMarkedDiscArm_oldTube_stateDerivative
