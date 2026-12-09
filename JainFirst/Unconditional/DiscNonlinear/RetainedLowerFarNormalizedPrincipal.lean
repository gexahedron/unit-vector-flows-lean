module

public import JainFirst.Unconditional.DiscNonlinear.RetainedLowerFarNormalizedChart

/-! At a fixed far lower point of the original retained section, the
normalized chart straightens the round physical almost complex structure
on the genuine fibre ball wherever the fixed original dart chart is
defined. Its pointwise specialization is to the *actual* pair principal
when the datum has the original round lower boundary structure. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise NativeInterface.V2 NativeDiscFacePreglue TrineTraceTwo

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ i, Fin 3 ≃ G.Incident i} {s : Finset E}
  {A : StripData (sphereProductForm (Dart E))} {x : mixedStageChord G A s}
  {node ε δ : ℝ} {hε : 0 < ε}

variable {b : MaslovTwoEvaluationFiber (potentialProductStructure (Dart E)) (fun (B : DiscClass (M := Dart E → UnitSphere) G.vertexConstraint) ↦ mixedStageDiscMaslov G φ none B) (sideChordPoint x false)}

variable (Q : RetainedNativeDiscSection A x (graphBranes G φ Floer.V2.Label.vertex)
  (nativeStageBrane s) (fibrePreglue (A := A) (L₀ := G.vertexConstraint) (L₁ := edgeStage s) (x := x) (upper := false) (J := (potentialProductStructure (Dart E))) (μ := (fun (B : DiscClass (M := Dart E → UnitSphere) G.vertexConstraint) ↦ mixedStageDiscMaslov G φ none B)) (sphereProductForm_isSymplectic (Dart E)).isNondegenerate b node (ε := ε) hε) δ)

local notation "OF" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "OP" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "OT" => (V → C3)

local notation "J₀" => potentialProductStructure (Dart E)

/-- The original round structure at the actual displaced physical tube
point, pulled back by precisely the derivative of this same vertical
fibre. No frame or chart is reselected. -/
def retainedLowerFramedRound (r : ℝ) (v : OF) (hv : v ∈ ball 0 Q.tube.radius) : OF →L[ℝ] OF :=
  let e := Q.tube.tube_frame (r,0) v hv
  e.toContinuousLinearMap.comp (((J₀).toEndomorphism (Q.tube.tube ((r,0),v))).comp
    e.symm.toContinuousLinearMap)

private theorem lowerFar_compact_eq_spatial (r : ℝ) (v : OF) :
    Q.tube.compactTube ((stripParameter r,chordStart),v) = Q.tube.tube ((r,0),v) := by
  rw [← show chordParameter (0:ℝ)=chordStart from projIcc_left zero_le_one]
  exact Q.tube.compactTube_pullback (r,0) v

private theorem lowerFar_read_derivative_round (r : ℝ) (v : OF) (hv : v ∈ ball 0 Q.tube.radius)
    (hd : lowerGraphDomain φ (x.val chordStart) x.property.1 (Q.tube.tube ((r,0),v))) :
    DifferentiableAt ℝ (retainedLowerFarRead Q r) v ∧
    ∀ w : OF, fderiv ℝ (retainedLowerFarRead Q r) v (retainedLowerFramedRound Q r v hv w) =
      Complex.I • fderiv ℝ (retainedLowerFarRead Q r) v w := by
  let F := lowerGraphRead φ (x.val chordStart) x.property.1
  let Y : OF → OP := fun a ↦ Q.tube.tube ((r,0),a)
  let e := Q.tube.tube_frame (r,0) v hv
  have he : retainedLowerFarRead Q r = F ∘ Y := by
    funext a
    change F (Q.tube.compactTube ((stripParameter r,chordStart),a)) = F (Y a)
    rw [lowerFar_compact_eq_spatial Q]
  have hClosed : (r,(0:ℝ)) ∈ closedStrip := by simp [closedStrip]
  have hsm : ContMDiffOn 𝓘(ℝ,OF) Iₛ ∞ Y (ball 0 Q.tube.radius) :=
    Q.tube.tube_smooth.comp (show ContDiff ℝ ∞ (fun a : OF ↦ ((r,(0:ℝ)),a)) from
      contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn (fun a ha ↦ ⟨hClosed,ha⟩)
  have hy : MDifferentiableAt 𝓘(ℝ,OF) Iₛ Y v :=
    ((hsm v hv).contMDiffAt (isOpen_ball.mem_nhds hv)).mdifferentiableAt (by simp)
  have hP := lowerGraphRead_isPseudoholomorphicAt φ (x.val chordStart) x.property.1 hd
  have hf : MDifferentiableAt Iₛ 𝓘(ℝ,OT) F (Y v) := hP.mdifferentiableAt
  have hchain := mfderiv_comp v hf hy
  rw [mfderiv_eq_fderiv] at hchain
  have hRead (a : OF) : fderiv ℝ (retainedLowerFarRead Q r) v a =
      mfderiv Iₛ 𝓘(ℝ,OT) F (Y v) (e.symm a) := by
    rw [he]
    exact (DFunLike.congr_fun hchain a).trans
      (congrArg (mfderiv Iₛ 𝓘(ℝ,OT) F (Y v)) (Q.tube.tube_frame_symm (r,0) v hv a).symm)
  constructor
  · rw [he]; exact mdifferentiableAt_iff_differentiableAt.mp (hf.comp v hy)
  · intro w
    rw [hRead,hRead]
    change mfderiv Iₛ 𝓘(ℝ,OT) F (Y v) (e.symm (e (J₀ (Y v) (e.symm w)))) = _
    rw [e.symm_apply_apply]
    have h := hP.mfderiv_apply_commute (e.symm w)
    rw [SmoothAlmostComplexStructure.ofComplexManifold_apply] at h
    exact h

/-- At every small point of the true frozen chart, the complete normalized
derivative carries the displaced original framed round structure to its
constant value at zero. No legal-trace hypothesis is needed. -/
theorem retainedLowerFarNormalized_intertwines_round {r : ℝ} (hfar : 1/4 ≤ |r-node|)
    (v : OF) (hv : v ∈ ball 0 Q.tube.radius)
    (hd : lowerGraphDomain φ (x.val chordStart) x.property.1 (Q.tube.tube ((r,0),v))) :
    (fderiv ℝ (retainedLowerFarNormalized Q r) v).comp (retainedLowerFramedRound Q r v hv) =
      (retainedLowerFramedRound Q r 0 (mem_ball_self Q.tube.radius_pos)).comp
        (fderiv ℝ (retainedLowerFarNormalized Q r) v) := by
  let C := retainedLowerFarRead Q r
  let H := retainedLowerFarNormalized Q r
  let M := fderiv ℝ C 0
  have hM : M.IsInvertible := (retainedLowerFarRead_germ Q hfar).2.2.1
  have hbase : Q.tube.tube ((r,0),0) = x.val chordStart :=
    (lowerFar_compact_eq_spatial Q r 0).symm.trans (retainedLowerPreglue_far_zero Q hfar)
  have hd0 : lowerGraphDomain φ (x.val chordStart) x.property.1 (Q.tube.tube ((r,0),0)) := by
    rw [hbase]; exact (lowerGraphRead_at_centre φ (x.val chordStart) x.property.1).1
  have hzero := (lowerFar_read_derivative_round Q r 0 (mem_ball_self Q.tube.radius_pos) hd0).2
  obtain ⟨hC,hvJ⟩ := lowerFar_read_derivative_round Q r v hv hd
  have hh (w : OF) : M (fderiv ℝ H v w) = fderiv ℝ C v w := by
    have hh' : fderiv ℝ H v = M.inverse.comp (fderiv ℝ C v) :=
      (M.inverse.hasFDerivAt.comp v hC.hasFDerivAt).fderiv
    rw [hh']; exact hM.self_apply_inverse _
  apply ContinuousLinearMap.ext
  intro w
  apply hM.injective
  change M (fderiv ℝ H v (retainedLowerFramedRound Q r v hv w)) =
    M (retainedLowerFramedRound Q r 0 (mem_ball_self Q.tube.radius_pos) (fderiv ℝ H v w))
  calc
    _ = Complex.I • fderiv ℝ C v w := (hh _).trans (hvJ w)
    _ = Complex.I • M (fderiv ℝ H v w) := congrArg (fun z : OT ↦ Complex.I • z) (hh w).symm
    _ = _ := (hzero (fderiv ℝ H v w)).symm

/-- The selected ordinary datum's proved lower boundary readout specializes
the result to its genuine native pair principal. This uses pointwise
roundness of the physical structure, not equality of two coefficient
readers or a freely chosen map. The original-W caller obtains this directly
from `OrdinaryStage.roundBoundaryData` for every stage, including the base. -/
theorem retainedLowerFarNormalized_intertwines_pair {r : ℝ} (hfar : 1/4 ≤ |r-node|)
    (hround : ∀ y : OP, A.complexStructure.tangentEndomorphism (0,y) = (J₀).toEndomorphism y) :
    ∀ᶠ v in 𝓝 (0:OF), v ∈ ball 0 Q.tube.radius ∧
      (fderiv ℝ (retainedLowerFarNormalized Q r) v).comp (Q.tube.pairPrincipalInFrame A (r,0) v) =
        (Q.tube.pairPrincipalInFrame A (r,0) 0).comp (fderiv ℝ (retainedLowerFarNormalized Q r) v) := by
  let p := x.val chordStart
  have hp : p ∈ G.vertexConstraint := x.property.1
  let Y : OF → OP := fun a ↦ Q.tube.compactTube ((stripParameter r,chordStart),a)
  let F := lowerGraphRead φ p hp
  have hbase : Y 0 = p := retainedLowerPreglue_far_zero Q hfar
  have hY : MDifferentiableAt 𝓘(ℝ,OF) Iₛ Y 0 := (Q.frozenLower_compact_localDiffeomorph r
    (mem_ball_self Q.tube.radius_pos)).mdifferentiableAt (by simp)
  have hf : F p = 0 := (lowerGraphRead_at_centre φ p hp).2
  have hFt : Tendsto F (𝓝 p) (𝓝 0) := hf ▸ (lowerGraphRead_isPseudoholomorphicAt φ p hp
    (lowerGraphRead_at_centre φ p hp).1).mdifferentiableAt.continuousAt.tendsto
  have H := lowerGraph_original_inverse_germs φ p hp
  have hd : ∀ᶠ y in 𝓝 p, lowerGraphDomain φ p hp y := by
    filter_upwards [H.1,hFt.eventually H.2] with y he hg
    exact he ▸ hg.1
  have ht : Tendsto Y (𝓝 0) (𝓝 p) := by simpa only [hbase] using hY.continuousAt.tendsto
  have he (v : OF) (hv : v ∈ ball 0 Q.tube.radius) :
      Q.tube.pairPrincipalInFrame A (r,0) v = retainedLowerFramedRound Q r v hv := by
    simp only [SpatialStripTube.pairPrincipalInFrame,dite_eq_left hv,retainedLowerFramedRound]
    rw [hround]
  filter_upwards [ht.eventually hd,ball_mem_nhds (0:OF) Q.tube.radius_pos] with v hvD hv
  refine ⟨hv,?_⟩
  rw [he v hv,he 0 (mem_ball_self Q.tube.radius_pos)]
  apply retainedLowerFarNormalized_intertwines_round Q hfar v hv
  rw [← lowerFar_compact_eq_spatial Q r v]; exact hvD

end JainFirst.Unconditional.DiscNonlinear

/-- info: 'JainFirst.Unconditional.DiscNonlinear.retainedLowerFarNormalized_intertwines_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.retainedLowerFarNormalized_intertwines_round

/-- info: 'JainFirst.Unconditional.DiscNonlinear.retainedLowerFarNormalized_intertwines_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.retainedLowerFarNormalized_intertwines_pair
