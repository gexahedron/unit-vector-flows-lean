module

public import JainFirst.Unconditional.DiscNonlinear.RetainedLowerPreglueFarCentre
public import JainFirst.Unconditional.DiscNonlinear.RetainedLowerFrozenFibreInverse
public import JainFirst.Unconditional.DiscNonlinear.LowerTrineGraphInverse
import all JainFirst.Unconditional.DiscNonlinear.LowerTrineGraphInverse
import TauCeti.Analysis.Calculus.FDeriv.Submodule

/-! The physically anchored lower normalized chart, in the coordinates of the
unchanged retained row. The terminal boundary hypothesis is only the exact old
radius-wise nonlinear trace contract, not a local inverse or a tangent-space
identification. The original-W caller supplies it without any new input. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise NativeInterface.V2 NativeDiscFacePreglue TrineTraceTwo

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private def lowerRealPlanes (V : Type) : Submodule ℝ (V → C3) where
  carrier := {t | ∀ i, realAxes (t i)}
  zero_mem' := fun _ ↦ ⟨0,0,0, by simp; rfl⟩
  add_mem' := by
    intro v w hv hw i
    obtain ⟨a,b,c,he⟩ := hv i
    obtain ⟨d,e,f,he'⟩ := hw i
    refine ⟨a+d,b+e,c+f,?_⟩
    change v i + w i = _
    rw [he,he']
    simp
  smul_mem' := by
    intro u v hv i
    obtain ⟨a,b,c,he⟩ := hv i
    refine ⟨u*a,u*b,u*c,?_⟩
    change u • v i = _
    rw [he]
    simp [Complex.real_smul]

private theorem derivative_maps_plane {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {C : X → Z} {M : X →L[ℝ] Z} (hc : HasFDerivAt C M 0) (h0 : C 0 = 0)
    (L : Submodule ℝ X) (S : Submodule ℝ Z)
    (hn : ∀ᶠ u in 𝓝 0, u ∈ L → C u ∈ S) (v : X) (hv : v ∈ L) : M v ∈ S := by
  have ht : Tendsto L.subtypeL (𝓝 (0:L)) (𝓝 (0:X)) := L.subtypeL.continuous.continuousAt
  have hj : HasFDerivAt (C ∘ L.subtypeL) (M.comp L.subtypeL) (0:L) := by
    have hc' : HasFDerivAt C M (L.subtypeL 0) := by simpa using hc
    exact hc'.comp 0 L.subtypeL.hasFDerivAt
  apply hj.apply_mem_of_eventually_sub_mem S.isClosed_of_finiteDimensional _ (⟨v,hv⟩ : L)
  filter_upwards [ht.eventually hn] with u hu
  simpa only [Function.comp_apply,map_zero,h0,sub_zero] using hu u.property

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

def retainedLowerFarRead (r : ℝ) (v : OF) : OT :=
  lowerGraphRead φ (x.val chordStart) x.property.1 (Q.tube.compactTube ((stripParameter r,chordStart),v))

def retainedLowerFarNormalized (r : ℝ) (v : OF) : OF :=
  (fderiv ℝ (retainedLowerFarRead Q r) 0).inverse (retainedLowerFarRead Q r v)

/-- All geometric ingredients, including the inverse germ, come from the
original physical fibre. No W trace hypothesis is used here. -/
theorem retainedLowerFarRead_germ {r : ℝ} (hfar : 1 / 4 ≤ |r-node|) :
    let C := retainedLowerFarRead Q r
    C 0 = 0 ∧ DifferentiableAt ℝ C 0 ∧ (fderiv ℝ C 0).IsInvertible ∧
    ∃ D : OT → OF, D 0 = 0 ∧ DifferentiableAt ℝ D 0 ∧ C ∘ D =ᶠ[𝓝 0] id := by
  let p := x.val chordStart
  have hp : p ∈ G.vertexConstraint := x.property.1
  let Y : OF → OP := fun v ↦ Q.tube.compactTube ((stripParameter r,chordStart),v)
  let F := lowerGraphRead φ p hp
  let N := lowerGraphUndo φ p hp
  have hfun : retainedLowerFarRead Q r = F ∘ Y := rfl
  dsimp only
  rw [hfun]
  have hy : Y 0 = p := retainedLowerPreglue_far_zero Q hfar
  have hf : F p = 0 := (lowerGraphRead_at_centre φ p hp).2
  have hY := Q.frozenLower_compact_localDiffeomorph r (mem_ball_self Q.tube.radius_pos)
  have hYd : MDifferentiableAt 𝓘(ℝ,OF) Iₛ Y 0 := hY.mdifferentiableAt (by simp)
  have hFd : MDifferentiableAt Iₛ 𝓘(ℝ,OT) F (Y 0) := by
    rw [hy]
    exact (lowerGraphRead_isPseudoholomorphicAt φ p hp (lowerGraphRead_at_centre φ p hp).1).mdifferentiableAt
  have hCd : DifferentiableAt ℝ (F ∘ Y) 0 :=
    mdifferentiableAt_iff_differentiableAt.mp (hFd.comp 0 hYd)
  have hFi : (mfderiv Iₛ 𝓘(ℝ,OT) F (Y 0)).IsInvertible := by
    rw [hy]; exact lowerGraphRead_mfderiv_invertible φ p hp
  have hi : (mfderiv 𝓘(ℝ,OF) 𝓘(ℝ,OT) (F ∘ Y) 0).IsInvertible := by
    rw [mfderiv_comp _ hFd hYd]
    exact hFi.comp (hY.isInvertible_mfderiv (by simp))
  rw [mfderiv_eq_fderiv] at hi
  simp only [ContinuousLinearMap.isInvertible_equiv_comp, ContinuousLinearMap.isInvertible_comp_equiv] at hi
  refine ⟨by simpa only [Function.comp_apply,hy] using hf,hCd,hi,?_⟩
  obtain ⟨B,hB,hBd,_,hBr,_⟩ := Q.frozenLower_compact_inverse_germs r (mem_ball_self Q.tube.radius_pos)
  change B (Y 0) = 0 at hB
  change MDifferentiableAt Iₛ 𝓘(ℝ,OF) B (Y 0) at hBd
  change ∀ᶠ y in 𝓝 (Y 0), Y (B y) = y at hBr
  rw [hy] at hB hBd hBr
  have Hg := lowerGraph_original_inverse_germs φ p hp
  have hl : N ∘ F =ᶠ[𝓝 p] id := Hg.1
  have hn : N 0 = p := by simpa only [Function.comp_apply,hf,id_eq] using hl.eq_of_nhds
  have hNd : MDifferentiableAt 𝓘(ℝ,OT) Iₛ N 0 := TrineTraceTwo.graphUndo_mdiff_zero φ p hp
  have hBd' : MDifferentiableAt Iₛ 𝓘(ℝ,OF) B (N 0) := hn.symm ▸ hBd
  have hNr : ∀ᶠ t in 𝓝 (0:OT), Y (B (N t)) = N t :=
    hNd.continuousAt.tendsto.eventually (hn.symm ▸ hBr)
  refine ⟨B ∘ N,by simpa only [Function.comp_apply,hn] using hB,
    mdifferentiableAt_iff_differentiableAt.mp (hBd'.comp 0 hNd),?_⟩
  filter_upwards [hNr,Hg.2] with t ht hu
  change F (Y (B (N t))) = t
  rw [ht]; exact hu.2

/-- The normalized frozen chart is tangent to the identity on the entire
original fibre, with no plane hypothesis, not merely along the brane. -/
theorem retainedLowerFarNormalized_firstJet {r : ℝ} (hfar : 1 / 4 ≤ |r-node|) :
    retainedLowerFarNormalized Q r 0 = 0 ∧
    fderiv ℝ (retainedLowerFarNormalized Q r) 0 = ContinuousLinearMap.id ℝ OF := by
  obtain ⟨h0,hC,hM,_⟩ := retainedLowerFarRead_germ Q hfar
  change (fderiv ℝ (retainedLowerFarRead Q r) 0).inverse (retainedLowerFarRead Q r 0) = 0 ∧
    fderiv ℝ ((fderiv ℝ (retainedLowerFarRead Q r) 0).inverse ∘ retainedLowerFarRead Q r) 0 = _
  constructor
  · rw [h0,map_zero]
  · rw [((fderiv ℝ (retainedLowerFarRead Q r) 0).inverse.hasFDerivAt.comp 0 hC.hasFDerivAt).fderiv]
    exact hM.inverse_comp_self

/-- The same normalized chart preserves and detects the original nonlinear
legal trace. Its one premise is exactly the radius-local physical trace iff
of the native row; no tangent identification is an input. -/
theorem retainedLowerFarNormalized_trace_of_original_trace {r ρ : ℝ}
    (hfar : 1 / 4 ≤ |r-node|) (hρ : 0 < ρ)
    (ht : ∀ v : OF, ‖v‖ < ρ →
      (Q.tube.tube ((r,0),v) ∈ (graphBranes G φ Floer.V2.Label.vertex).support ↔ v ∈ Q.chart.planes false r)) :
    ∀ᶠ v in 𝓝 0, retainedLowerFarNormalized Q r v ∈ Q.chart.planes false r ↔ v ∈ Q.chart.planes false r := by
  let C := retainedLowerFarRead Q r
  let M := fderiv ℝ C 0
  let L := Q.chart.planes false r
  let S := lowerRealPlanes V
  let p := x.val chordStart
  have hp : p ∈ G.vertexConstraint := x.property.1
  let Y : OF → OP := fun v ↦ Q.tube.compactTube ((stripParameter r,chordStart),v)
  let F := lowerGraphRead φ p hp
  let N := lowerGraphUndo φ p hp
  have hy : Y 0 = p := retainedLowerPreglue_far_zero Q hfar
  have hYd : MDifferentiableAt 𝓘(ℝ,OF) Iₛ Y 0 := (Q.frozenLower_compact_localDiffeomorph r
    (mem_ball_self Q.tube.radius_pos)).mdifferentiableAt (by simp)
  have hyt : Tendsto Y (𝓝 0) (𝓝 p) := by simpa only [hy] using hYd.continuousAt.tendsto
  have hf : F p = 0 := (lowerGraphRead_at_centre φ p hp).2
  have hft : Tendsto F (𝓝 p) (𝓝 0) := hf ▸ (lowerGraphRead_isPseudoholomorphicAt φ p hp
    (lowerGraphRead_at_centre φ p hp).1).mdifferentiableAt.continuousAt.tendsto
  have H := lowerGraph_original_inverse_germs φ p hp
  have hDomain : ∀ᶠ y in 𝓝 p, lowerGraphDomain φ p hp y := by
    filter_upwards [H.1,hft.eventually H.2] with y he hd
    exact he ▸ hd.1
  have hc : ∀ᶠ v in 𝓝 0, C v ∈ S ↔ v ∈ L := by
    filter_upwards [hyt.eventually hDomain,Metric.ball_mem_nhds (0:OF) hρ] with v hd hv
    have hb : Y v = Q.tube.tube ((r,0),v) := by
      change Q.tube.compactTube ((stripParameter r,chordStart),v) = _
      rw [← show chordParameter (0:ℝ)=chordStart from projIcc_left zero_le_one]
      exact Q.tube.compactTube_pullback (r,0) v
    change (∀ i, realAxes (F (Y v) i)) ↔ _
    rw [← lowerGraphRead_real_iff φ p hp hd]
    have hn := ht v (mem_ball_zero_iff.mp hv)
    rw [hb]
    have hs : (graphBranes G φ Floer.V2.Label.vertex).support = G.vertexConstraint :=
      graphBranes_support G φ Floer.V2.Label.vertex
    rw [hs] at hn
    exact hn
  obtain ⟨h0,hCd,hM,D,hD0,hDd,hR⟩ := retainedLowerFarRead_germ Q hfar
  have hDt : Tendsto D (𝓝 0) (𝓝 0) := hD0 ▸ hDd.continuousAt.tendsto
  have hDn : ∀ᶠ t in 𝓝 0, t ∈ S → D t ∈ L := by
    filter_upwards [hR,hDt.eventually hc] with t he hz
    change C (D t) = t at he
    intro hs; exact hz.mp (he.symm ▸ hs)
  have hCD : HasFDerivAt C M (D 0) := hD0.symm ▸ hCd.hasFDerivAt
  have hR' : M.comp (fderiv ℝ D 0) = ContinuousLinearMap.id ℝ OT :=
    ((hCD.comp 0 hDd.hasFDerivAt).congr_of_eventuallyEq hR.symm).unique (hasFDerivAt_id 0)
  have hlin (v : OF) : M v ∈ S ↔ v ∈ L := by
    constructor
    · intro hv
      have hh := derivative_maps_plane hDd.hasFDerivAt hD0 S L hDn (M v) hv
      have he : fderiv ℝ D 0 (M v) = v := hM.injective (DFunLike.congr_fun hR' (M v))
      rwa [he] at hh
    · exact derivative_maps_plane hCd.hasFDerivAt h0 L S (hc.mono fun _ h ↦ h.mpr) v
  filter_upwards [hc] with v hv
  change M.inverse (C v) ∈ L ↔ v ∈ L
  rw [← hlin,hM.self_apply_inverse]
  exact hv

end JainFirst.Unconditional.DiscNonlinear

/-- info: 'JainFirst.Unconditional.DiscNonlinear.retainedLowerFarRead_germ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.retainedLowerFarRead_germ

/-- info: 'JainFirst.Unconditional.DiscNonlinear.retainedLowerFarNormalized_firstJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.retainedLowerFarNormalized_firstJet

/-- info: 'JainFirst.Unconditional.DiscNonlinear.retainedLowerFarNormalized_trace_of_original_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.retainedLowerFarNormalized_trace_of_original_trace
