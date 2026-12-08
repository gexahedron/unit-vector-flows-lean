module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualBoundaryCore
public import JainFirst.Unconditional.ContinuationRemovable.MovingSelectedBoundaryGerms
import all JainFirst.Floer.Strip
import all JainFirst.StripCompactnessRescaling

/-! Uniform mark-or-probe for the actual retained moving and autonomous
cylindrical branes and their literal signed original windows. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationEndWindowPassage ContinuationCentralEquationPassage
  ContinuationCentralSmallEnergy ContinuationRemovable

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "SO" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

section RetainedCylinder

open Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a Uref}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  {forward : Bool}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "Bret" => NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB
local notation "CylFamily" => Family G φ edge hRef upper hUpper hR WB s a Aret forward


local notation "IR" => 𝓘(ℝ,R2)
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "Ig" => ModelWithCorners.prod IR Iret
local notation "Gmove" => (physicalGraphGauge (F := RD) WB forward)
local notation "Gfixed" => (Diffeomorph.refl Ig (R2 × Target) ∞)
local notation "Ω" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "hΩ" => (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD))
local notation "hω" => (hΩ).isNondegenerate
local notation "Y" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "embedNative" => (cobordismFixedBoundary_fullAmbientInclusion RD)
local notation "eG" => (Prod.map (id : R2 → R2) (embedNative : Target → Y))
local notation "Lout" =>
  (cobordismFixedBoundaryLower (WB).outgoingProfile
    (compactSupport edge (originalMovedLower G hRef upper hUpper a)))

local notation "en" => (cylindricalNeckEuclideanReadback (edge := edge))
local notation "Gauge" => ((R2 × Target) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × Target))

/-- On the actual central lower edge the outgoing profile is only the
known straightened label. At the parent value we use the original
moving lower brane and apply the exact tapered gauge. -/
theorem retained_cylindrical_central_boundary_mark_or_probe
    (K : CylFamily) (c : HilbertParameters)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    (σ : ℕ → ℕ) (top : Bool) {q : R2} (hq : q.2 = if top then 1 else 0)
    {x y : Target} (hx : x ∈ Bret) (hy : y ∈ Bret)
    (hxTr : x ∈ if top then Uret else Lret (stripParameter q.1))
    {cRay : ℕ → ℂ} {ε ρ : ℕ → ℝ}
    (hc : Tendsto cRay atTop (𝓝 0)) (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hRatio : Tendsto (fun n ↦ ε n/ρ n) atTop (𝓝 0)) (hcR : ∀ n, (cRay n).im = 0)
    {parent child : ℝ → Target} (hPK : MapsTo parent univ Bret) (hCK : MapsTo child univ Bret)
    (hParent : Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 x)) (hChild : Tendsto child atTop (𝓝 y))
    (hOut : ∀ t ∈ Ioo 0 1, Tendsto
      (fun n ↦ selectedBubbleWindowMap u σ (fun _ ↦ 0) n (boundarySourceAffine top q (cRay n + (ρ n*t : ℝ)))) atTop (𝓝 (parent t)))
    (hIn : ∀ T > 0, Tendsto
      (fun n ↦ selectedBubbleWindowMap u σ (fun _ ↦ 0) n (boundarySourceAffine top q (cRay n + (ε n*T : ℝ)))) atTop (𝓝 (child T))) :
    x = y ∨ Nonempty (CylindricalBoundaryResidualProbe u σ (fun _ ↦ 0) top q cRay ε ρ) := by
  let Dx := K.family.data c
  let P := originalHeightData hRef upper hUpper a (∅,false)
  let Q := compactSupport edge (originalMovedLower G hRef upper hUpper a)
  let L₀ := lowerBrane G φ edge P
    (contDiff_cylindricalTestProfile (WB).H ((WB).C+1))
  let L₁ := upperBrane edge hR s
  let _ : L₀.model.Boundaryless := inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  let _ : L₁.model.Boundaryless := inferInstanceAs
    ((𝓘(ℝ,(ℝ × ℝ) × ℝ)).prod (nativeStageModel (remainingActive edge s))).Boundaryless
  let _ : IsManifold L₀.model ∞ L₀.carrier := lowerBrane_isManifold G φ edge P _
  let _ : IsManifold L₁.model ∞ L₁.carrier := upperBrane_isManifold edge hR s
  have hLo : (hω).IsLagrangianEmbedding L₀.model L₀.embedding := lowerBrane_isLagrangian G φ edge P _
  have hHi : (hω).IsLagrangianEmbedding L₁.model L₁.embedding := upperBrane_isLagrangian edge hR s
  have hcLo : IsClosed (range L₀.embedding) :=
    (lowerBrane_isProperMap G φ edge P (contDiff_cylindricalTestProfile (WB).H ((WB).C+1))).isClosedMap.isClosed_range
  have hcHi : IsClosed (range L₁.embedding) :=
    (upperBrane_isProperMap edge hR s).isClosedMap.isClosed_range
  have hLoR : range L₀.embedding = Lout := by
    rw [show range L₀.embedding = L₀.support from rfl,lowerBrane_support]
    erw [← originalMovedLower_eq_finalLower G hRef upper hUpper a (∅,false)]
    rfl
  have hHiR : range L₁.embedding = Uret := rfl
  have hData := retained_cylindrical_central_bubble_graph_input hQ W s p b K c u σ
    (isCompact_closedBall q 1)
  have hb := NativeCylindricalSelectedComparison.isCompact_cylindricalCompactPerturbationRegion edge WB
  have hConf := retained_cylindrical_neck_confined hQ W s p b K c u σ (fun _ ↦ 0)
  have hval := congrArg Prod.snd ((Gmove).apply_symm_apply (q,x))
  change (Gmove (q,((Gmove).symm (q,x)).2)).2 = x at hval
  cases top
  · refine cylindrical_selected_boundary_mark_or_probe_of_graph_input u σ (fun _ ↦ 0) Dx Gmove
      (physicalGraphGauge_first WB forward) (gaugedGraphACS_horizontal WB forward hω Dx)
      (gaugedGraphACS_vertical_tame WB forward hω Dx) hLo hcLo false hq hb hConf hData.1 ?_ hx hy ?_ hc hε hρ hε₀ hρ₀ hRatio hcR hPK hCK hParent hChild hOut hIn
    · rw [hLoR]
      exact cylindrical_neck_trace_of_native_window u σ (fun _ ↦ 0) Gmove false hq
        (Eventually.of_forall fun n z _ hz ↦ hData.2.1 n z hz)
    · rw [hLoR]
      change ((Gmove).symm (q,x)).2 ∈ cobordismFixedBoundaryLower (WB).outgoingProfile Q
      apply (physicalGraphGauge_lower_membership WB forward Q hq _).1
      rw [hval]
      exact hxTr
  · refine cylindrical_selected_boundary_mark_or_probe_of_graph_input u σ (fun _ ↦ 0) Dx Gmove
      (physicalGraphGauge_first WB forward) (gaugedGraphACS_horizontal WB forward hω Dx)
      (gaugedGraphACS_vertical_tame WB forward hω Dx) hHi hcHi true hq hb hConf hData.1 ?_ hx hy ?_ hc hε hρ hε₀ hρ₀ hRatio hcR hPK hCK hParent hChild hOut hIn
    · rw [hHiR]
      exact cylindrical_neck_trace_of_native_window u σ (fun _ ↦ 0) Gmove true hq
        (Eventually.of_forall fun n z _ hz ↦ hData.2.2 n z hz)
    · rw [hHiR]
      rw [physicalGraphGauge_upper_value WB forward hq] at hval
      rwa [hval]

/-- At an actual signed autonomous end the original lower label is
constant only in its selected exact windows. The proof has not promoted
the translated prelimit strips to global autonomous solutions. -/
theorem retained_cylindrical_escaping_boundary_mark_or_probe
    (K : CylFamily) (c : HilbertParameters)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    {σ : ℕ → ℕ} {shift : ℕ → ℝ} {positive : Bool} {δ B χ : ℝ} {Z : Finset R2} {v : ℂ → Target}
    {Qw : Set R2} {Rw : ℝ}
    (hProfile : NativeEscapingProfile Aret
      (Lret (if positive then chordFinish else chordStart)) Uret Bret
        u σ shift positive δ B χ Z v Qw Rw)
    (top : Bool) {q : R2} (hq : q.2 = if top then 1 else 0)
    {x y : Target} (hx : x ∈ Bret) (hy : y ∈ Bret)
    (hxTr : x ∈ if top then Uret else Lret (if positive then chordFinish else chordStart))
    {cRay : ℕ → ℂ} {ε ρ : ℕ → ℝ}
    (hc : Tendsto cRay atTop (𝓝 0)) (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hRatio : Tendsto (fun n ↦ ε n/ρ n) atTop (𝓝 0)) (hcR : ∀ n, (cRay n).im = 0)
    {parent child : ℝ → Target} (hPK : MapsTo parent univ Bret) (hCK : MapsTo child univ Bret)
    (hParent : Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 x)) (hChild : Tendsto child atTop (𝓝 y))
    (hOut : ∀ t ∈ Ioo 0 1, Tendsto
      (fun n ↦ selectedBubbleWindowMap u σ shift n (boundarySourceAffine top q (cRay n + (ρ n*t : ℝ)))) atTop (𝓝 (parent t)))
    (hIn : ∀ T > 0, Tendsto
      (fun n ↦ selectedBubbleWindowMap u σ shift n (boundarySourceAffine top q (cRay n + (ε n*T : ℝ)))) atTop (𝓝 (child T))) :
    x = y ∨ Nonempty (CylindricalBoundaryResidualProbe u σ shift top q cRay ε ρ) := by
  let Dx := ContinuationData.ofStripData Aret
  let clock := if positive then chordFinish else chordStart
  let P := originalHeightData hRef upper hUpper a (∅,false)
  let L₀ := lowerBrane G φ edge P (K.lower_slice_smooth clock)
  let L₁ := upperBrane edge hR s
  let _ : L₀.model.Boundaryless := inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  let _ : L₁.model.Boundaryless := inferInstanceAs
    ((𝓘(ℝ,(ℝ × ℝ) × ℝ)).prod (nativeStageModel (remainingActive edge s))).Boundaryless
  let _ : IsManifold L₀.model ∞ L₀.carrier := lowerBrane_isManifold G φ edge P _
  let _ : IsManifold L₁.model ∞ L₁.carrier := upperBrane_isManifold edge hR s
  have hLo : (hω).IsLagrangianEmbedding L₀.model L₀.embedding := lowerBrane_isLagrangian G φ edge P _
  have hHi : (hω).IsLagrangianEmbedding L₁.model L₁.embedding := upperBrane_isLagrangian edge hR s
  have hcLo : IsClosed (range L₀.embedding) :=
    (lowerBrane_isProperMap G φ edge P (K.lower_slice_smooth clock)).isClosedMap.isClosed_range
  have hcHi : IsClosed (range L₁.embedding) :=
    (upperBrane_isProperMap edge hR s).isClosedMap.isClosed_range
  have hLoR : range L₀.embedding = Lret clock := (K.lower_slice_support clock).symm
  have hHiR : range L₁.embedding = Uret := rfl
  have hData := retained_cylindrical_escaping_bubble_graph_input hQ W s p b K c u hProfile
    (isCompact_closedBall q 1)
  have hb := NativeCylindricalSelectedComparison.isCompact_cylindricalCompactPerturbationRegion edge WB
  have hConf := retained_cylindrical_neck_confined hQ W s p b K c u σ shift
  have hHoriz : ∀ z (w : TangentSpace Ig z),
      (SmoothAlmostComplexStructure.pullback Gfixed (continuationPhysicalGraphACS hω Dx) z w).1 =
        (-w.1.2,w.1.1) := by
    simpa only [SmoothAlmostComplexStructure.pullback_refl] using physicalGraph_horizontal hω Dx
  have hVert : ∀ (z : R2 × Target) (w : TangentSpace Iret z.2), w ≠ 0 →
      0 < (Ω).eval₂ z.2 w (SmoothAlmostComplexStructure.pullback Gfixed
        (continuationPhysicalGraphACS hω Dx) z (0,w)).2 := by
    simpa only [SmoothAlmostComplexStructure.pullback_refl] using physicalGraph_vertical_tame hω Dx
  cases top
  · refine cylindrical_selected_boundary_mark_or_probe_of_graph_input u σ shift Dx Gfixed (fun _ ↦ rfl)
      hHoriz hVert hLo hcLo false hq hb hConf hData.1 ?_ hx hy ?_ hc hε hρ hε₀ hρ₀ hRatio hcR hPK hCK hParent hChild hOut hIn
    · rw [hLoR]
      exact cylindrical_neck_trace_of_native_window u σ shift Gfixed false hq
        (hData.2.mono fun n hn z hz h ↦ (hn z hz).1 h)
    · change x ∈ range L₀.embedding
      rwa [hLoR]
  · refine cylindrical_selected_boundary_mark_or_probe_of_graph_input u σ shift Dx Gfixed (fun _ ↦ rfl)
      hHoriz hVert hHi hcHi true hq hb hConf hData.1 ?_ hx hy ?_ hc hε hρ hε₀ hρ₀ hRatio hcR hPK hCK hParent hChild hOut hIn
    · rw [hHiR]
      exact cylindrical_neck_trace_of_native_window u σ shift Gfixed true hq
        (hData.2.mono fun n hn z hz h ↦ (hn z hz).2 h)
    · change x ∈ range L₁.embedding
      rwa [hHiR]

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_central_boundary_mark_or_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_central_boundary_mark_or_probe

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_escaping_boundary_mark_or_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_escaping_boundary_mark_or_probe
