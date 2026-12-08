module

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceBackground
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceTube
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceIdentification
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceSharedOffset
public import JainFirst.Unconditional.DiscNonlinear.CompletedFaceWeakRegionReadback
public import JainFirst.Pairwise.OrdinaryStagePreglueSection
import all JainFirst.Pairwise.OrdinaryStagePreglueSection
import all JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation

/-! The original local-S face produces a physically realized completed
section directly, at the retained positive end weight. The section is
constructed over its true original preglue, without assuming that the centre
is a Floer zero. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.TrineFace

open Floer Floer.V4 NativeInterface NativeInterface.V2 Pairwise.TrineAmbient
open NativeDiscFacePreglue Pairwise.NativeBaseStage Pairwise.OrdinaryStagePreglue Analysis

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => (ℝ × ℝ)
local notation "E₃" => TrineArcFibre
local notation "Jets" => TrineSpatialJetFeatures
local notation "μ" => ((volume : Measure Point).restrict Floer.openStrip)
local notation "Y" => StripLp (E := E₃) 4

local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace E₃ := FiniteDimensional.proper ℝ E₃

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {a : HilbertParameters}
  {x : HamiltonianChord (F.data a) globalTrine globalEquators} {upper : Bool}
  {maslov : DiscClass (NativeDiscFacePreglue.sideBrane globalTrine globalEquators upper) → ℤ}

variable (b : Fibre F a x upper maslov) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
local notation "f" => preglue b node hε
local notation "A" => F.data a
local notation "Gₚ" => trineSpatialResidualPrincipal f A
local notation "Fₚ" => trineSpatialResidualZeroth f A

variable {b node hε} {δ : ℝ}


variable (b node hε) in
/-- The actual fixed-scale native completed local-S face chart retains any
chosen original transport and its certified end formula. This makes no
scale-uniform estimate and chooses no downstream neck norm. -/
theorem exists_completed_trine_disc_face_physical_packet_with_weak_readback_using_transport
    {hεL : 0 < εL} {hπ : εL < Real.pi} {rate : ℝ}
    (hPacket : OriginalLocalPacket εL hεL hπ rate δ F a)
    (T : StripProductTransport (trineSpatialIndexedMap f)) :
    ∃ c : StripSectionChart (I := I₃) (M := TrineProduct) A x x 4 δ,
      c.planes = trineSpatialPlanes f T (preglue_edges b node hε) ∧
      0 ∈ c.core ∧ c.map 0 = f ∧
      (∀ d t, c.map d (chordStart, t) = x.val t ∧ c.map d (chordFinish, t) = x.val t) ∧
      (∀ d ∈ c.region, ∀ (side : Bool) (s : ℝ),
        stripMap (c.map d) (s, if side then 1 else 0) ∈ (trineArcBrane side).support) ∧
      c.SectionRealized A x x (trineArcBrane false) (trineArcBrane true) ∧
      ((c.sectionMap 0 : Point → E₃) =ᵐ[μ] fun z ↦
        Real.exp (δ * |z.1|) • c.frame 0 z (stripResidual A (c.map 0) z)) ∧
      (∀ i, SphereStripCertifiedTails
        (stripSphereCoordinate (trineSpatialIndexedMap f) i) (T.coords i).matrix) ∧
      (∃ gap : ℝ, AdmissibleWeight δ gap ∧
        EndSpectralRealization A (trineArcBrane false) (trineArcBrane true)
          (chordFlow A 0) x gap) ∧
      (∃ L : StripW1p δ c.planes 4 →L[ℝ] Y, HasFDerivAt c.sectionMap L 0) ∧
      ∃ S : SpatialStripTube I₃ (M := TrineProduct) δ c.planes,
        S.region = c.region ∧ S.core = c.core ∧ S.map = c.map ∧
        (∀ (d : StripW1p δ c.planes 4) (z : Point)
          (v : TangentSpace I₃ (stripMap (c.map d) z)), S.frame d z v = c.frame d z v) ∧
        S.compactTube = trineSpatialCompactTube f T ∧
        ∀ d ∈ c.region, (c.sectionMap d : Point → E₃) =ᵐ[μ] fun z ↦
          (d.val z).2.1 +
            S.pairPrincipalInFrame A z (S.fullBoundedValue d z) (d.val z).2.2 +
            Real.exp (δ * |z.1|) • S.pairZerothResidualInFrame A z (S.fullBoundedValue d z) := by
  obtain ⟨hδ, gap, hGap, hEnd⟩ := originalEnd (x := x) hPacket
  have hf := preglue_smooth b node hε
  obtain ⟨background, hJet, hCompact⟩ := exists_completedTrineFaceJetBackground hεL hπ b node hε T
  obtain ⟨U₀, r, hU₀, hr, hRange, hProduct⟩ := exists_trineSpatialResidualDomain f T
  obtain ⟨S, hRad, hTube, hMap, hEnds, hTrace, hFrame⟩ :=
    exists_completedTrineFaceTube f hf (preglue_edges b node hε) T δ hδ.le r hr
  let U : Set Jets := Prod.fst ⁻¹' U₀
  have hU : IsOpen U := hU₀.preimage continuous_fst
  have hB : background ∈ boundedCompositionDomain U := fun _ hz ↦ hRange (hCompact hz)
  have hDomain : U ×ˢ ball (0 : E₃) S.radius ⊆
      (fun p : Jets × E₃ ↦ (p.1.1, p.2)) ⁻¹' trineSpatialResidualDomain f :=
    fun _ hz ↦ hProduct ⟨hz.1, ball_subset_ball hRad hz.2⟩
  have hG := (contDiffOn_trineSpatialResidualPrincipal f A).mono hDomain
  have hF := (contDiffOn_trineSpatialResidualZeroth f A).mono hDomain
  have hC (z : Point) (v : E₃) (hv : v ∈ ball 0 S.radius) :
      (trineSpatialResidualFeatureMap f T z, v) ∈ trineSpatialResidualDomain f :=
    hProduct ⟨hRange (mem_range_self _), ball_subset_ball hRad hv⟩
  have hCoe (z : Point) (hz : z ∈ openStrip) (v : E₃) (hv : v ∈ ball (0 : E₃) S.radius) :
      Gₚ (background z, v) = S.pairPrincipalInFrame A z v ∧
        Fₚ (background z, v) = S.pairZerothResidualInFrame A z v := by
    have hc : z ∈ closedStrip := Ioo_subset_Icc_self hz
    rw [hJet z hc]
    exact ⟨completedTrineFaceResidualPrincipal_eq_pair f T S hTube z hc v hv (hC z v hv),
      completedTrineFaceResidualZeroth_eq_pair f T S hTube hf z hz v hv (hC z v hv)⟩
  let g : Point → E₃ := fun z ↦ Real.exp (δ * |z.1|) • Fₚ (background z, 0)
  have harg : MapsTo (fun z : Point ↦ (background z, (0 : E₃))) univ
      (U ×ˢ ball 0 S.radius) := by
    intro z _
    exact ⟨hB (subset_closure (mem_range_self z)), mem_ball_self S.radius_pos⟩
  have hg : Continuous g := by
    have hcont : Continuous (fun z : Point ↦ Fₚ (background z, 0)) :=
      continuousOn_univ.1 <| hF.continuousOn.comp
        (background.continuous.prodMk continuous_const).continuousOn harg
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_fst.abs)).smul hcont
  let K : Set Point := Icc (node - 1 / 4) (node + 1 / 4) ×ˢ Icc 0 1
  have hg0 (z : Point) (hz : z ∈ openStrip) (h : z ∉ K) : g z = 0 := by
    have hfar : 1 / 4 < |z.1 - node| := by
      by_contra! hle
      have hh := abs_le.1 hle
      exact h ⟨⟨by linarith [hh.1], by linarith [hh.2]⟩, Ioo_subset_Icc_self hz⟩
    have hR : stripResidual A (S.map 0) z = 0 := by
      rw [hMap]
      apply disc_face_stripResidual_eq_zero_of_stationary_germ A x f hz
      have hstrip := (isOpen_Ioo.preimage (continuous_snd : Continuous (Prod.snd : Point → ℝ))).mem_nhds hz
      have hopen : Continuous (fun w : Point ↦ |w.1 - node|) := (continuous_fst.sub continuous_const).abs
      filter_upwards [hstrip, continuousAt_const.eventually_lt hopen.continuousAt hfar] with w hw hf
      exact fibrePreglue_eq_chord_of_far isSymplectic_trineProductForm.isNondegenerate b node hε
        (Ioo_subset_Icc_self hw) hf.le
    have h0 := (hCoe z hz 0 (mem_ball_self S.radius_pos)).2.trans (spatial_pairZerothResidual_zero_eq S A hz)
    change Real.exp (δ * |z.1|) • _ = (0 : E₃)
    rw [h0, hR, map_zero, smul_zero]
  obtain ⟨e, he⟩ := exists_stripLp_of_continuous_eq_zero_outside_compact
    (isCompact_Icc.prod isCompact_Icc : IsCompact K) hg hg0

  let c : StripSectionChart (I := I₃) (M := TrineProduct) A x x 4 δ :=
    spatialOffsetChart S background U hU Gₚ Fₚ hG hF A x x e
  have hPhys (d : StripW1p δ c.planes 4) (hd : d ∈ c.core) :
      (c.sectionMap d : Point → E₃) =ᵐ[μ] fun z ↦
        Real.exp (δ * |z.1|) • c.frame d z (stripResidual A (c.map d) z) :=
    spatialOffset_ae_physical S background U hU Gₚ Fₚ hG hF A hB
      (fun z hz v hv ↦ (hCoe z hz v hv).1) (fun z hz v hv ↦ (hCoe z hz v hv).2) e he hd
  have hReal : c.SectionRealized A x x (trineArcBrane false) (trineArcBrane true) := by
    refine spatialOffsetChart_realized S background U hU Gₚ Fₚ hG hF A x x e
      (trineArcBrane false) (trineArcBrane true) (trineArcBrane_support false)
      (trineArcBrane_support true) hδ hB hPhys ?_ ?_ hFrame
    · intro d hd s v
      exact hTrace d (S.core_subset_region hd) false s v
    · intro d hd s v
      exact hTrace d (S.core_subset_region hd) true s v
  refine ⟨c, rfl, S.zero_mem_core, hMap, ?_, ?_, hReal, hPhys 0 S.zero_mem_core,
    completedTrineFace_transport_certified hεL hπ b node hε T, ⟨gap, hGap, hEnd⟩,
    ⟨S.spatialLinearization background U hU Gₚ Fₚ hG hF, ?_⟩,
    ⟨S, rfl, rfl, rfl, (fun _ _ _ ↦ rfl), hTube, ?_⟩⟩
  · intro d t
    exact ⟨(hEnds d t).1.trans (preglue_end b node hε false t),
      (hEnds d t).2.trans (preglue_end b node hε true t)⟩
  · intro d hd side s
    let w : Point := (s, if side then 1 else 0)
    have hw : w ∈ closedStrip := by cases side <;> simp [w, closedStrip]
    have hdS : d ∈ S.region := hd
    have hp := S.value_mem_movingPlane_of_region hδ.le hdS side s hw
    change stripMap (S.map d) w ∈ _
    rw [S.stripMap_eq_tube hdS hw]
    have ht : chordParameter (if side then (1 : ℝ) else 0) =
        if side then chordFinish else chordStart := by
      cases side <;> apply Subtype.ext <;> norm_num [projIcc]
    rw [← S.compactTube_pullback, hTube]
    dsimp only [w]
    rw [ht, trineArcBrane_support]
    exact trineSpatialCompactTube_boundary f T (preglue_edges b node hε) side s _ hp
  · exact S.spatialOffsetSection_hasFDerivAt_zero background U hU Gₚ Fₚ hG hF e hB

  · intro d hd
    exact S.spatialOffsetSection_ae_original_pair_coefficients A background U hU Gₚ Fₚ hG hF hB
      hCoe e he d hd

variable (b node hε) in
/-- The previously exported physical packet is the projection of the
same construction with its genuine weak regional readback. -/
theorem exists_completed_trine_disc_face_physical_packet_using_transport
    {hεL : 0 < εL} {hπ : εL < Real.pi} {rate : ℝ}
    (hPacket : OriginalLocalPacket εL hεL hπ rate δ F a)
    (T : StripProductTransport (trineSpatialIndexedMap f)) :
    ∃ c : StripSectionChart (I := I₃) (M := TrineProduct) A x x 4 δ,
      c.planes = trineSpatialPlanes f T (preglue_edges b node hε) ∧
      0 ∈ c.core ∧ c.map 0 = f ∧
      (∀ d t, c.map d (chordStart, t) = x.val t ∧ c.map d (chordFinish, t) = x.val t) ∧
      (∀ d ∈ c.region, ∀ (side : Bool) (s : ℝ),
        stripMap (c.map d) (s, if side then 1 else 0) ∈ (trineArcBrane side).support) ∧
      c.SectionRealized A x x (trineArcBrane false) (trineArcBrane true) ∧
      ((c.sectionMap 0 : Point → E₃) =ᵐ[μ] fun z ↦
        Real.exp (δ * |z.1|) • c.frame 0 z (stripResidual A (c.map 0) z)) ∧
      (∀ i, SphereStripCertifiedTails
        (stripSphereCoordinate (trineSpatialIndexedMap f) i) (T.coords i).matrix) ∧
      (∃ gap : ℝ, AdmissibleWeight δ gap ∧
        EndSpectralRealization A (trineArcBrane false) (trineArcBrane true)
          (chordFlow A 0) x gap) ∧
      ∃ L : StripW1p δ c.planes 4 →L[ℝ] Y, HasFDerivAt c.sectionMap L 0 := by
  obtain ⟨c, hP, hzero, hmap, hEnds, hTrace, hReal, hOffset, hTail, hGap, hDerivative, _⟩ :=
    exists_completed_trine_disc_face_physical_packet_with_weak_readback_using_transport
      b node hε hPacket T
  exact ⟨c, hP, hzero, hmap, hEnds, hTrace, hReal, hOffset, hTail, hGap, hDerivative⟩

end JainFirst.Unconditional.DiscNonlinear.TrineFace

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.exists_completed_trine_disc_face_physical_packet_using_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.exists_completed_trine_disc_face_physical_packet_using_transport

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.exists_completed_trine_disc_face_physical_packet_with_weak_readback_using_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.exists_completed_trine_disc_face_physical_packet_with_weak_readback_using_transport
