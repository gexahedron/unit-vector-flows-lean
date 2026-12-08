module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWTrinePositiveScaleBackgroundBCF
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWTrinePositiveScaleCentre
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWTrinePositiveScaleEquationReadback

/-!
# The original local-S coefficient and centre data

All finite coefficients are fixed at the original marked disc midpoint. The
centre is the actual measured residual of the retained section, including its
nonzero pregluing error. Its continuity is proved in the fixed flat L4 target.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscEquationContinuity

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue DiscNonlinear
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ) (j : RetainedOriginalTrineDiscCarrier F aL)
  (node : ℝ)

local notation "Point" => ℝ × ℝ
local notation "Fibre" => TrineArcFibre
local notation "Bkg" => ℝ × TrineSpatialJetFeatures
local notation "ν" => ((volume : Measure Point).restrict Floer.openStrip)
local notation "side" => j.2.1

/-- The two fixed original local-S coefficients are smooth on precisely
 their true finite physical domain. -/
theorem trineFixedCoefficients_contDiff :
    ContDiffOn ℝ ∞ (trineFixedPhysicalPrincipal j) (trineFixedPhysicalDomain j) ∧
      ContDiffOn ℝ ∞ (trineFixedPhysicalZeroth j) (trineFixedPhysicalDomain j) := by
  exact ⟨contDiffOn_scaledTrineFacePrincipal (TrineFace.preglue j.2.2 0 one_pos) (F.data aL),
    contDiffOn_scaledTrineFaceZeroth (TrineFace.preglue j.2.2 0 one_pos) (F.data aL)⟩

/-- The actual centre value in the single flat target. -/
def trineFlatOffset (ε : ℝ) (hε : 0 < ε) : StripLp (E := Fibre) 4 :=
  faceConformalLpIsometry side node hε
    ((W.trineMeasured j.1 side j.2.2 node ε hε).equation 0)

/-- Positive compact scale intervals carry the true offset continuously.
Only the target's canonical density isometry is applied. -/
theorem continuous_trineFlatOffset_Icc
    (hεL : 0 < εL) (hπ : εL < Real.pi) (hW : W.PhysicalDomains)
    (l u : ℝ) (hl : 0 < l) :
    Continuous (fun ε : Icc l u ↦ trineFlatOffset W j node ε.val
      (hl.trans_le ε.property.1)) := by
  have h := continuous_trineMeasured_centre_on_positive_Icc W j node hεL hπ hW
    l u hl 1 one_pos
  have h' := (faceConformalLpIsometry side node (one_pos : (0:ℝ)<1)).continuous.comp h
  simpa only [Function.comp_def, trineFlatOffset, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply] using h'

/-- Exact flattened physical equation, with its literal centre value as
 a separate L4 term and the three original measured jet slots. -/
theorem trineFlatEquation_ae
    (hεL : 0 < εL) (hπ : εL < Real.pi) (hW : W.PhysicalDomains)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ε : ℝ} (hε : 0 < ε) :
    let Q := W.trineMeasured j.1 side j.2.2 node ε hε
    let β := trineActualScaledBackground W j node ε hε
    ∀ (g : X ≃L[ℝ] FaceConformalW1p side node ε δ Q.native.chart.planes)
      (u : X), g u ∈ Q.region →
      ((faceConformalLpIsometry side node hε (Q.equation (g u)) :
        StripLp (E := Fibre) 4) : Point → Fibre) =ᵐ[ν] fun z ↦
        trineFlatOffset W j node ε hε z + ((g u).val z).2.1 +
        trineFixedPhysicalPrincipal j (β z,Q.readValue (g u) z) ((g u).val z).2.2 +
        fiberHadamardFactor (trineFixedPhysicalZeroth j)
          (β z,Q.readValue (g u) z) ((g u).val z).1 := by
  dsimp only
  intro g u hu
  have he := trineMeasured_equation_flatten_ae_fixed_factored
    W j node hεL hπ hW hε g u hu
  have h0 := trineMeasured_centre_flatten_ae_fixed_scaledZ W j node hεL hπ hW hε
  filter_upwards [he,h0] with z hz h0z
  change trineFlatOffset W j node ε hε z = _ at h0z
  rw [hz,h0z]


/-- Around a positive base scale, a single continuous bounded background
and a continuous actual centre read the original local-S equation on one
open scale window. Clamping is used only to extend these parameter maps
away from the window; every readback within the window is literal. -/
theorem exists_trineLocalCoefficientData
    (hεL : 0 < εL) (hπ : εL < Real.pi) (hW : W.PhysicalDomains)
    (a₀ : Ioi (0 : ℝ)) :
    ∃ (U K : Set Bkg) (Y : Ioi (0 : ℝ) → Point →ᵇ Bkg)
      (O : Ioi (0 : ℝ) → StripLp (E := Fibre) 4) (N : Set (Ioi (0 : ℝ))),
      IsOpen U ∧ IsCompact K ∧ K ⊆ U ∧
      U ×ˢ ball (0 : Fibre) W.radius ⊆ trineFixedPhysicalDomain j ∧
      Continuous Y ∧ (∀ a z, Y a z ∈ K) ∧ Continuous O ∧
      IsOpen N ∧ a₀ ∈ N ∧
      (∀ a ∈ N, ∀ z ∈ Floer.closedStrip,
        Y a z = trineActualScaledBackground W j node a.val a.property z) ∧
      ∀ a ∈ N, O a = trineFlatOffset W j node a.val a.property := by
  let l := a₀.val / 2
  let u := 2 * a₀.val
  have ha₀ : (0 : ℝ) < a₀.val := a₀.property
  have hl : 0 < l := half_pos ha₀
  have hlu : l ≤ u := by dsimp only [l,u]; linarith [ha₀]
  let clip : Ioi (0 : ℝ) → Icc l u := fun a ↦ projIcc l u hlu a.val
  have hClip : Continuous clip := continuous_projIcc.comp continuous_subtype_val
  obtain ⟨U,K,Y,hU,hK,hKU,hDomain,hY,hYK,hRead⟩ :=
    exists_trine_positiveScaleBackground_BCF W j node hεL hπ hW l u hl
  let O : Icc l u → StripLp (E := Fibre) 4 := fun a ↦
    trineFlatOffset W j node a.val (hl.trans_le a.property.1)
  have hO : Continuous O := continuous_trineFlatOffset_Icc W j node hεL hπ hW l u hl
  let N : Set (Ioi (0 : ℝ)) := {a | l < a.val ∧ a.val < u}
  have hN : IsOpen N :=
    (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hBase : a₀ ∈ N := by
    change l < a₀.val ∧ a₀.val < u
    dsimp only [l,u]
    constructor <;> linarith [ha₀]
  have hClipVal (a : Ioi (0 : ℝ)) (ha : a ∈ N) : (clip a).val = a.val := by
    exact congrArg Subtype.val (projIcc_of_mem hlu ⟨ha.1.le,ha.2.le⟩)
  refine ⟨U,K,Y ∘ clip,O ∘ clip,N,hU,hK,hKU,hDomain,hY.comp hClip,
    fun a z ↦ hYK (clip a) z,hO.comp hClip,hN,hBase,?_,?_⟩
  · intro a ha z hz
    have h := hRead (clip a) z hz
    change Y (clip a) z = _
    simpa only [hClipVal a ha] using h
  · intro a ha
    change trineFlatOffset W j node (clip a).val _ = _
    simp only [hClipVal a ha]

end JainFirst.Unconditional.DiscEquationContinuity
