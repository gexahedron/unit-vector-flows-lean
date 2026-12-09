module

public import JainFirst.Native.BlockF2NormalizedEndCoefficients
public import JainFirst.Native.BlockF2TailCornerFrame
import all JainFirst.Native.BlockFEnds
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart

/-!
# Actual normalized tail frames of geometric block strips

In the prescribed corner chart the two moving geometric trace constraints
are exactly the constant corner planes. The actual smooth principal field
therefore admits the explicit two-edge interpolation and its decaying inverse.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

local notation "V" => CornerCoordinates
local notation "M" => (Fin 3 → UnitSphere)
local notation "Point" => (ℝ × ℝ)
local notation "EndChart" => (PartialDiffeomorph vertexModel 𝓘(ℝ, V) M V ∞)
local notation "Pcorner" c => (fun (side : Bool) (_ : ℝ) ↦
  ite (side = true) (upperCornerPlane c) (lowerCornerPlane c))

/-- The literal pulled-back principal field in the prescribed corner chart. -/
@[expose] def blockEndChartPrincipal (ψ : EndChart) (u : Point → M) : Point → V →L[ℝ] V :=
  (potentialProductStructure (Fin 3)).chartPushforward ψ.toOpenPartialHomeomorph ∘ (ψ ∘ u)

/-- The literal zeroth-order term of the coordinate linearization. -/
@[expose] def blockEndChartZerothOrder (ψ : EndChart) (u : Point → M) : Point → V →L[ℝ] V :=
  stripChartZerothOrder
    ((potentialProductStructure (Fin 3)).chartPushforward ψ.toOpenPartialHomeomorph) (ψ ∘ u)

private theorem exists_geometric_blockEndFrame_on_region {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (c : Corner t) (ψ : EndChart) {u : Point → M}
    (hu : ContMDiffOn 𝓘(ℝ, Point) vertexModel ∞ u Floer.closedStrip)
    {U : Set Point} (hU : IsOpen U) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 ≤ B)
    (hProf : ∀ z ∈ U ∩ Floer.closedStrip, u z ∈ ψ.source ∧
      ‖blockEndChartPrincipal ψ u z - cornerPrincipalField c z‖ +
        ‖fderivWithin ℝ (blockEndChartPrincipal ψ u) Floer.closedStrip z‖ +
        ‖blockEndChartZerothOrder ψ u z‖ ≤ B * Real.exp (-κ * |z.1|)) :
    ∃ R ≥ (0 : ℝ), ∃ F : BlockStripLocalCornerFrame (t := t) (Pcorner c)
        (blockEndChartPrincipal ψ u) κ,
      F.corner = c ∧ F.region = U ∩ {z : Point | R < |z.1|} ∧
      ∀ z ∈ F.region ∩ Floer.closedStrip, u z ∈ ψ.source ∧
        ‖blockEndChartZerothOrder ψ u z‖ ≤ B * Real.exp (-κ * |z.1|) := by
  let J := potentialProductStructure (Fin 3)
  let w := ψ ∘ u
  have hw : ContDiffOn ℝ ∞ w (U ∩ Floer.closedStrip) :=
    (ψ.contMDiffOn.comp (hu.mono inter_subset_right) (fun z hz ↦ (hProf z hz).1)).contDiffOn
  have htarget : MapsTo w (U ∩ Floer.closedStrip) ψ.target :=
    fun z hz ↦ ψ.map_source (hProf z hz).1
  have hJ : ContDiffOn ℝ ∞ (blockEndChartPrincipal ψ u) (U ∩ Floer.closedStrip) :=
    (contDiffOn_partialChartStructure J ψ).comp hw htarget
  have hSq (z : Point) (hz : z ∈ U ∩ Floer.closedStrip) (v : V) :
      blockEndChartPrincipal ψ u z (blockEndChartPrincipal ψ u z v) = -v := by
    let q := w z
    have hq : q ∈ ψ.target := htarget hz
    have hx : u z ∈ ψ.source := (hProf z hz).1
    have hψs : ψ.symm q = u z := ψ.left_inv hx
    have hχ : MDifferentiableAt vertexModel 𝓘(ℝ, V) ψ (ψ.symm q) :=
      ψ.mdifferentiableAt (by simp) (hψs.symm ▸ hx)
    have hχInv : MDifferentiableAt 𝓘(ℝ, V) vertexModel ψ.symm q :=
      ψ.symm.mdifferentiableAt (by simp) hq
    simpa only [blockEndChartPrincipal, J, q, w, Function.comp_apply,
      SmoothAlmostComplexStructure.toContMDiff_chartPushforward] using
        (J.toContMDiff ⊤).chartPushforward_apply_chartPushforward_apply
          ψ.toOpenPartialHomeomorph hq hχ hχInv v
  have hJet (z : Point) (hz : z ∈ U ∩ Floer.closedStrip) :
      ‖blockEndChartPrincipal ψ u z - cornerPrincipalField c z‖ +
        ‖fderivWithin ℝ (blockEndChartPrincipal ψ u) Floer.closedStrip z‖ ≤
          B * Real.exp (-κ * |z.1|) :=
    (le_add_of_nonneg_right (norm_nonneg (blockEndChartZerothOrder ψ u z))).trans (hProf z hz).2
  obtain ⟨R, hR, F, hFc, hFr⟩ := exists_closed_stripCornerFrame_of_principal_decay ht0 ht c
    hU (blockEndChartPrincipal ψ u) hJ hSq hκ hB hJet
  refine ⟨R, hR, F, hFc, hFr, fun z hz ↦ ?_⟩
  have hzU : z ∈ U ∩ Floer.closedStrip := by rw [hFr] at hz; exact ⟨hz.1.1, hz.2⟩
  have h := hProf z hzU
  exact ⟨h.1, (le_add_of_nonneg_left (by positivity :
    0 ≤ ‖blockEndChartPrincipal ψ u z - cornerPrincipalField c z‖ +
      ‖fderivWithin ℝ (blockEndChartPrincipal ψ u) Floer.closedStrip z‖)).trans h.2⟩

/-- At either end of any geometric strip incident to the corner, one and the
same actual normalized chart gives exact inverse frame maps, with uniform
value bounds and exponentially decaying derivatives in the native norm. -/
theorem exists_normalized_blockEndChart_frames {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (c : Corner t) :
    ∃ (ψ : EndChart) (hc : c.val ∈ ψ.source),
      ψ c.val = 0 ∧ partialChartFrame ψ c.val hc = cornerFrame c ∧
      ψ.toOpenPartialHomeomorph.IsImage (vertexTorus t) (lowerCornerPlane c) ∧
      ψ.toOpenPartialHomeomorph.IsImage trine (upperCornerPlane c) ∧
      ∃ γ > 0, ∀ κ : ℝ, 0 < κ → κ < γ →
        (∀ {output : Chord t} (u : Floer.Strip stripData (cornerChord c) output),
          let w := stripMap u.map
          ∃ F : BlockStripLocalCornerFrame (t := t) (Pcorner c) (blockEndChartPrincipal ψ w) κ,
            ∃ R ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ),
            F.corner = c ∧ {z : Point | R < z.1} ⊆ F.region ∧
            ∀ z ∈ F.region ∩ Floer.closedStrip, w z ∈ ψ.source ∧
              ‖blockEndChartZerothOrder ψ w z‖ ≤ B * Real.exp (-κ * |z.1|)) ∧
        (∀ {input : Chord t} (u : Floer.Strip stripData input (cornerChord c)),
          let w := stripMap u.map
          ∃ F : BlockStripLocalCornerFrame (t := t) (Pcorner c) (blockEndChartPrincipal ψ w) κ,
            ∃ R ≥ (0 : ℝ), ∃ B ≥ (0 : ℝ),
            F.corner = c ∧ {z : Point | z.1 < -R} ⊆ F.region ∧
            ∀ z ∈ F.region ∩ Floer.closedStrip, w z ∈ ψ.source ∧
              ‖blockEndChartZerothOrder ψ w z‖ ≤ B * Real.exp (-κ * |z.1|)) := by
  obtain ⟨ψ, hc, hzero, hframe, hlo, hhi, _, γ, hγ, hdecay⟩ :=
    exists_normalized_blockEndChart_coefficientDecay ht0 ht c
  refine ⟨ψ, hc, hzero, hframe, hlo, hhi, γ, hγ, fun κ hκ hκγ ↦ ⟨?_, ?_⟩⟩
  · intro output u
    obtain ⟨B, hB, hProf⟩ := (hdecay κ hκ hκγ).1 u
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp hProf
    let R := max R₀ 0
    let U : Set Point := {z | R < z.1}
    have hR : 0 ≤ R := le_max_right _ _
    have hU : IsOpen U := isOpen_lt continuous_const continuous_fst
    have hProf' (z : Point) (hz : z ∈ U ∩ Floer.closedStrip) :
        stripMap u.map z ∈ ψ.source ∧
        ‖blockEndChartPrincipal ψ (stripMap u.map) z - cornerPrincipalField c z‖ +
          ‖fderivWithin ℝ (blockEndChartPrincipal ψ (stripMap u.map)) Floer.closedStrip z‖ +
          ‖blockEndChartZerothOrder ψ (stripMap u.map) z‖ ≤ B * Real.exp (-κ * |z.1|) := by
      have h₁ : R < z.1 := hz.1
      rw [abs_of_nonneg (hR.trans h₁.le), neg_mul]
      exact hR₀ z.1 ((le_max_left R₀ 0).trans h₁.le) z.2 hz.2
    obtain ⟨R', hR', F, hFc, hFr, hB'⟩ := exists_geometric_blockEndFrame_on_region ht0 ht c
      ψ u.smooth hU hκ hB.le hProf'
    refine ⟨F, max R R', hR.trans (le_max_left _ _), B, hB.le, hFc, ?_, hB'⟩
    intro z hz
    change max R R' < z.1 at hz
    have h₁ := (le_max_left R R').trans_lt hz
    have h₂ := (le_max_right R R').trans_lt hz
    rw [hFr]
    exact ⟨h₁, by change R' < |z.1|; rw [abs_of_nonneg (hR.trans h₁.le)]; exact h₂⟩
  · intro input u
    obtain ⟨B, hB, hProf⟩ := (hdecay κ hκ hκγ).2 u
    obtain ⟨R₀, hR₀⟩ := eventually_atBot.mp hProf
    let R := max (-R₀) 0
    let U : Set Point := {z | z.1 < -R}
    have hR : 0 ≤ R := le_max_right _ _
    have hU : IsOpen U := isOpen_lt continuous_fst continuous_const
    have hProf' (z : Point) (hz : z ∈ U ∩ Floer.closedStrip) :
        stripMap u.map z ∈ ψ.source ∧
        ‖blockEndChartPrincipal ψ (stripMap u.map) z - cornerPrincipalField c z‖ +
          ‖fderivWithin ℝ (blockEndChartPrincipal ψ (stripMap u.map)) Floer.closedStrip z‖ +
          ‖blockEndChartZerothOrder ψ (stripMap u.map) z‖ ≤ B * Real.exp (-κ * |z.1|) := by
      have h₁ : z.1 < -R := hz.1
      have h₂ : z.1 ≤ R₀ := by dsimp [R] at h₁; linarith [le_max_left (-R₀) (0 : ℝ)]
      rw [abs_of_nonpos (h₁.le.trans (neg_nonpos.mpr hR)), mul_neg, neg_mul, neg_neg]
      exact hR₀ z.1 h₂ z.2 hz.2
    obtain ⟨R', hR', F, hFc, hFr, hB'⟩ := exists_geometric_blockEndFrame_on_region ht0 ht c
      ψ u.smooth hU hκ hB.le hProf'
    refine ⟨F, max R R', hR.trans (le_max_left _ _), B, hB.le, hFc, ?_, hB'⟩
    intro z hz
    change z.1 < -(max R R') at hz
    have h₁ : z.1 < -R := hz.trans_le (neg_le_neg (le_max_left _ _))
    rw [hFr]
    refine ⟨h₁, ?_⟩
    change R' < |z.1|
    rw [abs_of_nonpos (h₁.le.trans (neg_nonpos.mpr hR))]
    linarith [le_max_right R R']

end JainFirst.Native.Slice.Block
