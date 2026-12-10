module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalAllChildExteriorJunction
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadChartShapes
import all JainFirst.StripCompactnessRescaling

/-! Actual parent-domain probes and the original physical strip.

The stored chart shape supplies the genuine two-sided plane clearance,
or the literal signed boundary edge. This geometric information places
convergent probes of the actual native domain in the physical strip,
including probes at stored attachment points. The all-child original
junction theorem then applies without a supplied strip-membership
certificate or an auxiliary nearest-child choice. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness StripPrism EquationPassage ContinuationCentralEquationPassage ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10700000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 850000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm

/-- The actual signed affine chart sends every convergent moving probe
in its native domain into the original closed strip eventually. Plane
clearance handles both signs; a disc keeps its literal physical edge
and its inward signed scale. No puncture-avoidance premise is needed. -/
theorem NativePhysicalChartShape.eventually_affine_moving_probe_mem_strip
    {c : ℕ → ℂ} {r : ℕ → ℝ} {S : Set ℂ}
    (shape : NativePhysicalChartShape c r S)
    (hNonzero : ∀ᶠ n in atTop,r n ≠ 0)
    (hScale : Tendsto r atTop (𝓝 0))
    {z : ℕ → ℂ} {q : ℂ}
    (hDomain : ∀ᶠ n in atTop,z n ∈ S)
    (hLimit : Tendsto z atTop (𝓝 q)) :
    ∀ᶠ n in atTop,planeRescale (c n) (r n) (z n) ∈ complexStrip := by
  have hIm : Tendsto (fun n ↦ (z n).im) atTop (𝓝 q.im) :=
    (Complex.continuous_im.tendsto q).comp hLimit
  have hCoord (n : ℕ) :
      (planeRescale (c n) (r n) (z n)).im = (c n).im+r n*(z n).im := by
    simp only [planeRescale,Complex.add_im,Complex.smul_im,smul_eq_mul]
  cases hEdge : shape.edge with
  | none =>
    have hClear := shape.planeClearance hEdge
    let B : ℝ := |q.im|+1
    have hBound : ∀ᶠ n in atTop,|(z n).im| ≤ B :=
      (hIm.abs.eventually (Iio_mem_nhds (lt_add_one |q.im|))).mono fun _ hn ↦ hn.le
    filter_upwards [hNonzero,hClear.1.eventually_ge_atTop B,
      hClear.2.eventually_ge_atTop B,hBound] with n hn hLower hUpper hz
    have hr : 0 < |r n| := abs_pos.2 hn
    have hLo : B*|r n| ≤ (c n).im := (le_div_iff₀ hr).1 hLower
    have hHi : B*|r n| ≤ 1-(c n).im := (le_div_iff₀ hr).1 hUpper
    have hProduct : |r n*(z n).im| ≤ B*|r n| := calc
      |r n*(z n).im| = |r n| *|(z n).im| := abs_mul _ _
      _ ≤ |r n| *B := mul_le_mul_of_nonneg_left hz (abs_nonneg _)
      _ = B*|r n| := mul_comm _ _
    change (planeRescale (c n) (r n) (z n)).im ∈ Icc (0:ℝ) 1
    rw [hCoord]
    exact ⟨by linarith only [hLo,(abs_le.1 hProduct).1],
      by linarith only [hHi,(abs_le.1 hProduct).2]⟩
  | some top =>
    have hDom : S = boundaryHalfPlane := by
      simpa only [hEdge,compactRootDomain] using shape.domain_eq
    have hProduct : Tendsto (fun n ↦ r n*(z n).im) atTop (𝓝 0) := by
      simpa only [zero_mul] using hScale.mul hIm
    have hAbs : Tendsto (fun n ↦ |r n*(z n).im|) atTop (𝓝 0) := by
      simpa only [abs_zero] using hProduct.abs
    filter_upwards [shape.literalEdge top hEdge,shape.signedEdge top hEdge,
      hDomain,hAbs.eventually (Iio_mem_nhds zero_lt_one)] with n hLiteral hSign hz hSmall
    have hz' : 0 ≤ (z n).im := by
      rw [hDom] at hz
      exact hz
    change (planeRescale (c n) (r n) (z n)).im ∈ Icc (0:ℝ) 1
    rw [hCoord,hLiteral]
    cases top
    · simp only [Bool.false_eq_true,ite_false] at hSign ⊢
      have hNonneg : 0 ≤ r n*(z n).im := mul_nonneg hSign.le hz'
      exact ⟨by linarith only [hNonneg],
        by linarith only [(abs_lt.1 hSmall).2]⟩
    · simp only [ite_true] at hSign ⊢
      have hNonpos : r n*(z n).im ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hSign.le hz'
      exact ⟨by linarith only [(abs_lt.1 hSmall).1],
        by linarith only [hNonpos]⟩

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

local notation "Ω" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "Ends" => (fun _ : Bool ↦ Aret)
local notation "SignedLower" => (fun plus : Bool ↦ Lret (if plus then chordFinish else chordStart))
local notation "Upper" => (fun _ : Bool ↦ Uret)
local notation "Carrier" => (fun _ : Bool ↦ Bret)

variable {K : Family G φ edge hRef upper hUpper hR
    (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward}
  {c : HilbertParameters}
  {i : HamiltonianChord (retainedData hQ W p s b)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper
      (NativeCylindricalAdmissible.bufferedWindow W) a forward chordFinish) (NativeInterface.V2.BraneData.support (upperBrane edge hR s))}
  {o : HamiltonianChord (retainedData hQ W p s b)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper
      (NativeCylindricalAdmissible.bufferedWindow W) a forward chordStart) (NativeInterface.V2.BraneData.support (upperBrane edge hR s))}
  {u : ℕ → ContinuationStrip (K.family.data c)
    (NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper
      (NativeCylindricalAdmissible.bufferedWindow W) a forward) (fun _ ↦ (NativeInterface.V2.BraneData.support (upperBrane edge hR s))) i.val o.val}
  {δc δe B χ : ℝ}

namespace CylindricalBubbleAllSitePacking

variable {hQ W s p b}
  {A : CylindricalBubbleAllSiteLevelReadback hQ W s p b K c u δc δe B χ}
  (P : CylindricalBubbleAllSitePacking hQ W s p b A)

/-- Original parent-domain probes outside every direct child's full
slowly growing cut converge to the literal parent value. Physical strip
containment is derived from the actual shape and anchors; it is not an
extra premise. The common selection precedes every parent and probe. -/
theorem exists_common_parent_domain_exterior_junction_clock
    (hB : ∀ n,(u n).energy ≤ B)
    {β : Type} {roots : β → NativeBubbleRootDatum Ω}
    (forest : MatchedNativeBubbleForest P.packing roots)
    (hNearest : NativeForestNearestRows forest) :
    ∃ sel : ℕ → ℕ,StrictMono sel ∧ StrictMono (P.packing.subsequence ∘ sel) ∧
      ∀ (parent : Fin P.size) (q : ℂ),
        (∃ child,forest.parent child = some (parent,q)) →
      ∀ (τ : ℕ → ℕ),StrictMono τ →
      ∀ (z : ℕ → ℂ) (rad : Fin P.size → ℕ → ℝ),
        Tendsto z atTop (𝓝 q) →
        (∀ᶠ n in atTop,z n ∈ P.packing.domain parent) →
        (∀ child,forest.parent child = some (parent,q) →
          Tendsto (rad child) atTop atTop) →
        (∀ child,forest.parent child = some (parent,q) →
          Tendsto (fun n ↦
            (rad child n*|P.packing.scale child (sel (τ n))|)/
              |P.packing.scale parent (sel (τ n))|) atTop (𝓝 0)) →
        let physical (n : ℕ) := planeRescale (P.packing.center parent (sel (τ n)))
          (P.packing.scale parent (sel (τ n))) (z n)
        (∀ child,forest.parent child = some (parent,q) → ∀ᶠ n in atTop,
          match (P.actual.shapes.shape child).edge with
          | none => rad child n*|P.packing.scale child (sel (τ n))| ≤
              ContinuationLevelClass.interiorPhysicalRadius
                (P.packing.center child (sel (τ n))).re
                (P.packing.center child (sel (τ n))).im (L (physical n))
          | some top => (stripParameter (physical n).re,chordParameter (physical n).im) ∈
              if top then nativeUpperDiscExterior (P.packing.center child (sel (τ n))).re
                |P.packing.scale child (sel (τ n))| (rad child n)
              else nativeLowerDiscExterior (P.packing.center child (sel (τ n))).re
                |P.packing.scale child (sel (τ n))| (rad child n)) →
        Tendsto (fun n ↦ stripMap
          (u (P.packing.subsequence (sel (τ n)))).map (L (physical n)))
          atTop (𝓝 (P.packing.map parent q)) := by
  obtain ⟨sel,hSel,hOriginal,hPhysical⟩ :=
    P.exists_common_all_child_exterior_junction_clock hB forest hNearest
  refine ⟨sel,hSel,hOriginal,?_⟩
  intro parent q hRepresented τ hτ z rad hLimit hDomain hRad hSlow
  dsimp only
  intro hOutside
  let σ := sel ∘ τ
  have hσ : StrictMono σ := hSel.comp hτ
  let physical (n : ℕ) := planeRescale (P.packing.center parent (σ n))
    (P.packing.scale parent (σ n)) (z n)
  have hNonzero := hσ.tendsto_atTop.eventually (P.packing.scale_nonzero parent)
  have hStrip :=
    ((P.actual.shapes.shape parent).refine hσ).eventually_affine_moving_probe_mem_strip
      hNonzero ((P.actual.shapes.anchors.anchor parent).2.comp hσ.tendsto_atTop)
      hDomain hLimit
  have hCoordinate : Tendsto (fun n ↦
      (physical n-P.packing.center parent (σ n))/(P.packing.scale parent (σ n):ℂ))
      atTop (𝓝 q) := by
    refine hLimit.congr' ?_
    filter_upwards [hNonzero] with n hn
    have hc : (P.packing.scale parent (σ n):ℂ) ≠ 0 := by exact_mod_cast hn
    simp only [physical,planeRescale,add_sub_cancel_left,Complex.real_smul]
    exact (mul_div_cancel_left₀ (z n) hc).symm
  exact hPhysical parent q hRepresented τ hτ physical rad
    hRad hSlow hCoordinate hStrip hOutside

end CylindricalBubbleAllSitePacking
end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativePhysicalChartShape.eventually_affine_moving_probe_mem_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativePhysicalChartShape.eventually_affine_moving_probe_mem_strip

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.exists_common_parent_domain_exterior_junction_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.exists_common_parent_domain_exterior_junction_clock
