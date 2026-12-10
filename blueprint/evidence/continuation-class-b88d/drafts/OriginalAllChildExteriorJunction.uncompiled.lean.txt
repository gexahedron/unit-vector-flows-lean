module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalCylindricalCommonJunction
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalProbeSelection

/-! Original junction control outside every direct child cut.

One actual common clock is selected before any probe. At a represented
parent attachment the finite nearest-child theorem chooses, internally,
one child from all direct children at that same attachment. The common
four-branch theorem applies to that child's full cut. A bad-subsequence
contradiction then restores convergence on the supplied clock, so no
nearest child or additional selection remains in the conclusion. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness StripPrism EquationPassage ContinuationCentralEquationPassage ContinuationRemovable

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

/-- On one common original clock, every probe approaching a represented
parent attachment outside all its direct children's full slowly growing
cuts converges to the literal filled parent value. Each child may use
its own radius schedule. No selected nearest child, local mass estimate,
or target-image control is supplied by the caller. -/
theorem exists_common_all_child_exterior_junction_clock
    (hB : ∀ n, (u n).energy ≤ B)
    {β : Type} {roots : β → NativeBubbleRootDatum Ω}
    (forest : MatchedNativeBubbleForest P.packing roots)
    (hNearest : NativeForestNearestRows forest) :
    ∃ sel : ℕ → ℕ,StrictMono sel ∧ StrictMono (P.packing.subsequence ∘ sel) ∧
      ∀ (parent : Fin P.size) (q : ℂ),
        (∃ child,forest.parent child = some (parent,q)) →
      ∀ (τ : ℕ → ℕ),StrictMono τ →
      ∀ (probe : ℕ → ℂ) (rad : Fin P.size → ℕ → ℝ),
        (∀ child,forest.parent child = some (parent,q) →
          Tendsto (rad child) atTop atTop) →
        (∀ child,forest.parent child = some (parent,q) →
          Tendsto (fun n ↦
            (rad child n*|P.packing.scale child (sel (τ n))|)/
              |P.packing.scale parent (sel (τ n))|) atTop (𝓝 0)) →
        Tendsto (fun n ↦
          (probe n-P.packing.center parent (sel (τ n)))/
            (P.packing.scale parent (sel (τ n)):ℂ)) atTop (𝓝 q) →
        (∀ᶠ n in atTop,probe n ∈ complexStrip) →
        (∀ child,forest.parent child = some (parent,q) → ∀ᶠ n in atTop,
          match (P.actual.shapes.shape child).edge with
          | none => rad child n*|P.packing.scale child (sel (τ n))| ≤
              ContinuationLevelClass.interiorPhysicalRadius
                (P.packing.center child (sel (τ n))).re
                (P.packing.center child (sel (τ n))).im (L (probe n))
          | some top => (stripParameter (probe n).re,chordParameter (probe n).im) ∈
              if top then nativeUpperDiscExterior (P.packing.center child (sel (τ n))).re
                |P.packing.scale child (sel (τ n))| (rad child n)
              else nativeLowerDiscExterior (P.packing.center child (sel (τ n))).re
                |P.packing.scale child (sel (τ n))| (rad child n)) →
        Tendsto (fun n ↦ stripMap
          (u (P.packing.subsequence (sel (τ n)))).map (L (probe n)))
          atTop (𝓝 (P.packing.map parent q)) := by
  classical
  obtain ⟨sel,hSel,hOriginal,hCommon⟩ :=
    P.exists_common_all_edge_junction_clock hB forest hNearest
  refine ⟨sel,hSel,hOriginal,?_⟩
  intro parent q hRepresented τ hτ probe rad hRad hSlow hAt hStrip hOutside
  by_contra hNot
  obtain ⟨U,hU,hBad⟩ := Filter.not_tendsto_iff_exists_frequently_notMem.1 hNot
  obtain ⟨ψ,hψ,hAvoid⟩ := extraction_of_frequently_atTop hBad
  let children : Set (Fin P.size) := {child | forest.parent child = some (parent,q)}
  have hChildren : children.Nonempty := hRepresented
  obtain ⟨child,hChild,ν,hν,hClosest⟩ := exists_strict_nearest_finite_probe
    children children.toFinite hChildren
    (fun j n ↦ P.packing.center j (sel (τ (ψ n)))) (probe ∘ ψ)
  let κ := ψ ∘ ν
  have hκ : StrictMono κ := hψ.comp hν
  have hLimit := hCommon child parent q hChild (τ ∘ κ) (hτ.comp hκ)
    (probe ∘ κ) (rad child ∘ κ)
    ((hRad child hChild).comp hκ.tendsto_atTop)
    ((hSlow child hChild).comp hκ.tendsto_atTop)
    (hAt.comp hκ.tendsto_atTop)
    (hκ.tendsto_atTop.eventually hStrip)
    (hκ.tendsto_atTop.eventually (hOutside child hChild))
    (fun j hj ↦ Eventually.of_forall fun n ↦ hClosest j hj n)
  obtain ⟨n,hn⟩ := (hLimit.eventually_mem hU).exists
  exact hAvoid (ν n) hn

end CylindricalBubbleAllSitePacking
end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.exists_common_all_child_exterior_junction_clock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSitePacking.exists_common_all_child_exterior_junction_clock
