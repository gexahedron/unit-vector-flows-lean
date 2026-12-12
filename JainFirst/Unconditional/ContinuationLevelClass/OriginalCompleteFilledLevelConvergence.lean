module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalAllRootExteriorJunction
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalCompleteLevelReadback
public import JainFirst.Unconditional.ContinuationLevelClass.OriginalCoefficientFiniteForestExcision
public import JainFirst.Unconditional.ContinuationLevelClass.PatchedParentJunctionRestoration
import all JainFirst.StripCompactnessRescaling

/-! Whole filled-level limits of the actual completed forest complement.
The exact selected level sites are retained. Root caps match those same
filled values, and all other original levels' cuts leave bounded tests.
The original all-root junction producer controls strict exterior probes;
the continuous complement is not assumed to solve any equation.
-/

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

namespace CylindricalBubbleAllSiteExtraction

variable {hQ W s p b}
  {A : CylindricalBubbleAllSiteLevelReadback hQ W s p b K c u δc δe B χ}
  (X : CylindricalBubbleAllSiteExtraction hQ W s p b A)

local notation "P" => X.chosen
local notation "Forest" => X.trees.forest


open ContinuationLevelClass ContinuationMovingCoefficientLabels

/-- One actual root-junction refinement restores every original filled
level for any completed coefficient-cut state on any later strict clock.
The supplied initial clock may already retain all parent junctions. -/
theorem exists_complete_state_filled_level_clock_after
    (hB : ∀ n,(u n).energy ≤ B)
    (hNearest : NativeForestNearestRows X.trees.forest)
    (initial : ℕ → ℕ) (hInitial : StrictMono initial) :
    ∃ sel : ℕ → ℕ,StrictMono sel ∧
      StrictMono ((P).packing.subsequence ∘ (initial ∘ sel)) ∧
      ∀ (τ : ℕ → ℕ),StrictMono τ →
      ∀ (lo hi : Set Target)
        (hLo : ∀ r,(A.roots r).lower ⊆ lo)
        (hHi : ∀ r,(A.roots r).upper ⊆ hi)
        (hOriginalLo : ∀ n x,(u n).map (x,0) ∈ lo)
        (hOriginalHi : ∀ n x,(u n).map (x,1) ∈ hi),
      ∀ S : CoefficientForestCutState (P).actual X.trees hLo hHi
        hOriginalLo hOriginalHi Finset.univ (initial ∘ sel ∘ τ),
      ∀ j : Fin (A.length+1),
        TendstoLocallyUniformlyOn
          (fun n x ↦ signedStripPhysicalMap (S.square n)
            (x+(A.ordered.centre j
              ((P).τ ((P).retains.select (initial (sel (τ n))))),0)))
          (A.filledLevel j) atTop Floer.closedStrip := by
  classical
  obtain ⟨sel,hSel,hOriginal,hProbes⟩ :=
    X.exists_all_site_root_exterior_junction_clock_after hB hNearest initial hInitial
  refine ⟨sel,hSel,hOriginal,?_⟩
  intro τ hτ lo hi hLo hHi hOriginalLo hOriginalHi S j
  let σ := initial ∘ sel ∘ τ
  let shift (n : ℕ) := A.ordered.centre j ((P).τ ((P).retains.select (σ n)))
  let original (n : ℕ) (x : R2) :=
    stripMap (u ((P).packing.subsequence (σ n))).map (x+(shift n,0))
  let patched (n : ℕ) (x : R2) :=
    signedStripPhysicalMap (S.square n) (x+(shift n,0))
  have hCoordinate (n : ℕ) (x : R2) :
      L ((shift n:ℂ)+LInv x) = x+(shift n,0) := by
    rw [map_add,ContinuousLinearEquiv.apply_symm_apply]
    change (shift n,0)+x = x+(shift n,0)
    exact add_comm _ _
  have hStrip (n : ℕ) (x : R2) (hx : x ∈ Floer.closedStrip) :
      L ((shift n:ℂ)+LInv x) ∈ Floer.closedStrip := by
    rw [hCoordinate]
    change x.2+0 ∈ Icc (0:ℝ) 1
    simpa only [add_zero] using (show x.2 ∈ Icc (0:ℝ) 1 from hx)
  have hFront (k : Fin (P).size) (hk : (Forest).parent k = none) :
      k ∈ (Finset.univ : Finset (Fin (P).size)) ∧
        ∀ parent,(Forest).IsParent parent k →
          parent ∉ (Finset.univ : Finset (Fin (P).size)) := by
    refine ⟨Finset.mem_univ _,?_⟩
    intro parent ⟨q,hq⟩
    rw [hk] at hq
    cases hq
  have hRoot (k : Fin (P).size)
      (hk : k ∈ (Finset.univ : Finset (Fin (P).size)) ∧
        ∀ parent,(Forest).IsParent parent k →
          parent ∉ (Finset.univ : Finset (Fin (P).size))) :
      (Forest).parent k = none := by
    cases hParent : (Forest).parent k with
    | none => rfl
    | some row => exact (hk.2 row.1 ⟨row.2,hParent⟩ (Finset.mem_univ _)).elim
  let Root := {k : Fin (P).size // (Forest).parent k = none ∧ ((P).payload.root k).1 = j}
  let site (k : Root) : R2 := ((P).payload.root k.val).2.val
  let levelCut (k : Root) (n : ℕ) : Set R2 :=
    {x | (shift n:ℂ)+LInv x ∈ originalForestPhysicalCut (P).actual σ S.radius k.val n}
  have hSite (k : Root) : site k ∈ Floer.closedStrip :=
    A.site_mem_closedStrip ((P).payload.root k.val)
  have hShrink : ∀ k : Root,∀ δ > 0,∀ᶠ n in atTop,
      ∀ x ∈ levelCut k n,dist x (site k) < δ := by
    intro k δ hδ
    exact (P).complete_state_root_cut_shrinks_in_level S j k.val
      k.property.1 k.property.2 δ hδ
  have hCap : ∀ᶠ n in atTop,∀ k : Root,∀ x : R2,
      x ∈ Floer.closedStrip → x ∈ levelCut k n →
      dist (patched n x) (A.filledLevel j (site k)) ≤ S.error n := by
    filter_upwards [S.caps] with n hn k x _hx hCut
    have h := hn k.val (hFront k.val k.property.1) _ hCut
    rw [hCoordinate,(Forest).root_match k.val k.property.1,X.root_exact] at h
    change dist (patched n x)
      (A.filledLevel ((P).payload.root k.val).1 (site k)) ≤ S.error n at h
    simpa only [k.property.2] using h
  have hOutside : ∀ q ∈ Floer.closedStrip ∩ (A.punctures j : Set R2),
      ∃ r > 0,∀ᶠ n in atTop,∀ x ∈ Floer.closedStrip,
        dist x q < r → (∀ k : Root,x ∉ levelCut k n) →
          dist (patched n x) (original n x) ≤ S.error n := by
    intro q _hq
    have hOther := (P).complete_state_other_level_cuts_avoid_bounded_test S j
      (isCompact_closedBall q 1).isBounded
    refine ⟨1,zero_lt_one,?_⟩
    filter_upwards [S.exterior,hOther] with n hExt hOthern x hx hdist hAvoid
    have h := hExt ((shift n:ℂ)+LInv x) (hStrip n x hx) (by
      intro k hk
      have hkRoot := hRoot k hk
      by_cases hkLevel : ((P).payload.root k).1 = j
      · exact hAvoid ⟨k,hkRoot,hkLevel⟩
      · exact hOthern k hkRoot hkLevel x (mem_closedBall.2 hdist.le))
    simpa only [hCoordinate] using h
  have hCont := ((P).filled_level_values_off_after_refinement σ S.clock_strict j).1
  have hAway := (P).complete_state_level_values_away S j
  change TendstoLocallyUniformlyOn patched (A.filledLevel j) atTop Floer.closedStrip
  refine patched_parent_values_locally_uniform_of_local_original_junction_probes
    (A.punctures j).finite_toSet.isClosed hCont site hSite levelCut hShrink
    original patched S.error S.error_zero hCap hOutside ?_ hAway
  intro q hq ν hν z hzS hz hEx
  let root : A.Site := ⟨j,⟨q,hq.2⟩⟩
  let probe (n : ℕ) : ℂ := (shift (ν n):ℂ)+LInv (z n)
  have hAt : Tendsto (fun n ↦ probe n-
      (A.ordered.centre root.1
        ((P).τ ((P).retains.select (initial (sel ((τ ∘ ν) n))))):ℂ))
      atTop (𝓝 (LInv root.2.val)) := by
    have h := ((LInv).continuous.tendsto q).comp hz
    simpa only [probe,shift,σ,root,Function.comp_def,add_sub_cancel_left] using h
  have hProbeStrip : ∀ n,L (probe n) ∈ Floer.closedStrip :=
    fun n ↦ hStrip (ν n) (z n) (hzS n)
  have hRadius : ∀ k,(Forest).parent k = none → (P).payload.root k = root →
      Tendsto (fun n ↦ S.radius k (ν n)) atTop atTop := by
    intro k hk _hLabel
    exact (S.radius_grows k (hFront k hk)).comp hν.tendsto_atTop
  have hSlow : ∀ k,(Forest).parent k = none → (P).payload.root k = root →
      Tendsto (fun n ↦ S.radius k (ν n)*
        |(P).packing.scale k (initial (sel ((τ ∘ ν) n)))|) atTop (𝓝 0) := by
    intro k hk _hLabel
    simpa only [σ,Function.comp_def] using
      (S.physical_small k (hFront k hk)).comp hν.tendsto_atTop
  have hExterior : ∀ k,(Forest).parent k = none → (P).payload.root k = root →
      ∀ᶠ n in atTop,
      match ((P).actual.shapes.shape k).edge with
      | none => S.radius k (ν n)*
          |(P).packing.scale k (initial (sel ((τ ∘ ν) n)))| ≤
          interiorPhysicalRadius ((P).packing.center k (initial (sel ((τ ∘ ν) n)))).re
            ((P).packing.center k (initial (sel ((τ ∘ ν) n)))).im (L (probe n))
      | some top => (stripParameter (probe n).re,chordParameter (probe n).im) ∈
          if top then nativeUpperDiscExterior
            ((P).packing.center k (initial (sel ((τ ∘ ν) n)))).re
            |(P).packing.scale k (initial (sel ((τ ∘ ν) n)))| (S.radius k (ν n))
          else nativeLowerDiscExterior
            ((P).packing.center k (initial (sel ((τ ∘ ν) n)))).re
            |(P).packing.scale k (initial (sel ((τ ∘ ν) n)))| (S.radius k (ν n)) := by
    intro k hk hLabel
    have hLevel : ((P).payload.root k).1 = j :=
      congrArg (fun r : A.Site ↦ r.1) hLabel
    exact Eventually.of_forall fun n ↦
      S.exterior_readback (ν n) k (probe n) (hProbeStrip n)
        (hEx n ⟨k,hk,hLevel⟩)
  have hLimit := hProbes root (τ ∘ ν) (hτ.comp hν) probe
    (fun k n ↦ S.radius k (ν n)) hRadius hSlow hAt
    (Eventually.of_forall hProbeStrip) hExterior
  have hValue (n : ℕ) :
      stripMap (u ((P).packing.subsequence (σ (ν n)))).map (L (probe n)) =
        original (ν n) (z n) := by
    dsimp only [probe,original]
    rw [hCoordinate]
  exact hLimit.congr hValue

/-- The actual original extraction admits a fully processed coefficient
cut state whose continuous complement converges on every entire original
filled level. Parent selection, root-junction selection and finite
postorder selection occur on one factored original clock. -/
theorem exists_complete_coefficient_state_with_whole_filled_levels
    (hB : ∀ n,(u n).energy ≤ B)
    (hNearest : NativeForestNearestRows X.trees.forest) :
    ∃ (hLo : ∀ r,(A.roots r).lower ⊆
          movingCoefficientLower G edge hRef upper hUpper a)
      (hHi : ∀ r,(A.roots r).upper ⊆ Uret)
      (hOriginalLo : ∀ n x,(u n).map (x,0) ∈
          movingCoefficientLower G edge hRef upper hUpper a)
      (hOriginalHi : ∀ n x,(u n).map (x,1) ∈ Uret),
      ∃ σ : ℕ → ℕ,StrictMono σ ∧ StrictMono ((P).packing.subsequence ∘ σ) ∧
        ∃ S : CoefficientForestCutState (P).actual X.trees hLo hHi
          hOriginalLo hOriginalHi Finset.univ σ,
          ∀ j : Fin (A.length+1),
            TendstoLocallyUniformlyOn
              (fun n x ↦ signedStripPhysicalMap (S.square n)
                (x+(A.ordered.centre j ((P).τ ((P).retains.select (σ n))),0)))
              (A.filledLevel j) atTop Floer.closedStrip := by
  obtain ⟨hLo,hHi,hOriginalLo,hOriginalHi,parentClock,hParent,hOriginalParent,hFinish⟩ :=
    (P).exists_complete_coefficient_forest_cut_state hB X.trees X.root_exact hNearest
  obtain ⟨rootClock,hRoot,_hOriginalRoot,hWhole⟩ :=
    X.exists_complete_state_filled_level_clock_after hB hNearest parentClock hParent
  obtain ⟨final,hFinal,⟨S⟩⟩ := hFinish rootClock hRoot
  let σ := parentClock ∘ rootClock ∘ final
  have hσ : StrictMono σ := hParent.comp (hRoot.comp hFinal)
  have hOriginal : StrictMono ((P).packing.subsequence ∘ σ) :=
    hOriginalParent.comp (hRoot.comp hFinal)
  refine ⟨hLo,hHi,hOriginalLo,hOriginalHi,σ,hσ,hOriginal,S,?_⟩
  exact hWhole final hFinal _ _ hLo hHi hOriginalLo hOriginalHi S

end CylindricalBubbleAllSiteExtraction
end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteExtraction.exists_complete_state_filled_level_clock_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteExtraction.exists_complete_state_filled_level_clock_after

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteExtraction.exists_complete_coefficient_state_with_whole_filled_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteExtraction.exists_complete_coefficient_state_with_whole_filled_levels
