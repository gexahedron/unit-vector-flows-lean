module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleRootPackingWitnessCore
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleExtraction
import all JainFirst.StripCompactnessRescaling

/-! Common exact native caller geometry for each selected cylindrical
site. This packet describes only the original local gauge, target,
physical readout, actual branes and disc completion. It contains no
neck equality, compact-mass, or maximality callback. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles
open Floer Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.ContinuationCentralSmallEnergy ContinuationRemovable
  JainFirst.NativeInterface.V2 StripCompactness

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10700000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 850000

variable {E : Type} [Fintype E] [DecidableEq E] {edge : E}

local notation "R2" => (ℝ × ℝ)
local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "IR" => 𝓘(ℝ,R2)
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "Ig" => ModelWithCorners.prod IR Iret
local notation "Ω" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "hΩ" => (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD))
local notation "hω" => (hΩ).isNondegenerate
local notation "Y" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "e" => (cobordismFixedBoundary_fullAmbientInclusion RD)
local notation "eG" => (Prod.map (id : R2 → R2) (e : Target → Y))
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "Gauge" => ((R2 × Target) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × Target))

variable {D : ContinuationData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
  {input output : C(ChordInterval,CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {σ : ℕ → ℕ} {shift : ℕ → ℝ}
  {D' : ContinuationData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
  {q : ℝ × ℝ} {K lo hi : Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))}

/-- The exact frozen analytic ingredients at one genuine selected
cylindrical site, in the unshifted physical coordinates of its level. -/
structure CylindricalBubbleAllSiteGeometry
    (u : ℕ → ContinuationStrip D lower upper input output)
    (σ : ℕ → ℕ) (shift : ℕ → ℝ) (D' : ContinuationData Ω)
    (q : R2) (K lo hi : Set Target) where
  gauge : Gauge
  first : ∀ X : R2 × Target, (gauge X).1 = X.1
  horizontal : ∀ X (v : TangentSpace Ig X),
    (SmoothAlmostComplexStructure.pullback gauge (continuationPhysicalGraphACS hω D') X v).1 =
      (-v.1.2,v.1.1)
  vertical : ∀ (X : R2 × Target) (v : TangentSpace Iret X.2), v ≠ 0 →
    0 < (Ω).eval₂ X.2 v
      (SmoothAlmostComplexStructure.pullback gauge (continuationPhysicalGraphACS hω D') X (0,v)).2
  compact : IsCompact K
  confined : ∀ n, MapsTo (selectedBubbleWindowMap u σ shift n) Floer.closedStrip K
  graph : SelectedBubbleGraphInput hω D' gauge u σ shift (closedBall q 1) K
  read : R2 × Y → Y
  smoothRead : ContDiff ℝ 1 read
  physicalRead : ∀ᶠ n in atTop, EqOn
      (read ∘ (eG ∘ selectedWindowGaugedComplexGraph gauge u σ shift n))
      ((e ∘ selectedBubbleWindowMap u σ shift n) ∘ L)
      (complexStrip ∩ L ⁻¹' ball q 1)
  lowerBrane : BraneData Iret Target
  upperBrane : BraneData Iret Target
  [lowerBoundaryless : lowerBrane.model.Boundaryless]
  [upperBoundaryless : upperBrane.model.Boundaryless]
  [lowerManifold : IsManifold lowerBrane.model ∞ lowerBrane.carrier]
  [upperManifold : IsManifold upperBrane.model ∞ upperBrane.carrier]
  lowerLag : (hω).IsLagrangianEmbedding lowerBrane.model lowerBrane.embedding
  upperLag : (hω).IsLagrangianEmbedding upperBrane.model upperBrane.embedding
  lowerClosed : IsClosed (range lowerBrane.embedding)
  upperClosed : IsClosed (range upperBrane.embedding)
  trace : ∀ᶠ n in atTop, ∀ z ∈ complexStrip ∩ L ⁻¹' closedBall q 1,
      let w := selectedWindowGaugedComplexGraph gauge u σ shift n z
      (z.im = 0 → w.2 ∈ range lowerBrane.embedding) ∧ (z.im = 1 → w.2 ∈ range upperBrane.embedding)
  finish : ∀ top : Bool, SelectedDiscClosure hω D' gauge (L (LInv q))
    K top (if top then range upperBrane.embedding else range lowerBrane.embedding) (if top then hi else lo)
  frozen : ∀ top : Bool, q.2 = (if top then 1 else 0) →
    ∀ x ∈ (if top then hi else lo),
      (gauge.symm (q,x)).2 ∈ (if top then range upperBrane.embedding else range lowerBrane.embedding)

attribute [instance] CylindricalBubbleAllSiteGeometry.lowerBoundaryless
  CylindricalBubbleAllSiteGeometry.upperBoundaryless CylindricalBubbleAllSiteGeometry.lowerManifold
  CylindricalBubbleAllSiteGeometry.upperManifold

namespace CylindricalBubbleAllSiteGeometry

variable (A : CylindricalBubbleAllSiteGeometry u σ shift D' q K lo hi)

theorem graph_first (n : ℕ) (z : ℂ) : (selectedWindowGaugedComplexGraph A.gauge u σ shift n z).1 = L z := by
  let X := (L z, selectedBubbleWindowMap u σ shift n (L z))
  change (A.gauge.symm X).1 = X.1
  rw [← A.first (A.gauge.symm X),A.gauge.apply_symm_apply]

theorem trace_ball : ∀ᶠ n in atTop, ∀ z ∈ complexStrip ∩ L ⁻¹' ball q 1,
      let w := selectedWindowGaugedComplexGraph A.gauge u σ shift n z
      (z.im = 0 → w.2 ∈ range A.lowerBrane.embedding) ∧ (z.im = 1 → w.2 ∈ range A.upperBrane.embedding) := by
  filter_upwards [A.trace] with n hn z hz
  exact hn z ⟨hz.1,ball_subset_closedBall hz.2⟩

def edgeBrane (top : Bool) : BraneData Iret Target := if top then A.upperBrane else A.lowerBrane

instance edgeBoundaryless (top : Bool) : (A.edgeBrane top).model.Boundaryless := by
  cases top
  · exact A.lowerBoundaryless
  · exact A.upperBoundaryless

instance edgeManifold (top : Bool) : IsManifold (A.edgeBrane top).model ∞ (A.edgeBrane top).carrier := by
  cases top
  · exact A.lowerManifold
  · exact A.upperManifold

theorem edgeLag (top : Bool) : (hω).IsLagrangianEmbedding (A.edgeBrane top).model (A.edgeBrane top).embedding := by
  cases top
  · exact A.lowerLag
  · exact A.upperLag

theorem edgeClosed (top : Bool) : IsClosed (range (A.edgeBrane top).embedding) := by
  cases top
  · exact A.lowerClosed
  · exact A.upperClosed

theorem edge_range (top : Bool) :
    range (A.edgeBrane top).embedding = if top then range A.upperBrane.embedding else range A.lowerBrane.embedding := by
  cases top <;> rfl

theorem trace_closed_edge (top : Bool) (hq : q.2 = if top then 1 else 0) :
    ∀ᶠ n in atTop, ∀ z ∈ closedBall q 1, z.2 = q.2 →
      (A.gauge.symm (z,selectedBubbleWindowMap u σ shift n z)).2 ∈ range (A.edgeBrane top).embedding := by
  filter_upwards [A.trace] with n hn z hz he
  have hL : L (LInv z) = z := Complex.equivRealProdCLM.apply_symm_apply z
  have hi : (LInv z).im = z.2 := congrArg Prod.snd hL
  have hZ : LInv z ∈ complexStrip ∩ L ⁻¹' closedBall q 1 := by
    refine ⟨?_,?_⟩
    · change (LInv z).im ∈ Icc (0:ℝ) 1
      rw [hi,he,hq]
      cases top <;> simp
    · simpa only [mem_preimage,hL] using hz
  have hh := hn (LInv z) hZ
  rw [A.edge_range]
  cases top
  · have hh' := hh.1 (hi.trans (he.trans hq))
    simpa only [Bool.false_eq_true,ite_false,selectedWindowGaugedComplexGraph,Function.comp_apply,fixedPhysicalGraph,hL] using hh'
  · have hh' := hh.2 (hi.trans (he.trans hq))
    simpa only [ite_true,selectedWindowGaugedComplexGraph,Function.comp_apply,fixedPhysicalGraph,hL] using hh'

theorem frozen_edge (top : Bool) (hq : q.2 = if top then 1 else 0)
    (x : Target) (hx : x ∈ if top then hi else lo) :
    (A.gauge.symm (q,x)).2 ∈ range (A.edgeBrane top).embedding :=
  (A.edge_range top).symm ▸ A.frozen top hq x hx

end CylindricalBubbleAllSiteGeometry

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteGeometry.trace_closed_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteGeometry.trace_closed_edge
