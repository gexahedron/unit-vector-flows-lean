module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedDiscOrderedZero
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualActualMixedBoundaryGap
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneOrdered

/-! The finite signed cylindrical attachment chain. Each actual
adjacent gap is proved using one clean native fixed ring, not
vanishing mass of the full annulus. -/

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

local notation "Gauge" => ((R2 × Target) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × Target))

open StableExtraction

local notation "IC" => 𝓘(ℝ,ℂ)
local notation "HP" => boundaryHalfPlane
local notation "aff" => StableExtraction.planeRescale



theorem cylindrical_selected_boundary_radial_mark_chain_of_zero_clean_mass
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (hσ : StrictMono σ) (shift : ℕ → ℝ)
    (D' : ContinuationData Ω) (g : Gauge)
    (hFirst : ∀ x : R2 × Target, (g x).1 = x.1)
    (hHoriz : ∀ q (v : TangentSpace Ig q),
      (SmoothAlmostComplexStructure.pullback g (continuationPhysicalGraphACS hω D') q v).1 =
        (-v.1.2,v.1.1))
    (hVert : ∀ (q : R2 × Target) (v : TangentSpace Iret q.2), v ≠ 0 →
      0 < (Ω).eval₂ q.2 v
        (SmoothAlmostComplexStructure.pullback g (continuationPhysicalGraphACS hω D') q (0,v)).2)
    {F H N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] {I' : ModelWithCorners ℝ F H} [I'.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I' ∞ N]
    {j : N → Target} (hLag : (hω).IsLagrangianEmbedding I' j) (hClosed : IsClosed (range j))
    (top : Bool) {q : R2} (hq : q.2 = if top then 1 else 0)
    {K : Set Target} (hK : IsCompact K)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u σ shift n) Floer.closedStrip K)
    (hData : SelectedBubbleGraphInput hω D' g u σ shift (closedBall q 1) K)
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ closedBall q 1, z.2 = q.2 →
      (g.symm (z,selectedBubbleWindowMap u σ shift n z)).2 ∈ range j)
    {x y : Target} (hx : x ∈ K) (hy : y ∈ K) (hxTr : (g.symm (q,x)).2 ∈ range j)
    {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 0)) (hcR : ∀ n, (c n).im = 0)
    {m : ℕ} (hmPos : 0 < m)
    (width : Fin (m+1) → ℕ → ℝ)
    (hw : ∀ i n, 0 < width i n) (hw₀ : ∀ i, Tendsto (width i) atTop (𝓝 0))
    (hRadial : ∀ i j, i < j → RadialBelow (width i) (width j))
    (Z : SignedBoundaryNeckMiddleIndex m → Finset ℂ) :
    let B := boundarySourceAffine top q
    let w := selectedBubbleWindowMap u σ shift
    (∀ i T, IsCompact T → T ⊆ HP \ (↑(Z i) : Set ℂ) →
      Tendsto (fun n ↦ ∫ z in originalNeckProbeFootprint B (shift n)
        (planeRescale (c n) (width i.1 n) '' T),
          continuationDensity D (u (σ n)).map z) atTop (𝓝 0)) →
    (∀ (i : Fin m) (ψ : ℕ → ℕ) (d : ℕ → ℝ), StrictMono ψ → (∀ n, 0 < d n) →
      Tendsto d atTop (𝓝 0) →
      Tendsto (fun n ↦ width i.castSucc (ψ n)/d n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/width i.succ (ψ n)) atTop (𝓝 0) →
      ∃ κ : ℕ → ℕ, StrictMono κ ∧
        let Q (n : ℕ) := originalNeckProbeFootprint B (shift (ψ (κ n)))
          (planeRescale (c (ψ (κ n))) (d (κ n)) '' nativeBoundaryProbeRing)
        (∀ᶠ n in atTop, Q n ⊆ Floer.closedStrip) ∧ Tendsto (fun n ↦
          ∫ q in Q n, continuationDensity D (u ((σ ∘ ψ ∘ κ) n)).map q) atTop (𝓝 0)) →
    ∀ {parent child : ℝ → Target}, MapsTo parent univ K → MapsTo child univ K →
      Tendsto parent (𝓝[>] (0:ℝ)) (𝓝 x) → Tendsto child atTop (𝓝 y) →
      ∀ {rParent rChild : ℝ}, 0 < rParent →
      (∀ t ∈ Ioo 0 rParent,Tendsto (fun n ↦ w n (B (c n+((width (Fin.last m) n*t:ℝ):ℂ))))
        atTop (𝓝 (parent t))) →
      (∀ R ≥ rChild,Tendsto (fun n ↦ w n (B (c n+((width 0 n*R:ℝ):ℂ))))
        atTop (𝓝 (child R))) →
      ∃ (τ : ℕ → ℕ), StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
        Nonempty (NativeSignedBoundaryOrderedMarkReadout B (w ∘ τ) (c ∘ τ)
          (fun i ↦ width i ∘ τ) K {v | (g.symm (q,v)).2 ∈ range j} x y Z) ∧ x = y := by
  classical
  dsimp only
  intro hVoid hCleanGap parent child hPK hCK hParent hChild rParent rChild hrParent hOut hIn
  obtain ⟨τ,hτ,hOrigin,⟨R⟩⟩ := cylindrical_selected_boundary_ordered_readout_of_zero_clean_mass
    u σ hσ shift D' g hFirst hLag hClosed top hq hK hConf hData hTrace hx hy hxTr hc hcR
    hmPos width hw hw₀ hRadial Z hVoid hPK hCK hParent hChild hrParent hOut hIn
  let Tτ := hτ.tendsto_atTop
  have hEdge (i : Fin m) : R.mark i.castSucc = R.mark i.succ := by
    have h0 : i.succ ≠ 0 := Fin.succ_ne_zero _
    have hNotLast : i.castSucc ≠ Fin.last m := by
      intro heq
      have he := congrArg Fin.val heq
      change i.val = m at he
      omega
    obtain ⟨f,hfK,hfLim,b,hb,hfRay⟩ := R.outer i.succ h0
    obtain ⟨f',hf'K,hf'Lim,a,hf'Ray⟩ := R.inner i.castSucc hNotLast
    symm
    exact cylindrical_mixed_outer_mark_of_original_clean_ring u (σ ∘ τ) (shift ∘ τ) D' g
      hFirst hHoriz hVert hLag hClosed top hq hK (fun n ↦ hConf (τ n))
      (hData.refineOriginalForPackedPlane hτ) (Tτ.eventually hTrace)
      (R.confined i.succ) (R.confined i.castSucc) (R.label i.succ h0)
      (c := c ∘ τ) (ε := width i.castSucc ∘ τ) (ρ := width i.succ ∘ τ)
      (hc.comp Tτ) (fun n ↦ hw _ (τ n)) (fun n ↦ hw _ (τ n))
      ((hw₀ _).comp Tτ) ((hw₀ _).comp Tτ)
      ((hRadial _ _ (show i.castSucc < i.succ from Fin.castSucc_lt_succ)).comp Tτ)
      (fun n ↦ hcR (τ n)) hfK hf'K hfLim hf'Lim hb hfRay hf'Ray
      (fun ψ d hψ hd hd₀ hSmall hLarge ↦ hCleanGap i (τ ∘ ψ) d (hτ.comp hψ) hd hd₀ hSmall hLarge)
  have hMarks (i : Fin (m+1)) : R.mark i = R.mark 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (hEdge i).symm.trans ih
  have hXY := hMarks (Fin.last m)
  rw [R.last,R.first] at hXY
  exact ⟨τ,hτ,hOrigin,⟨R⟩,hXY⟩

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_boundary_radial_mark_chain_of_zero_clean_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_boundary_radial_mark_chain_of_zero_clean_mass
