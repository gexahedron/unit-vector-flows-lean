module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedMixedZeroBandsGeometry
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostNearestGeometry
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostInteriorRefine
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalOriginalRootMixedWideGeometry
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalMixedWideChain
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalMixedWideChain

/-! The finite bands of a packed mixed neck may contain genuine old
occupied sites. A nearest signed outer width controls every tested
smaller width's ancestor premise, so fixed-test fences can be
constructed without asserting that the entire band is empty. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction ContinuationCentralEquationPassage
  ContinuationEndWindowPassage ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000

local notation "R2" => (ℝ × ℝ)
local notation "HP" => boundaryHalfPlane
local notation "LInv" => Complex.equivRealProdCLM.symm

section General

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}


/-- On each occupied signed lens strictly above the true clearance
and in every proposed vacant gap, the original projected compact
mass tests are paid on the same clock. The projection offset is
computed from the actual clearance, not asserted zero on the floor. -/
theorem OriginalMovingRootOrderedBands.packed_mixed_wide_boundary_compact_tests_of_mass_exclusion
    {P : PhysicalAffinePacking u δ N} {inner : Fin N} {ε ρ : ℕ → ℝ}
    (B : OriginalMovingRootOrderedBands P inner ε ρ)
    (hHierarchy : (¬ ∃ j,NativeAffineParent P.center P.scale P.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P inner j ∧
        ∃ C : ℝ, ∀ᶠ n in atTop,ρ n ≤ C*|P.scale j n|)
    (top : Bool) (q : R2) (hq : q.2 = if top then 1 else 0) (a : ℕ → ℝ)
    (hε : ∀ n,0 < ε n)
    (hClear : ∀ᶠ n in atTop,ε n = cylindricalSphereClearance top (P.center inner n))
    (hSmall : Tendsto (fun n ↦ P.scale inner n/ε n) atTop (𝓝 0))
    (hMass : OriginalMovingRootBoundaryCompactMassExclusion P inner a top q) :
    let b n := compactSignedNeckCenter top q (P.center inner n-(a n:ℂ))
    (∀ i T, IsCompact T → T ⊆ HP \ (B.signed_exception top i : Set ℂ) →
      Tendsto (fun n ↦ ∫ z in originalNeckProbeFootprint (boundarySourceAffine top q) (a (B.select n))
        (planeRescale (b (B.select n)) (B.width i.1 n) '' T),
        continuationDensity D (u (P.subsequence (B.select n))).map z) atTop (𝓝 0)) ∧
    ∀ (i : Fin B.m) (τ : ℕ → ℕ) (d : ℕ → ℝ), StrictMono τ → (∀ n,0 < d n) →
      Tendsto d atTop (𝓝 0) → RadialBelow (B.width i.castSucc ∘ τ) d → RadialBelow d (B.width i.succ ∘ τ) →
      ∃ κ : ℕ → ℕ, StrictMono κ ∧
        let W n := originalNeckProbeFootprint (boundarySourceAffine top q) (a (B.select (τ (κ n))))
          (planeRescale (b (B.select (τ (κ n)))) (d (κ n)) '' nativeBoundaryProbeRing)
        (∀ᶠ n in atTop,W n ⊆ closedStrip) ∧ Tendsto (fun n ↦
          ∫ z in W n,continuationDensity D (u (P.subsequence (B.select (τ (κ n))))).map z) atTop (𝓝 0) := by
  dsimp only
  have hDrift (ν : ℕ → ℕ) (hν : StrictMono ν) (d : ℕ → ℝ)
      (hd : Tendsto (fun n ↦ ε (ν n)/d n) atTop (𝓝 0)) : Tendsto (fun n ↦
      (originalMovingRootProjectedCentre top q a (P.center inner) (ν n)-P.center inner (ν n))/(d n:ℂ))
      atTop (𝓝 0) := by
    have hh := original_moving_root_projected_centre_drift top q hq (a ∘ ν) (P.center inner ∘ ν)
      (fun n ↦ hε (ν n)) (hν.tendsto_atTop.eventually hClear) hd
    simpa only [originalMovingRootProjectedCentre,Function.comp_apply,Complex.ofReal_zero,mul_zero] using hh
  let P' := P.refineOriginal B.select B.strict
  have hHierarchy' :
      (¬ ∃ j,NativeAffineParent P'.center P'.scale P'.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P' inner j ∧
        ∃ C : ℝ, ∀ᶠ n in atTop,B.width (Fin.last B.m) n ≤ C*|P'.scale j n| := by
    rw [B.last]
    exact native_ghost_hierarchy_refineOriginal P B.strict inner hHierarchy
  have hAnc := native_ordered_ghost_ancestor_control_of_nearest_outer (P := P') inner
    B.width B.width_pos B.separated hHierarchy'
  refine ⟨?_,?_⟩
  · intro i T hT hTF
    have hR : RadialBelow (B.width 0) (B.width i.1) :=
      B.separated 0 i.1 (Fin.pos_iff_ne_zero.2 i.2.1)
    rw [B.first] at hR
    have hInner : Tendsto (fun n ↦ P.scale inner (B.select n)/B.width i.1 n) atTop (𝓝 0) := by
      have hh := (hSmall.comp B.strict.tendsto_atTop).mul hR
      rw [mul_zero] at hh
      refine hh.congr fun n ↦ ?_
      change (P.scale inner (B.select n)/ε (B.select n))*(ε (B.select n)/B.width i.1 n) =
        P.scale inner (B.select n)/B.width i.1 n
      field_simp [(hε (B.select n)).ne']
    obtain ⟨hF,hOff⟩ := wide_signed_sites_of_ordered_tests B top i
    exact (hMass B.select B.strict (B.width i.1) (B.width_pos i.1) (B.width_zero i.1) hInner
      (hAnc i)
      (hDrift B.select B.strict (B.width i.1) hR) (B.F i) (B.signed_exception top i) hF
      hOff (B.fences i) T hT hTF).2
  · intro i τ d hτ hd hD₀ hLo hHi
    obtain ⟨κ,hκ,hNative,hVacantAnc,hFence⟩ := B.packed_mixed_vacant_fences hHierarchy hSmall i hτ hd hLo hHi
    let sel := B.select ∘ τ ∘ κ
    have hSel : StrictMono sel := B.strict.comp (hτ.comp hκ)
    have hLe : ∀ᶠ n in atTop, B.width 0 n ≤ B.width i.castSucc n := by
      rcases lt_or_eq_of_le (show (0 : Fin (B.m+1)) ≤ i.castSucc from Fin.zero_le _) with h | h
      · filter_upwards [(B.separated _ _ h).eventually (Iio_mem_nhds one_pos)] with n hn
        have hh : B.width 0 n / B.width i.castSucc n < 1 := hn
        simpa only [one_mul] using ((div_lt_iff₀ (B.width_pos _ _)).1 hh).le
      · rw [h]
        exact Eventually.of_forall fun _ ↦ le_rfl
    have hFloor : RadialBelow (B.width 0 ∘ τ) d := by
      apply squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (B.width_pos 0 (τ n)).le (hd n).le) ?_ hLo
      filter_upwards [hτ.tendsto_atTop.eventually hLe] with n hn
      exact div_le_div_of_nonneg_right hn (hd n).le
    rw [B.first] at hFloor
    have hF : (({0} : Finset ℂ) : Set ℂ) ⊆ HP := by
      intro z hz
      have h : z = 0 := by simpa only [Finset.coe_singleton,mem_singleton_iff] using hz
      subst z
      change 0 ≤ (0:ℂ).im
      simp
    have hSignOff (z : ℂ) (hz : z ∈ HP \ (({0} : Finset ℂ) : Set ℂ)) :
        compactBoundaryPhysicalOffset top z ∉ ({0} : Finset ℂ) := by
      intro ht
      have hz0 : compactBoundaryPhysicalOffset top z = 0 := Finset.mem_singleton.1 ht
      have h0 : compactBoundaryPhysicalOffset top (0:ℂ) = 0 := by cases top <;> simp [compactBoundaryPhysicalOffset]
      exact hz.2 (Finset.mem_singleton.2 (compact_boundary_physical_offset_injective top (hz0.trans h0.symm)))
    refine ⟨κ,hκ,?_⟩
    exact hMass sel hSel (d ∘ κ) (fun n ↦ hd (κ n)) (hD₀.comp hκ.tendsto_atTop) hNative
      hVacantAnc
      (hDrift sel hSel (d ∘ κ) (hFloor.comp hκ.tendsto_atTop)) {0} {0} hF hSignOff
      (fun T hT hDis m ↦ hFence T hT (fun h0 ↦ Set.disjoint_left.mp hDis h0 (by simp)) m)
      nativeBoundaryProbeRing nativeBoundaryProbeRing_compact
        (by simpa only [Finset.coe_singleton] using nativeBoundaryProbeRing_off_zero)

end General

section RetainedCylinder

open Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

variable {E : Type} [Fintype E] [DecidableEq E] {edge : E}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "IR" => 𝓘(ℝ,R2)
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "Ig" => ModelWithCorners.prod IR Iret
local notation "Ω" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "hΩ" => (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD))
local notation "hω" => (hΩ).isNondegenerate
local notation "Gauge" => ((R2 × Target) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × Target))

/-- The selected wide signed leg from the clearance intermediary to
the actual outer endpoint. Literal geometric band ordering supplies
all possible smaller probe sites; occupied sites are kept, and a
vacant mismatch would have a positive clean test contradicted by
the actual selected native mass theorem. -/
theorem cylindrical_packed_mixed_wide_chain_of_native_tests
    {D : ContinuationData Ω} {lower upper : ChordInterval → Set Target}
    {i o : C(ChordInterval,Target)} {u : ℕ → ContinuationStrip D lower upper i o} {η : ℝ} {N : ℕ}
    (P : PhysicalAffinePacking u η N) (inner : Fin N) (s : ℕ → ℝ)
    (top : Bool) {q : R2} (hSide : q.2 = if top then 1 else 0)
    {d ρ : ℕ → ℝ}
    (hHierarchy : (¬ ∃ j,NativeAffineParent P.center P.scale P.attachment inner j) ∨
      ∃ j, immediateNativeAncestor P inner j ∧
        ∃ C : ℝ, ∀ᶠ n in atTop,ρ n ≤ C*|P.scale j n|)
    (hd : ∀ n,0 < d n) (hρ : ∀ n,0 < ρ n)
    (hd₀ : Tendsto d atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hClear : ∀ᶠ n in atTop,d n = cylindricalSphereClearance top (P.center inner n))
    (hSmall : Tendsto (fun n ↦ P.scale inner n/d n) atTop (𝓝 0)) (hSep : RadialBelow d ρ)
    (hc : Tendsto (fun n ↦ P.center inner n-(s n:ℂ)) atTop (𝓝 (LInv q)))
    (D' : ContinuationData Ω) (gauge : Gauge)
    (hFirst : ∀ X : R2 × Target, (gauge X).1 = X.1)
    (hHoriz : ∀ q (v : TangentSpace Ig q),
      (SmoothAlmostComplexStructure.pullback gauge (continuationPhysicalGraphACS hω D') q v).1 =
        (-v.1.2,v.1.1))
    (hVert : ∀ (q : R2 × Target) (v : TangentSpace Iret q.2), v ≠ 0 →
      0 < (Ω).eval₂ q.2 v
        (SmoothAlmostComplexStructure.pullback gauge (continuationPhysicalGraphACS hω D') q (0,v)).2)
    {Fₑ Hₑ Bₑ : Type}
    [NormedAddCommGroup Fₑ] [NormedSpace ℝ Fₑ] [FiniteDimensional ℝ Fₑ]
    [TopologicalSpace Hₑ] {Iₑ : ModelWithCorners ℝ Fₑ Hₑ} [Iₑ.Boundaryless]
    [TopologicalSpace Bₑ] [ChartedSpace Hₑ Bₑ] [IsManifold Iₑ ∞ Bₑ]
    {jₑ : Bₑ → Target} (hLag : (hω).IsLagrangianEmbedding Iₑ jₑ) (hClosed : IsClosed (range jₑ))
    {K : Set Target} (hK : IsCompact K)
    (hConf : ∀ n,MapsTo (selectedBubbleWindowMap u P.subsequence s n) Floer.closedStrip K)
    (hData : SelectedBubbleGraphInput hω D' gauge u P.subsequence s (closedBall q 1) K)
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ closedBall q 1, z.2 = q.2 →
      (gauge.symm (z,selectedBubbleWindowMap u P.subsequence s n z)).2 ∈ range jₑ)
    (hMass : OriginalMovingRootBoundaryCompactMassExclusion P inner s top q)
    {x y : Target} (hx : x ∈ K) (hy : y ∈ K) (hxTr : (gauge.symm (q,x)).2 ∈ range jₑ)
    {parent child : ℝ → Target} (hPK : MapsTo parent univ K) (hCK : MapsTo child univ K)
    (hParent : Tendsto parent (𝓝[>] (0:ℝ)) (𝓝 x)) (hChild : Tendsto child atTop (𝓝 y))
    {rParent rChild : ℝ} (hrParent : 0 < rParent)
    (hOut : ∀ t ∈ Ioo 0 rParent,Tendsto (fun n ↦ selectedBubbleWindowMap u P.subsequence s n
      (boundarySourceAffine top q (compactSignedNeckCenter top q (P.center inner n-(s n:ℂ))+
        ((ρ n*t:ℝ):ℂ)))) atTop (𝓝 (parent t)))
    (hIn : ∀ t ≥ rChild,Tendsto (fun n ↦ selectedBubbleWindowMap u P.subsequence s n
      (boundarySourceAffine top q (compactSignedNeckCenter top q (P.center inner n-(s n:ℂ))+
        ((d n*t:ℝ):ℂ)))) atTop (𝓝 (child t))) :
    ∃ sel : ℕ → ℕ,StrictMono sel ∧ StrictMono (P.subsequence ∘ sel) ∧
      Nonempty (PhysicalNeckBandChain u (P.subsequence ∘ sel) y x) := by
  obtain ⟨B⟩ := P.exists_packed_mixed_ordered_bands_of_dominating_floor
    inner hHierarchy hd hρ hd₀ hρ₀ hSmall hSep
  let c (n : ℕ) := compactSignedNeckCenter top q (P.center inner n-(s n:ℂ))
  have hc₀ : Tendsto c atTop (𝓝 0) := compactSignedNeckCenter_tendsto top hc
  have hcR (n : ℕ) : (c n).im = 0 := compactSignedNeckCenter_real top q _
  obtain ⟨hOcc,hGap⟩ := B.packed_mixed_wide_boundary_compact_tests_of_mass_exclusion
    hHierarchy top q hSide s hd hClear hSmall hMass
  have hOut' : ∀ t ∈ Ioo 0 rParent,Tendsto (fun n ↦ selectedBubbleWindowMap u (P.subsequence ∘ B.select)
      (s ∘ B.select) n (boundarySourceAffine top q
        (c (B.select n)+((B.width (Fin.last B.m) n*t:ℝ):ℂ)))) atTop (𝓝 (parent t)) := by
    rw [B.last]
    intro t ht
    exact (hOut t ht).comp B.strict.tendsto_atTop
  have hIn' : ∀ t ≥ rChild,Tendsto (fun n ↦ selectedBubbleWindowMap u (P.subsequence ∘ B.select)
      (s ∘ B.select) n (boundarySourceAffine top q
        (c (B.select n)+((B.width 0 n*t:ℝ):ℂ)))) atTop (𝓝 (child t)) := by
    rw [B.first]
    intro t ht
    exact (hIn t ht).comp B.strict.tendsto_atTop
  obtain ⟨τ,hτ,_,_,hEq⟩ := cylindrical_selected_boundary_radial_mark_chain_of_zero_clean_mass
    u (P.subsequence ∘ B.select) (P.strict.comp B.strict) (s ∘ B.select) D' gauge
    hFirst hHoriz hVert hLag hClosed top hSide hK (fun n ↦ hConf (B.select n))
    (hData.refineOriginalForPackedPlane B.strict) (B.strict.tendsto_atTop.eventually hTrace)
    hx hy hxTr (hc₀.comp B.strict.tendsto_atTop) (fun n ↦ hcR (B.select n))
    B.positive B.width B.width_pos B.width_zero B.separated (B.signed_exception top) hOcc hGap
    hPK hCK hParent hChild hrParent hOut' hIn'
  let ν := B.select ∘ τ
  have hν : StrictMono ν := B.strict.comp hτ
  obtain ⟨κ,hκ,hOriginal,hChain⟩ := wide_signed_physical_endpoints (P.strict.comp hν)
    (s ∘ ν) top hSide (c := c ∘ ν) (fun n ↦ hcR (ν n))
    (d := d ∘ ν) (ρ := ρ ∘ ν) hEq hParent hChild hrParent
    (fun t ht ↦ (hOut t ht).comp hν.tendsto_atTop)
    (fun t ht ↦ (hIn t ht).comp hν.tendsto_atTop)
  exact ⟨ν ∘ κ,hν.comp hκ,hOriginal,hChain⟩

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedBands.packed_mixed_wide_boundary_compact_tests_of_mass_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.OriginalMovingRootOrderedBands.packed_mixed_wide_boundary_compact_tests_of_mass_exclusion

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_packed_mixed_wide_chain_of_native_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_packed_mixed_wide_chain_of_native_tests

