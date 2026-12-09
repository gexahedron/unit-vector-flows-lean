module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualSphere
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestConstruction
public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckRefinementNoRepeatLensEventual
import all JainFirst.Unconditional.ContinuationBubbles.SelectedWindowsNativeData

/-! Per-parent cylindrical interior alternative: the actual anchored
maximal packing excludes a genuine adjacent comparable terminal. -/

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

local notation "Punct" => ({0} : Set ℂ)ᶜ
local notation "en" => (cylindricalNeckEuclideanReadback (edge := edge))

/-- A smaller positive original charge inside the nonrepresented
comparable lens. It is intentionally not called a new bubble: an old
intrusion may occupy that very probe. -/
structure CylindricalSmallerInteriorResidual
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (shift : ℕ → ℝ)
    (q : R2) (c : ℕ → ℂ) (ε ρ : ℕ → ℝ) where
  κ : ℕ → ℕ
  κ_strict : StrictMono κ
  probe : ℕ → ℂ
  source : Tendsto (L ∘ probe) atTop (𝓝 q)
  d_pos : ∀ n, 0 < ‖probe n-c (κ n)‖
  d_zero : Tendsto (fun n ↦ ‖probe n-c (κ n)‖) atTop (𝓝 0)
  child_scale : Tendsto (fun n ↦ ε (κ n)/‖probe n-c (κ n)‖) atTop (𝓝 0)
  parent_scale : Tendsto (fun n ↦ ‖probe n-c (κ n)‖/ρ (κ n)) atTop (𝓝 0)
  τ : ℕ → ℕ
  τ_strict : StrictMono τ
  site : ℂ
  site_nonzero : site ≠ 0
  centre : ℕ → ℂ
  centre_nonzero : ∀ n, centre n ≠ 0
  centre_limit : Tendsto centre atTop (𝓝 site)
  width : ℕ → ℝ
  width_pos : ∀ n, 0 < width n
  width_zero : Tendsto width atTop (𝓝 0)
  cost : ℝ
  cost_pos : 0 < cost
  native_charge : ∀ n, cost ≤ ∫ z in
    ball (aff (c (κ (τ n))) ‖probe (τ n)-c (κ (τ n))‖ (centre n))
      (‖probe (τ n)-c (κ (τ n))‖ * width n),
    selectedShiftedBubbleDensity u (σ ∘ κ ∘ τ) (shift ∘ κ ∘ τ) n z

/-- True nearest-parent geometry supplies adjacency of a scale smaller
than that parent relative to every larger represented ancestor. -/
theorem cylindrical_scale_below_full_ancestral_chain
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    {u : ℕ → ContinuationStrip D lo hi i o} {δ : ℝ} {N : ℕ}
    (P : PhysicalAffinePacking u δ N) {inner parent : Fin N}
    (hPar : immediateNativeAncestor P inner parent) {r : ℕ → ℝ}
    (hBelow : Tendsto (fun n ↦ r n/P.scale parent n) atTop (𝓝 0)) :
    ∀ j z, z ∈ P.attachment j →
      Tendsto (fun n ↦ (P.center inner n-P.center j n)/(P.scale j n : ℂ)) atTop (𝓝 z) →
      Tendsto (fun n ↦ P.scale inner n/P.scale j n) atTop (𝓝 0) →
      Tendsto (fun n ↦ r n/P.scale j n) atTop (𝓝 0) := by
  intro j z hz hZ hScale
  by_cases he : j = parent
  · subst j
    exact hBelow
  have hpj : NativeScaleBelow P.scale parent j := (hPar.2 j ⟨z,hz,hZ,hScale⟩ he).choose_spec.2.2
  have hmul := hBelow.mul hpj
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [P.scale_nonzero parent,P.scale_nonzero j] with n hn hj
  field_simp

/-- The outer neck scale is the absolute signed radius of the
actual nearest parent. The original compatible pair classification
prohibits new ancestors after refinement; the same radius is therefore
bounded relative to every older represented ancestor on every strict
further selection. -/
theorem cylindrical_nearest_parent_outer_radius_bounded
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    {u : ℕ → ContinuationStrip D lo hi i o} {δ : ℝ} {N : ℕ}
    (P : PhysicalAffinePacking u δ N) {inner parent : Fin N}
    (hPar : immediateNativeAncestor P inner parent)
    {ρ : ℕ → ℝ} (hρ : ∀ n, ρ n = |P.scale parent n|) :
    ∀ {ν : ℕ → ℕ}, StrictMono ν → ∀ j z, z ∈ P.attachment j →
      Tendsto (fun n ↦ (P.center inner (ν n)-P.center j (ν n))/(P.scale j (ν n) : ℂ)) atTop (𝓝 z) →
      Tendsto (fun n ↦ P.scale inner (ν n)/P.scale j (ν n)) atTop (𝓝 0) →
      ∃ C : ℝ, ∀ᶠ n in atTop, |ρ (ν n)/P.scale j (ν n)| ≤ C := by
  intro ν hν j z hz hZ hScale
  refine ⟨1,?_⟩
  by_cases hj : j = parent
  · subst j
    filter_upwards [hν.tendsto_atTop.eventually (P.scale_nonzero parent)] with n hn
    simpa only [hρ,abs_div,abs_abs,div_self (abs_pos.mpr hn).ne'] using (le_rfl : (1:ℝ) ≤ 1)
  have hOrig := nativeAffineParent_of_strict_refine P.scale_nonzero
    (fun h ↦ P.pair inner j h) hν ⟨z,hz,hZ,hScale⟩
  have h := hPar.2 j hOrig hj
  have hRatio : Tendsto (fun n ↦ P.scale parent (ν n)/P.scale j (ν n)) atTop (𝓝 0) :=
    h.choose_spec.2.2.comp hν.tendsto_atTop
  have hAbs : Tendsto (fun n ↦ |P.scale parent (ν n)/P.scale j (ν n)|) atTop (𝓝 0) := by
    simpa only [abs_zero] using hRatio.abs
  filter_upwards [hAbs.eventually (Iio_mem_nhds zero_lt_one)] with n hn
  rw [hρ,abs_div,abs_abs,← abs_div]
  exact hn.le

/-- For the literal actual selected cylindrical parent and child, a
genuine comparable whole sphere contradicts anchored maximality.
The only unresolved alternative is the *smaller* charged probe; the
statement does not mistake this probe at an old intrusion for a
previously unrecorded terminal. -/
theorem cylindrical_anchored_interior_per_parent
    {D : ContinuationData Ω} {lower upper : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    {ι : Type} {D' : ι → ContinuationData Ω} {p : ι → R2} {lo hi K' : ι → Set Target}
    {u : ℕ → ContinuationStrip D lower upper i o}
    {δ₀ : ℝ} {N₀ N L₀ : ℕ} {P₀ : PhysicalAffinePacking u δ₀ N₀}
    {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K' P₀}
    (gap : FrozenPayloadRootGap D' p lo hi K')
    {P : PhysicalAffinePacking u gap.η N} (Q : FrozenPayloadPackingTrimmed D' p lo hi K' P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (hMax : FrozenPayloadAnchoredPackingCardMaximal Q₀ gap level a N)
    (hAnchors : FrozenPayloadPackingNativeAnchors level a R)
    (inner : Fin N) (g : Gauge)
    {c : ℕ → ℂ} {ε ρ : ℕ → ℝ}
    (hC : P.center inner = fun n ↦ (a (level (Q.root inner)) (R.select n) : ℂ) + c n)
    (hE : P.scale inner = ε)
    (hc : Tendsto c atTop (𝓝 (LInv (p (Q.root inner)))))
    (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n)
    (hε₀ : Tendsto ε atTop (𝓝 0)) (hρ₀ : Tendsto ρ atTop (𝓝 0))
    (hRatio : Tendsto (fun n ↦ ε n/ρ n) atTop (𝓝 0))
    (hParentScale : ∀ {ν : ℕ → ℕ}, StrictMono ν → ∀ j z, z ∈ P.attachment j →
      Tendsto (fun n ↦ (P.center inner (ν n)-P.center j (ν n))/(P.scale j (ν n) : ℂ)) atTop (𝓝 z) →
      Tendsto (fun n ↦ P.scale inner (ν n)/P.scale j (ν n)) atTop (𝓝 0) →
      ∃ C : ℝ, ∀ᶠ n in atTop, |ρ (ν n)/P.scale j (ν n)| ≤ C)
    {μ : ℝ} (hμ : 0 < μ) (hOpen : ∀ᶠ n in atTop, ball (c n) (μ * ρ n) ⊆ SO)
    (hK : IsCompact (K' (Q.root inner))) {x y : Target}
    (hx : x ∈ K' (Q.root inner)) (hy : y ∈ K' (Q.root inner))
    (hConf : ∀ n, MapsTo
      (selectedBubbleWindowMap u P.subsequence (a (level (Q.root inner)) ∘ R.select) n)
      Floer.closedStrip (K' (Q.root inner)))
    (hData : SelectedBubbleGraphInput hω (D' (Q.root inner)) g u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (closedBall (p (Q.root inner)) 1) (K' (Q.root inner)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (P.subsequence n)).energy ≤ B)
    {parent child : ℝ → Target} (hPK : ∀ t, parent t ∈ K' (Q.root inner))
    (hCK : ∀ T, child T ∈ K' (Q.root inner))
    (hParent : Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 x)) (hChild : Tendsto child atTop (𝓝 y))
    {rParent rChild : ℝ} (hrParent : 0 < rParent)
    (hOut : ∀ t ∈ Ioo 0 rParent, Tendsto (fun n ↦
      selectedBubbleWindowMap u P.subsequence (a (level (Q.root inner)) ∘ R.select) n
        (L (c n + (ρ n*t : ℝ)))) atTop (𝓝 (parent t)))
    (hIn : ∀ T ≥ rChild, Tendsto (fun n ↦
      selectedBubbleWindowMap u P.subsequence (a (level (Q.root inner)) ∘ R.select) n
        (L (c n + (ε n*T : ℝ)))) atTop (𝓝 (child T))) :
    x = y ∨ Nonempty (CylindricalSmallerInteriorResidual u P.subsequence
      (a (level (Q.root inner)) ∘ R.select) (p (Q.root inner)) c ε ρ) := by
  let q := p (Q.root inner)
  let shift := a (level (Q.root inner)) ∘ R.select
  rcases cylindrical_selected_interior_mark_or_bifurcation u P.subsequence shift
    (D' (Q.root inner)) g hK hConf hData hx hy hc hε hρ hε₀ hρ₀ hRatio hμ hOpen hB
      hPK hCK hParent hChild hrParent hOut hIn with
    hxy | ⟨δ,hδ,κ,z,hκ,hz,hd,hd₀,hI,hO,hAlt⟩
  · exact Or.inl hxy
  let d (n : ℕ) := ‖z n-c (κ n)‖
  rcases hAlt with ⟨δ',hδ',τ,ξ,z',r,hτ,hξ,hz',hz'₀,hr,hr₀,hMass⟩ |
      ⟨τ,Γ,S,hτ,_hΓ,hRead,hNC,hArea,_hAreaB,_h0,hInfinity,hConf',_hVal,_hJets,hDensity⟩
  · exact Or.inr ⟨⟨κ,hκ,z,hz,hd,hd₀,hI,hO,τ,hτ,ξ,hξ,z',hz',hz'₀,r,hr,hr₀,δ',hδ',hMass⟩⟩
  exfalso
  let ν := κ ∘ τ
  have hν : StrictMono ν := hκ.comp hτ
  let e := d ∘ τ
  have he (n : ℕ) : 0 < e n := hd (τ n)
  have he₀ : Tendsto e atTop (𝓝 0) := hd₀.comp hτ.tendsto_atTop
  have hInside (A : Set ℂ) (hA : IsCompact A) (_ : A ⊆ Punct) :
      ∀ᶠ n in atTop, MapsTo (aff (c (ν n)) (e n)) A SO := by
    obtain ⟨M,hM⟩ := hA.isBounded.subset_closedBall (0 : ℂ)
    let C := max M 1
    have hT := ((hO.comp hτ.tendsto_atTop).mul_const C)
    rw [zero_mul] at hT
    filter_upwards [hT.eventually (Iio_mem_nhds hμ),hν.tendsto_atTop.eventually hOpen]
      with n hn hU v hv
    apply hU
    rw [mem_ball,dist_eq_norm]
    change ‖c (ν n) + e n • v - c (ν n)‖ < μ * ρ (ν n)
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (he n)]
    have hNm : ‖v‖ ≤ C := (mem_closedBall_zero_iff.1 (hM hv)).trans (le_max_left _ _)
    refine (mul_le_mul_of_nonneg_left hNm (he n).le).trans_lt ?_
    change e n/ρ (ν n)*C < μ at hn
    rw [show e n/ρ (ν n)*C = (e n*C)/ρ (ν n) by ring] at hn
    exact (div_lt_iff₀ (hρ (ν n))).1 hn
  obtain ⟨C,hCc,hCe,hCS,_,_,_,_⟩ := cylindrical_comparable_sphere_trimmed_chart
    (u := u) (σ := P.subsequence ∘ ν) (s := shift ∘ ν) (D' := D' (Q.root inner))
    (L₀ := lo (Q.root inner)) (L₁ := hi (Q.root inner)) (F := {0})
    he (fun A hA hAS ↦ hInside A hA (by simpa only [Finset.coe_singleton] using hAS))
    S (by simpa only [Finset.coe_singleton] using hRead) hNC (hδ.trans_le hArea)
    hConf' hInfinity (by simpa only [Finset.coe_singleton,selectedShiftedBubbleDensity,ν,e,
      Function.comp_apply] using hDensity)
  let Qν := Q.refineOriginal ν hν
  let Rν := R.refineOriginal ν hν
  have hFence : NativeAffineSourceFence C.center C.scale C.domain := by
    rw [hCS]
    exact fun _ _ _ ↦ mem_univ _
  have hAnchor : NativeAffineRootAnchor (a (level (Qν.root inner)) ∘ Rν.select)
      C.center C.scale (p (Qν.root inner)) := by
    rw [hCc,hCe]
    exact native_signed_root_anchor none (a := shift ∘ ν) (hc.comp hν.tendsto_atTop) he₀
      (fun _ h ↦ by cases h)
  have hBelow : Tendsto (fun n ↦ (P.refineOriginal ν hν).scale inner n/e n) atTop (𝓝 0) := by
    change Tendsto (fun n ↦ P.scale inner (ν n)/e n) atTop (𝓝 0)
    rw [hE]
    exact hI.comp hτ.tendsto_atTop
  have hAdj : ∀ j q₁, q₁ ∈ (P.refineOriginal ν hν).attachment j →
      Tendsto (fun n ↦ ((P.refineOriginal ν hν).center inner n-(P.refineOriginal ν hν).center j n) /
        ((P.refineOriginal ν hν).scale j n : ℂ)) atTop (𝓝 q₁) →
      Tendsto (fun n ↦ (P.refineOriginal ν hν).scale inner n/(P.refineOriginal ν hν).scale j n)
        atTop (𝓝 0) →
      Tendsto (fun n ↦ e n/(P.refineOriginal ν hν).scale j n) atTop (𝓝 0) := by
    intro j q₁ hq₁ hPt hSc
    obtain ⟨M,hM⟩ := hParentScale hν j q₁ hq₁ hPt hSc
    have hD : Tendsto (fun n ↦ e n/ρ (ν n)) atTop (𝓝 0) := hO.comp hτ.tendsto_atTop
    have hAbs : Tendsto (fun n ↦ |e n/P.scale j (ν n)|) atTop (𝓝 0) := by
      refine squeeze_zero' (g := fun n ↦ |e n/ρ (ν n)| * M) (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ ?_
      · filter_upwards [hM,hν.tendsto_atTop.eventually (P.scale_nonzero j)] with n hM' hJ
        rw [show e n/P.scale j (ν n) = (e n/ρ (ν n))*(ρ (ν n)/P.scale j (ν n)) by
          field_simp [(hρ (ν n)).ne',hJ],abs_mul]
        exact mul_le_mul_of_nonneg_left hM' (abs_nonneg _)
      · simpa only [abs_zero,zero_mul] using hD.abs.mul_const M
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 hAbs
  have hOffset : Tendsto (fun n ↦ (C.center n-(P.refineOriginal ν hν).center inner n)/(e n : ℂ))
      atTop (𝓝 (0:ℂ)) := by
    rw [hCc]
    change Tendsto (fun n ↦ ((shift (ν n) : ℂ) + c (ν n)-P.center inner (ν n))/(e n : ℂ)) atTop (𝓝 0)
    rw [hC]
    simpa only [shift,Function.comp_apply,sub_self,zero_div] using (tendsto_const_nhds (x := (0 : ℂ)))
  have hScale : Tendsto (fun n ↦ C.scale n/e n) atTop (𝓝 (1:ℝ)) := by
    rw [hCe]
    exact tendsto_const_nhds.congr fun n ↦ (div_self (he n).ne').symm
  exact FrozenPayloadAnchoredPackingCardMaximal.no_adjacent_comparable_terminal gap Qν Rν hMax
    (hAnchors.refineOriginal hν) inner he hBelow hAdj (Qν.root inner) C hFence hAnchor
    one_ne_zero hOffset hScale

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_scale_below_full_ancestral_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_scale_below_full_ancestral_chain

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_anchored_interior_per_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_anchored_interior_per_parent

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_nearest_parent_outer_radius_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_nearest_parent_outer_radius_bounded
