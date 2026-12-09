module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalMixedIntermediaryBudget
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadGapNative
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryDiscFinish
import TauCeti.Analysis.Calculus.TangentCone.Basic
import all JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckComparableFill

/-! A constant comparable physical limit is the mixed neck intermediary.
Otherwise keep the genuine native frozen disc, not a direct attachment claim. -/

@[expose] public noncomputable section

open Complex ENNReal Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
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

local notation "en" => (cylindricalNeckEuclideanReadback (edge := edge))
local notation "Gauge" => ((R2 × Target) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × Target))

open StableExtraction

local notation "IC" => 𝓘(ℝ,ℂ)
local notation "HP" => boundaryHalfPlane
local notation "aff" => StableExtraction.planeRescale

/-- Filling finite collapsed coordinates changes none of the original
trimmed compact area tests; it only replaces the raw map at coordinates
that the tests already avoid. -/
theorem cylindrical_comparable_filled_trimmed_tests
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    {u : ℕ → ContinuationStrip D lo hi i o} {σ : ℕ → ℕ}
    {C : ℕ → ℂ} {r : ℕ → ℝ} {Z : Finset ℂ} {v w : ℂ → Target}
    (hEq : EqOn w v (HP \ (Z : Set ℂ))) (hRead : NativeTrimmedFootprintReadback u σ C r v HP Z) :
    NativeTrimmedFootprintReadback u σ C r w HP Z := by
  intro A hA hAS
  obtain ⟨hFoot,hArea⟩ := hRead A hA hAS
  have hI : (∫ z in A,boundaryAreaDensity Ω w HP z) =
      ∫ z in A,boundaryAreaDensity Ω v HP z := by
    apply setIntegral_congr_fun hA.measurableSet
    intro z hz
    have hp := hAS hz
    have hG : w =ᶠ[𝓝[HP] z] v := eventuallyEq_of_mem
      (inter_mem_nhdsWithin HP (Z.finite_toSet.isClosed.isOpen_compl.mem_nhds hp.2)) hEq
    have hDer := boundary_eq_deriv_of_germ (I := Iret) hG hp.1
    have h := hEq hp
    simp only [boundaryAreaDensity]
    change (Ω).eval₂ (w z) ((mfderivWithin IC Iret w HP z) (1 : ℂ))
      ((mfderivWithin IC Iret w HP z) Complex.I) = _
    rw [h,hDer]
  exact ⟨hFoot,hI.symm ▸ hArea⟩

/-- A real comparable-boundary candidate for insertion. Its two relevant
marks are those of the one frozen disc (at infinity and at the
collapsed sphere coordinate i), with no asserted equality between them. -/
structure CylindricalComparableDiscCandidate
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (shift : ℕ → ℝ)
    (D' : ContinuationData Ω) (top : Bool) (q : R2) (lo' hi' K' : Set Target)
    (c : ℕ → ℂ) (d : ℕ → ℝ) (Z : Finset ℂ) (v : ℂ → Target) (B : ℝ) where
  chart : NativeTrimmedPayloadChart u σ D' q lo' hi' K'
  physical_centre : chart.center = cylindricalComparableCentre top shift c
  physical_scale : chart.scale = cylindricalComparableScale top d
  domain : chart.domain = HP
  exceptional : chart.exceptional = Z
  agrees_off : EqOn chart.map v (HP \ (Z : Set ℂ))
  smooth_filled : ContMDiffOn IC Iret ∞ chart.map HP
  original_disc : HolomorphicDisc Iret (if top then hi' else lo') (D'.complexStructure.freezeSmooth q)
  nonconstant : original_disc.val.Nonconstant
  area_pos : 0 < original_disc.val.area Ω
  area_bound : original_disc.val.area Ω ≤ B
  cayley_read : ∀ z ∈ HP, original_disc.val ((z - Complex.I) / (z + Complex.I)) = chart.map z
  infinity_mark : chart.terminal.payload.attachmentValue = original_disc.val 1
  sphere_site_value : chart.map Complex.I = original_disc.val 0

private theorem cylindrical_comparable_transport_disc {J : SmoothAlmostComplexStructure Iret Target}
    {A B K' : Set Target} {w : ℂ → Target} (h : A = B)
    (hD : ∃ d : HolomorphicDisc Iret A J, d.val.Nonconstant ∧
      (∀ z ∈ HP, d.val ((z - Complex.I) / (z + Complex.I)) = w z) ∧
      d.val.area Ω = (∫ z in HP,boundaryAreaDensity Ω w HP z) ∧ MapsTo d.val closedDisc K') :
    ∃ d : HolomorphicDisc Iret B J, d.val.Nonconstant ∧
      (∀ z ∈ HP, d.val ((z - Complex.I) / (z + Complex.I)) = w z) ∧
      d.val.area Ω = (∫ z in HP,boundaryAreaDensity Ω w HP z) ∧ MapsTo d.val closedDisc K' := by
  subst B
  exact hD

/-- Use the exact comparable graph with finite collapsed coordinates.
A constant raw physical limit provides exactly the hypothesis of the
mixed neck attachment. A nonconstant raw limit fills to the otherwise
unchanged genuine frozen physical disc and carries a budgeted candidate
for the existing trimmed packing routine. -/
theorem cylindrical_comparable_intermediary_or_disc
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o) (σ : ℕ → ℕ) (shift : ℕ → ℝ)
    {D' : ContinuationData Ω} (g : Gauge) (top : Bool) {q : R2}
    (hq : q.2 = if top then 1 else 0)
    {c : ℕ → ℂ} {d : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 (LInv q)))
    (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    (hClear : ∀ᶠ n in atTop, d n = cylindricalSphereClearance top (c n))
    {K' lo' hi' : Set Target} (hK : IsCompact K')
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u σ shift n) Floer.closedStrip K')
    (hData : SelectedBubbleGraphInput hω D' g u σ shift (closedBall q 1) K')
    {Z : Finset ℂ} (hZ : (Z : Set ℂ) ⊆ HP) {Γ : ℂ → R2 × Target}
    (hGraph : CylindricalComparableGraph u σ shift D' g top c d Z Γ)
    (hBr : FrozenPayloadClosedBrane hω (if top then hi' else lo'))
    (hTrace : ∀ z ∉ Z, z.im = 0 → (g (Γ z)).2 ∈ (if top then hi' else lo'))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (σ n)).energy ≤ B) :
    (∃ middle ∈ K', ∀ z ∈ HP \ (Z : Set ℂ), (g (Γ z)).2 = middle) ∨
      Nonempty (CylindricalComparableDiscCandidate u σ shift D' top q lo' hi' K'
        c d Z (fun z ↦ (g (Γ z)).2) B) := by
  classical
  let v := fun z ↦ (g (Γ z)).2
  let S := HP \ (Z : Set ℂ)
  by_cases hConstant : ∃ middle ∈ K', ∀ z ∈ S, v z = middle
  · exact Or.inl hConstant
  apply Or.inr
  let J := D'.complexStructure.freezeSmooth q
  obtain ⟨hSource,hvK⟩ := cylindrical_comparable_graph_source_confined u σ shift g top hc hd hd₀
    hClear hK hConf hGraph
  have hRead := cylindrical_comparable_graph_trimmed_footprint u σ shift g top hc hd hd₀ hClear hData hGraph
  have hDiff : UniqueDiffOn ℝ S := (uniqueDiffOn_setOfPred_le_im 0).inter
    Z.finite_toSet.isClosed.isOpen_compl
  have hNear (z : ℂ) (hz : z ∈ S) : (Z : Set ℂ)ᶜ ∈ 𝓝 z :=
    Z.finite_toSet.isClosed.isOpen_compl.mem_nhds hz.2
  have hΓCR (z : ℂ) (hz : z ∈ S) :
      mfderivWithin IC Ig Γ S z Complex.I =
        SmoothAlmostComplexStructure.pullback g (continuationPhysicalGraphACS hω D')
          (Γ z) (mfderivWithin IC Ig Γ S z (1 : ℂ)) := by
    simpa only [S,Set.sdiff_eq,mfderivWithin_inter (hNear z hz)] using hGraph.equation z hz
  obtain ⟨hv,hEq⟩ := frozen_physical_equation_of_graph g hω D' hDiff.uniqueMDiffOn
    hGraph.smooth hSource hΓCR
  have hvCR (z : ℂ) (hz : z ∈ S) :
      mfderivWithin IC Iret v HP z Complex.I =
        J (v z) (mfderivWithin IC Iret v HP z (1 : ℂ)) := by
    simpa only [S,Set.sdiff_eq,mfderivWithin_inter (hNear z hz)] using hEq z hz
  have hJ : (Ω).Tames J := continuation_frozen_tame D' q
  obtain ⟨hInt,hArea⟩ := cylindrical_comparable_integrable_area_of_trimmed_tests u σ hv hJ hvCR hRead hB
  obtain ⟨Lh,hM,hBL,hLag,hClosed,hLabel⟩ := hBr
  let _ := hM
  let _ := hBL
  have hl : IsClosed (range Lh.embedding) := hClosed
  have ht (z : ℂ) (hz : z ∉ (Z : Set ℂ)) (hI : z.im = 0) : v z ∈ range Lh.embedding := by
    change v z ∈ Lh.support
    rw [hLabel]
    exact hTrace z hz hI
  have he := (embedNative).isSmoothEmbedding_toFun
  obtain ⟨w,hwEq,hw,hwK,hwL,hwCR,hwInt,hwArea⟩ := exists_fill_finite_comparable_halfPlane hΩ hJ
    hLag hl he hK Z.finite_toSet hZ hv hvK ht hvCR hInt
  have hNC : ∃ z ∈ HP, ∃ x ∈ HP, w z ≠ w x := by
    by_contra! h
    have h0 : (0 : ℂ) ∈ HP := by change 0 ≤ (0 : ℂ).im; simp
    exact hConstant ⟨w 0,hwK h0,fun z hz ↦ (hwEq hz).symm.trans (h z hz.1 0 h0)⟩
  obtain ⟨disc,hdRead,hdArea,hdNC,hdK⟩ :=
    CrossBlock.Confined.exists_holomorphicDisc_of_finite_area_halfPlane_confined
      he hK hl hω (hΩ).isClosed hJ hLag hw hwCR hwL hwInt hwK
  obtain ⟨disc',hdNC',hdRead',hdArea',hdK'⟩ := cylindrical_comparable_transport_disc hLabel
    ⟨disc,hdNC hNC,hdRead,hdArea,hdK⟩
  have hPos := CrossBlock.holomorphicDisc_area_pos disc' hJ hdNC'
  let P : NativeFrozenBubblePayload D' q lo' hi' := .disc top hq disc' hdNC' hPos
  let C : NativeTrimmedPayloadChart u σ D' q lo' hi' K' :=
    { center := cylindricalComparableCentre top shift c
      scale := cylindricalComparableScale top d
      domain := HP
      exceptional := Z
      map := w
      domain_native := Or.inr rfl
      scale_nonzero := Eventually.of_forall (fun n ↦ by
        cases top <;> simpa [cylindricalComparableScale] using (hd n).ne')
      integrable := hwInt
      terminal := ⟨P,hdK',rfl,hdRead',hdArea',boundary_bubble_tendsto_infinity_mark disc'.val hdRead'⟩
      tests := cylindrical_comparable_filled_trimmed_tests hwEq hRead }
  have hB' : disc'.val.area Ω ≤ B := by
    rw [hdArea',integral_congr_ae hwArea]
    exact hArea
  have hI : Complex.I ∈ HP := by change 0 ≤ Complex.I.im; simp
  have hSite : w Complex.I = disc'.val 0 := by
    simpa using (hdRead' Complex.I hI).symm
  exact ⟨⟨C,rfl,rfl,rfl,rfl,hwEq,hw,disc',hdNC',hPos,hB',hdRead',rfl,hSite⟩⟩

end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_comparable_filled_trimmed_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_comparable_filled_trimmed_tests

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_comparable_intermediary_or_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_comparable_intermediary_or_disc
