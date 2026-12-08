module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualInterior
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableInteriorPacking
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualAnchored
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-! A genuine comparable cylindrical sphere retains exact compact original
area tests. It can only be rejected when truly new at the adjacent scale. -/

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

/-- The actual full affine sphere is stored with exact original κ,
literal shift and exact physical test areas off the finite collapsed sites.
No trimmed test is taken to account for charge at an omitted site. -/
theorem cylindrical_comparable_sphere_trimmed_chart
    {D : ContinuationData Ω} {lo hi : ChordInterval → Set Target} {i o : C(ChordInterval,Target)}
    (u : ℕ → ContinuationStrip D lo hi i o)
    (σ : ℕ → ℕ) (s : ℕ → ℝ) (D' : ContinuationData Ω)
    {q : R2} {K' L₀ L₁ : Set Target} {F : Finset ℂ}
    {c : ℕ → ℂ} {d : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hInside : ∀ A : Set ℂ, IsCompact A → A ⊆ (F : Set ℂ)ᶜ →
      ∀ᶠ n in atTop, MapsTo (aff (c n) (d n)) A SO)
    {w : ℂ → R2 × Target}
    (S : HolomorphicSphere (D'.complexStructure.freezeSmooth q))
    (hRead : ∀ z ∈ (F : Set ℂ)ᶜ, S.val (z : OnePoint ℂ) = (w z).2)
    (hNonconstant : ∃ z y, S.val z ≠ S.val y) (hPositive : 0 < S.area Ω)
    (hConf : ∀ z, S.val z ∈ K')
    (hOut : Tendsto (Prod.snd ∘ w) (cocompact ℂ) (𝓝 (S.val OnePoint.infty)))
    (hDensity : TendstoLocallyUniformlyOn
      (fun n z ↦ (d n)^2 * selectedShiftedBubbleDensity u σ s n (aff (c n) (d n) z))
        (boundaryAreaDensity Ω (Prod.snd ∘ w) univ) atTop (F : Set ℂ)ᶜ) :
    ∃ C : NativeTrimmedPayloadChart u σ D' q L₀ L₁ K',
      C.center = (fun n ↦ (s n : ℂ) + c n) ∧ C.scale = d ∧ C.domain = univ ∧
      C.exceptional = F ∧ C.map = (fun z : ℂ ↦ S.val (z : OnePoint ℂ)) ∧
      C.terminal.payload.attachmentValue = S.val OnePoint.infty ∧
      C.terminal.payload.area = S.area Ω := by
  let v := fun z : ℂ ↦ S.val (z : OnePoint ℂ)
  let b : NativeFrozenBubblePayload D' q L₀ L₁ := .sphere S hNonconstant hPositive
  have hvArea : IntegrableOn (boundaryAreaDensity Ω v univ) univ :=
    (integrable_sphere_areaDensity (form := Ω) S).integrableOn
  have hMark : Tendsto v (cocompact ℂ) (𝓝 (S.val OnePoint.infty)) := by
    refine hOut.congr' ?_
    filter_upwards [F.finite_toSet.isCompact.compl_mem_cocompact] with z hz
    exact (hRead z hz).symm
  let hTerminal : FrozenPayloadOnChart D' q L₀ L₁ K' v univ := {
    payload := b
    confined := hConf
    domain := rfl
    readback := fun _ _ ↦ rfl
    area := by simp only [b,NativeFrozenBubblePayload.area,HolomorphicSphere.area,setIntegral_univ,v]
    mark := hMark }
  have hP : IsOpen (F : Set ℂ)ᶜ := F.finite_toSet.isClosed.isOpen_compl
  have hAreaLocal (z : ℂ) (hz : z ∈ (F : Set ℂ)ᶜ) :
      boundaryAreaDensity Ω v univ z = boundaryAreaDensity Ω (Prod.snd ∘ w) univ z := by
    have hloc : v =ᶠ[𝓝 z] Prod.snd ∘ w :=
      eventually_of_mem (hP.mem_nhds hz) hRead
    let df (k : ℂ → Target) := mfderiv IC Iret k z
    have hD : df v = df (Prod.snd ∘ w) := hloc.mfderiv_eq
    rw [boundaryAreaDensity,boundaryAreaDensity,mfderivWithin_univ,mfderivWithin_univ]
    change (Ω).eval₂ (v z) (df v (1 : ℂ)) (df v Complex.I) =
      (Ω).eval₂ ((Prod.snd ∘ w) z) (df (Prod.snd ∘ w) (1 : ℂ)) (df (Prod.snd ∘ w) Complex.I)
    rw [hloc.eq_of_nhds,hD]
  have hvS : ContMDiff IC Iret 3 v := by
    have h : ContMDiff IC IC 3 (fun z : ℂ ↦ (z : OnePoint ℂ)) := by
      simpa using ((OnePoint.contMDiff_coe (𝕜 := ℂ)).restrictScalars ℝ).of_le
        (show (3 : ℕ∞ω) ≤ ω from le_top)
    exact (S.property.1.of_le (by simp)).comp h
  have hvC : ContinuousOn (boundaryAreaDensity Ω v univ) (F : Set ℂ)ᶜ :=
    (StableExtraction.continuousOn_boundaryAreaDensity Ω uniqueDiffOn_univ (hvS.of_le (by norm_num)).contMDiffOn).mono
      (subset_univ _)
  let C₀ := fun n ↦ (s n : ℂ) + c n
  have hTests : NativeTrimmedFootprintReadback u σ C₀ d v univ F := by
    intro Q hQ hQS
    have hQP : Q ⊆ (F : Set ℂ)ᶜ := fun _ hz ↦ (hQS hz).2
    have hInsideQ := hInside Q hQ hQP
    have hStrip : ∀ᶠ n in atTop, physicalBubbleFootprint (C₀ n) (d n) Q ⊆ Floer.closedStrip := by
      filter_upwards [hInsideQ] with n hn
      rintro _ ⟨q,⟨z,hz,rfl⟩,rfl⟩
      have hL : L (C₀ n + (d n : ℂ)*z) = L (aff (c n) (d n) z) + (s n,0) := by
        rw [show C₀ n + (d n : ℂ)*z = aff (c n) (d n) z + (s n : ℂ) by
          simp only [C₀,StableExtraction.planeRescale,Complex.real_smul]; abel,map_add]
        rfl
      rw [hL]
      change (L (aff (c n) (d n) z) + (s n,0)).2 ∈ Icc (0 : ℝ) 1
      rw [Prod.snd_add,add_zero]
      exact Ioo_subset_Icc_self (hn hz)
    refine ⟨hStrip,?_⟩
    have hConv := hDensity.congr_right (fun z hz ↦ (hAreaLocal z hz).symm)
    have hAEM : ∀ᶠ n in atTop,
        AEStronglyMeasurable (fun z ↦ (d n)^2 *
          selectedShiftedBubbleDensity u σ s n (aff (c n) (d n) z)) (volume.restrict Q) :=
      Eventually.of_forall fun n ↦
        (aestronglyMeasurable_const.mul
          ((selected_shifted_bubble_density_control u σ s n).1.aestronglyMeasurable.comp_quasiMeasurePreserving
            (Measure.quasiMeasurePreserving_add_smul volume (c n) (hd n).ne'))).mono_ac
            Measure.restrict_le_self.absolutelyContinuous
    refine (compact_comparable_integrals_tendsto hQ hQP hAEM hvC hConv).congr' ?_
    exact hStrip.mono fun n hn ↦
      (integral_selected_native_affineFootprint u σ s n hQ.measurableSet (c n) (hd n).ne' hn).symm
  let C : NativeTrimmedPayloadChart u σ D' q L₀ L₁ K' :=
    ⟨C₀,d,univ,F,v,.inl rfl,Eventually.of_forall fun n ↦ (hd n).ne',hvArea,hTerminal,hTests⟩
  exact ⟨C,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩


end RetainedCylinder
end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_comparable_sphere_trimmed_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_comparable_sphere_trimmed_chart
