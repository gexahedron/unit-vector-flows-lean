module

public import JainFirst.Unconditional.MovingEndCoverage.Match
public import JainFirst.Unconditional.MovingEndCoverage.Jets
public import JainFirst.Unconditional.MovingEndInverse.Physical
public import JainFirst.Unconditional.MovingEndInverse.Symbol
public import JainFirst.Unconditional.ContinuationBreakingFrames.Restored
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingTube
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! The actual fixed-increment state derivative has a physical symbol and a
bounded displaced frame image. The only restriction is a uniform fibre-radius
shrink of the original tube and the recovered strip is not replaced. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  Unconditional.ContinuationEndJets NativeSelectedContinuationSection
  NativeCylindricalSelectedComparison NativeRelativeContinuationSection
  NativeRelativeContinuationMoving.Readout
open JainFirst.Unconditional.ContinuationBreakingFrames JainFirst.Unconditional.MovingEndCoverage
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option synthInstance.maxSize 1200
set_option maxRecDepth 4096
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 240000

local instance fixedIncrementAssemblerLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Feature" => ReferenceFeature D
local notation "Jet" => ReferenceJet D
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
local notation "Base" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "S₀" => Floer.closedStrip
local notation "Λ" => HilbertParameters
local notation "Y" => StripLp (E := Fibre) 4
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance fixedIncrementAssemblerFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance fixedIncrementAssemblerProper : ProperSpace (Point →L[ℝ] Feature) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) ∞ N₀ (CobordismFixedBoundaryAmbient (D → UnitSphere)))
  (j₁ : SmoothEmbedding I₁
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) ∞ N₁ (CobordismFixedBoundaryAmbient (D → UnitSphere)))
  (K₀ : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))) (T₀ δ : ℝ)
variable {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
    {A : StripData form} {O K : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
    (Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : HilbertParameters) (c : HilbertParameters × HilbertParameters)
local notation "Datum" T:max => translatedData Kplus Kminus bplus bminus T c


open NativeRelativeContinuationMoving
local notation "Param" => ℝ × (Λ × Λ)
local notation "familyD" => (fun p : Param ↦ translatedData Kplus Kminus bplus bminus (Prod.fst p) (Prod.snd p))
local notation "Read" B:max => endReadout W forward T₀ (EndBounds.readout B)
local notation "Pjet" => (Coefficients.parameterAmbientStructure incl fullAmbientNormalize familyD)
local notation "Fjet" => (Coefficients.parameterAmbientHamiltonian incl fullAmbientNormalize familyD)
local notation "Equation" B:max y:max => EndEquation W forward j₀ j₁ K₀ T₀ δ
  Kplus Kminus bplus bminus c B y

local instance fixedIncrementAssemblerJet : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet



set_option quotPrecheck false
local notation "readParam" B:max => (fun p : Param × (Feature × Fibre) ↦
  endPhysical W forward T₀ B (p.1.1,p.2))
local notation "pt" x:max => (((T₀+(x).2.2,c),(x).1,(x).2.1) : Param × (Jet × Fibre))
local notation "GP" B:max => (fun x : Jet × (Fibre × ℝ) ↦
  Coefficients.jointPrincipal (readParam B) endClock Pjet (pt x))
local notation "GF" B:max => (fun x : Jet × (Fibre × ℝ) ↦
  Coefficients.jointZeroth (readParam B) endClock Pjet Fjet (pt x))
local notation "backs" B:max => ((range (EndBounds.clock B) ×ˢ (EndBounds.frameSet B)) ×ˢ
  closedBall (0 : Point →L[ℝ] Feature) (EndBounds.jetBound B))
variable (B : EndBounds (D := D))

open NativeSelectedContinuationReadoutDraft Native.StripAnalysis

/-- Assemble the physical symbol and compact frame image of the original
fixed-state derivative at the supplied recovered map and actual increment. -/
theorem EndEquation.fixedIncrement_symbol_image
    (hform : form.IsNondegenerate) (hδ : 0 ≤ δ) :
    ∃ ε > (0 : ℝ), ∃ r : ℝ, ∃ hr : 0 < r, r ≤ B.radius ∧
      ∀ {P : C(Square,Target)} (E : Equation B P)
        {σ : ℝ} (x : StripW1p δ E.planes 4), ‖x‖ < ε → |σ| < ε →
        let U := relativeMovingTube W forward E.tube T₀ (T₀+σ)
        ∀ {lower upper : ChordInterval → Set Target} {input output : C(ChordInterval,Target)}
          (v : ContinuationStrip (Datum (T₀+σ)) lower upper input output),
          U.map x = v.map → ContinuationStripFullEndJets v δ →
          ∃ hrU : r ≤ U.radius,
            let S := U.shrink r hr hrU
            x ∈ E.tube.core ∧ x ∈ S.core ∧ S.map x = v.map ∧
              (∃ N : Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞ ν,
                (∀ᵐ z ∂ν, ∀ w : Fibre × Fibre × Fibre, N z w =
                  S.shiftedPairFirstJet (memberPointModel (Datum (T₀+σ)) z)
                    (S.fullBoundedValue x) z w) ∧
                fderiv ℝ (fun y ↦ E.sectionMap (y,σ)) x =
                  stripJetOperator δ E.planes 4 N) ∧
              ∃ g : FrameImage Fibre Ambient (Feature × Fibre),
                g.Represents incl S x (fun z ↦ (stripMap E.features z,S.fullBoundedValue x z)) := by
  obtain ⟨V,r,hV,hBack,hr,hrB,hDomain,hG,hL⟩ :=
    increment_coefficients W forward T₀ Kplus Kminus bplus bminus c B hform
  obtain ⟨C,hC,hVal⟩ := SpatialStripTube.exists_uniform_spatialStripTube_value_norm
    (E := Fibre) («I» := I) (M := Target) δ hδ
  let ε := min 1 (min r (r/C))
  have hε : 0 < ε := lt_min zero_lt_one (lt_min hr (div_pos hr hC))
  refine ⟨ε,hε,r,hr,hrB,?_⟩
  intro P E σ x hx hσ lower upper input output v hv hEnd
  let T := T₀+σ
  let U := relativeMovingTube W forward E.tube T₀ T
  have hrE : r ≤ E.tube.radius := hrB.trans_eq E.radius.symm
  have hrU : r ≤ U.radius := hrE
  let S := U.shrink r hr hrU
  let family := fun a : Param ↦ (relativeMovingTube W forward E.tube T₀ a.1).shrink r hr hrE
  have hσr : |σ| < r := (hσ.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hσone : σ ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp (hσ.trans_le (min_le_left _ _))
  have hT : T ∈ Ioo (T₀-1) (T₀+1) :=
    ⟨by dsimp [T]; linarith [hσone.1], by dsimp [T]; linarith [hσone.2]⟩
  have hxReg : x ∈ S.region := by
    rw [S.region_eq_fullBoundedValue_preimage]
    change S.fullBoundedValue x ∈ ball 0 r
    apply mem_ball_zero_iff.mpr
    refine (S.fullBoundedValue.le_of_opNorm_le (hVal _ S) x).trans_lt ?_
    exact (lt_div_iff₀' hC).mp ((hx.trans_le (min_le_right _ _)).trans_le (min_le_right _ _))
  have hxMap : S.map x = v.map := (U.shrink_map r hr hrU hxReg).trans hv
  let reader : Feature × Fibre → Ambient := fun p ↦ endPhysical W forward T₀ B (T,p)
  have hReader : ContDiff ℝ ∞ reader :=
    (endPhysical_smooth W forward T₀ B).comp (contDiff_const.prodMk contDiff_id)
  have hRead (z : Point) (hz : z ∈ S₀) (w : Fibre) (hw : w ∈ ball (0 : Fibre) r) :
      reader (stripMap E.features z,w) = incl (S.tube (z,w)) :=
    EndChart.physical W forward j₀ j₁ K₀ T₀ δ E.toEndChart hT hz (ball_subset_ball hrB hw)
  have hCore : x ∈ S.core := core_of_native_of_readout hδ S incl E.features E.features_smooth
    reader hReader hRead (Datum T) lower upper input output x hxReg v hxMap
  have hLift (y : StripW1p δ E.planes 4) (hy : y ∈ S.core) : y ∈ E.tube.core := by
    have hu := (U.shrink_core_iff r hr hrU (S.core_subset_region hy)).mp hy
    simpa only [U,relativeMovingTube_core] using hu
  obtain ⟨bg,hbg,hbgJet⟩ := exists_jetBackground_mem E.features E.features_smooth E.jets
  have hReal (z : Point) : bg z ∈ backs B := by
    obtain ⟨⟨q,hq⟩,hh⟩ := hbg z
    refine ⟨?_,hh⟩
    rw [← hq]
    exact EndChart.features_range W forward j₀ j₁ K₀ T₀ δ E.toEndChart q
  have hK : IsCompact (backs B) :=
    ((isCompact_range B.clock.continuous).prod B.compact).prod (isCompact_closedBall _ _)
  have hBgDom : bg ∈ boundedCompositionDomain V :=
    mem_boundedCompositionDomain_of_mem hK.isClosed hBack bg hReal
  have hClose : closure (range bg) ⊆ backs B :=
    closure_minimal (by rintro _ ⟨z,rfl⟩; exact hReal z) hK.isClosed
  have hRaw (p : Jet) (hp : p ∈ V) (w : Fibre) (hw : w ∈ ball (0 : Fibre) r) :
      ((T,c),p,w) ∈ Coefficients.jointDomain (readParam B) (ambientSphereOpen (D := D)) :=
    (increment_domain W forward T₀ B (T,c) (p,w)).mpr (hDomain ⟨hp,hw⟩)
  have hInj (p : Jet) (hp : p ∈ closure (range bg)) (w : Fibre) (hw : w ∈ ball (0:Fibre) r) :
      Injective (fiberDerivative reader (p.1,w)) := by
    have hn := (Coefficients.mem_jointDomain_iff (readParam B)
      (increment_read_smooth W forward T₀ B) (ambientSphereOpen (D := D)) (T,c) (p,w)).mp
      (hRaw p (hBack (hClose hp)) w hw)
    exact hn.1
  have hPhys : ∃ L ≥ (0 : ℝ), ∀ z ∈ S₀,
      ‖fderivWithin ℝ (incl ∘ stripMap (S.map x)) S₀ z‖ ≤ L := by
    rw [hxMap]
    exact global_firstJet_bound_of_continuationStripFullEndJets hEnd incl (incl).contMDiff
  obtain ⟨hDx,g,hg⟩ := displaced_image («incl» := incl) hCore (stripMap E.features)
    E.features_smooth bg hbgJet reader hReader hRead hInj hPhys
  let atSigma : Jet × Fibre → Jet × (Fibre × ℝ) := fun p ↦ (p.1,p.2,σ)
  have hInsert : ContDiff ℝ ∞ atSigma := contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have hInsertMaps : MapsTo atSigma (V ×ˢ ball (0 : Fibre) r)
      (V ×ˢ ball (0 : Fibre × ℝ) r) := by
    intro p hp
    refine ⟨hp.1,mem_ball_zero_iff.mpr ?_⟩
    change ‖(p.2,σ)‖ < r
    rw [Prod.norm_def]
    exact max_lt (mem_ball_zero_iff.mp hp.2) (by simpa only [Real.norm_eq_abs] using hσr)
  let G : Jet × Fibre → Fibre →L[ℝ] Fibre := (GP B) ∘ atSigma
  let L : Jet × Fibre → Fibre := (GF B) ∘ atSigma
  have hGs : ContDiffOn ℝ ∞ G (V ×ˢ ball (0:Fibre) r) := hG.comp hInsert.contDiffOn hInsertMaps
  have hLs : ContDiffOn ℝ ∞ L (V ×ˢ ball (0:Fibre) r) := hL.comp hInsert.contDiffOn hInsertMaps
  have hMatch (z : Point) (hz : z ∈ openStrip) (w : Fibre) (hw : w ∈ ball (0:Fibre) r) :
      G (bg z,w) = S.continuationPrincipalInFrame (Datum T) z w ∧
      L (bg z,w) = S.continuationZerothResidualInFrame (Datum T) z w := by
    have hZ : z ∈ S₀ := Ioo_subset_Icc_self hz
    have hCap (q : Point) (y : Target) :
        (Datum T).hamiltonian ((continuationBoundedLength (|T₀|+2) q.1,q.2),y) =
          (Datum T).hamiltonian (q,y) ∧
        (Datum T).complexStructure.tangentEndomorphism
          ((continuationBoundedLength (|T₀|+2) q.1,q.2),y) =
          (Datum T).complexStructure.tangentEndomorphism (q,y) := by
      have ht := moving_exact_local_tails Kplus Kminus bplus bminus T₀ hT c
      exact (Datum T).coefficients_at_boundedLength (P := A) (Q := A)
        (R := |T₀|+2) (by positivity)
        ⟨fun s hs ↦ ht.hamiltonian s (Or.inl hs),fun s hs ↦ ht.complexStructure s (Or.inl hs)⟩
        ⟨fun s hs ↦ ht.hamiltonian s (Or.inr hs),fun s hs ↦ ht.complexStructure s (Or.inr hs)⟩ q y
    have hinj : Injective (Coefficients.jointVertical (readParam B) ((T,c),stripMap E.features z,w)) := by
      have h := (hRaw (bg z) (hBack (hReal z)) w hw).1
      rw [hbgJet z hZ] at h
      exact h
    have hM := Coefficients.jointCoefficients_match_native (readParam B) endClock
      (increment_read_smooth W forward T₀ B) family incl fullAmbientNormalize
      isOpen_ambientSphereOpen (incl).contMDiff contMDiffOn_fullAmbientNormalize
      (fun y _ ↦ inclusion_mem_ambientSphereOpen y) fullAmbientNormalize_inclusion
      familyD (stripMap E.features) E.features_smooth (|T₀|+2) E.clock (T,c)
      hRead hCap hz hw hinj
    rw [hbgJet z hZ]
    exact hM
  let Ψ := fun y : StripW1p δ E.planes 4 ↦ E.sectionMap (y,σ)
  have hSmooth : ContDiffOn ℝ ∞ Ψ S.region :=
    E.smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun y hy ↦ ⟨by
        have hu := U.shrink_region_subset r hr hrU hy
        simpa only [U,relativeMovingTube_region] using hu,mem_univ _⟩)
  have hResidual (y : StripW1p δ E.planes 4) (hy : y ∈ S.core) :
      (Ψ y : Point → Fibre) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) • S.frame y z
        (continuationNativeResidual (Datum T) (S.map y) z) := by
    have hyReg := S.core_subset_region hy
    filter_upwards [E.residual y (hLift y hy) σ hσone,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z h hz
    rw [U.shrink_map r hr hrU hyReg,U.shrink_frame r hr hrU hyReg (Ioo_subset_Icc_self hz)]
    exact h
  obtain ⟨N,hN,hDerivative,_⟩ := current_symbol (S := S) (x := x) (Datum T) bg V hV
    hBgDom G L hGs hLs (fun z hz w hw ↦ (hMatch z hz w hw).1)
    (fun z hz w hw ↦ (hMatch z hz w hw).2) Ψ hSmooth hResidual hδ hCore hDx
  exact ⟨hrU,hLift x hCore,hCore,hxMap,⟨N,hN,hDerivative⟩,⟨g,hg⟩⟩

/--
info: 'JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndEquation.fixedIncrement_symbol_image' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndEquation.fixedIncrement_symbol_image

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
