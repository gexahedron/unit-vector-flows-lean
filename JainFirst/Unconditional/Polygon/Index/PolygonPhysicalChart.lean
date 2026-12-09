module

public import JainFirst.Unconditional.Polygon.Index.PolygonCappedWinding

public import JainFirst.Unconditional.Polygon.Caps.Degree.Loop.DeepFrames
public import JainFirst.Unconditional.Polygon.Caps.Excision.GluedLoop
public import JainFirst.Floer.V4.PairExistence.FiniteSphereTransport
public import JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
public import JainFirst.Floer.V4.PairExistence.HeightFlowRotations
public import JainFirst.TorusLuneSymmetry
public import JainFirst.Analysis.CompactCompatiblePrincipalPath
public import JainFirst.Floer.ExplicitPolygonExpansion
public import JainFirst.Floer.PolygonExpandedFamily
public import JainFirst.Unconditional.Polygon.Caps.Degree.Loop.OrientedCover
import Mathlib.Topology.Piecewise
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Floer.V4.PolygonCharts.GraphPolygonSymplecticFrame
import all JainFirst.Floer.V4.PairExistence.HeightFlowRotations

/-! Rotation frames on filled discs and continuous removal of the selected
polygon end cutoff. The cutoff homotopy preserves total reality of the
literal selected boundary condition. -/

public noncomputable section

open Complex Filter Function Manifold Matrix Metric Set TauCeti WithLp
open scoped BigOperators ContDiff Manifold MatrixGroups Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

namespace JainFirst.Unconditional.Polygon.Index

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Chart
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Caps.Degree JainFirst.Unconditional.Polygon.Caps.Excision
  JainFirst.Unconditional.Polygon.Centre

section PhysicalChart

variable {E : Type} [Fintype E]

local notation "D" => Dart E
local notation "Raw" => (D → Fin 3 → ℝ)
local notation "Rot" => (D → Matrix (Fin 3) (Fin 3) ℝ)
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "V" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)

private def readAmbient : Raw →L[ℝ] Ambient :=
  ContinuousLinearMap.pi fun d ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ Fin 3 → ℝ) d)

private def rotationDirectionCLM (p : P) (R : Rot) : V →L[ℝ] Raw :=
  ContinuousLinearMap.pi fun d ↦ ((R d).mulVecLin.toContinuousLinearMap).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ Fin 3 → ℝ) d).comp
      (graphPolygonFixedRawDirection p))

private def ambientRotationCentre (p : P) (R : Rot) : Ambient :=
  readAmbient (graphPolygonRotatedCentre p R)

private def ambientRotationDirection (p : P) (R : Rot) : V →L[ℝ] Ambient :=
  readAmbient ∘L rotationDirectionCLM p R

private theorem ambientRotationCentre_eq (p : P) (R : D → SO₃) :
    ambientRotationCentre p (fun d ↦ (R d : Matrix (Fin 3) (Fin 3) ℝ)) =
      sphereProductInclusion D (TiltedTorus.productRotation R p) := by
  unfold ambientRotationCentre
  rw [graphPolygonRotatedCentre_eq]
  funext d
  unfold sphereProductInclusion
  exact toLp_ofLp _ _

private theorem ambientRotationDirection_eq (p : P) (R : D → SO₃) (v : V) :
    ambientRotationDirection p (fun d ↦ (R d : Matrix (Fin 3) (Fin 3) ℝ)) v =
      mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D) (TiltedTorus.productRotation R p)
        (graphPolygonRotationTangent p R v) := by
  funext d
  apply ofLp_injective (p := 2)
  change graphPolygonRotatedDirection p (fun d ↦ (R d : Matrix (Fin 3) (Fin 3) ℝ)) v d = _
  rw [graphPolygonRotatedDirection_eq, sphereProductInclusion_mfderiv_apply,
    dartRawTangent, sphereRawTangent]

private theorem continuous_ambientRotationDirection (p : P) : Continuous (ambientRotationDirection p) := by
  apply continuous_clm_apply.mpr
  intro v
  exact readAmbient.continuous.comp ((contDiff_graphPolygonRotatedDirection (k := ∞) p).continuous.comp
    (continuous_id.prodMk (continuous_const : Continuous fun _ : Rot ↦ v)))

private def ambientChart (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, V) P V ∞) (a : Ambient) : V := by
  exact ψ.toPartialEquiv (sphereProductNormalize D a)

private theorem contMDiffAt_ambientChart
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, V) P V ∞) (y : P) (hy : y ∈ ψ.source) :
    ContMDiffAt 𝓘(ℝ, Ambient) 𝓘(ℝ, V) ∞ (ambientChart ψ) (sphereProductInclusion D y) := by
  have h := sphereProductInclusion_mem_ambientOpen D y
  have hN := ((contMDiffOn_sphereProductNormalize D) _ h).contMDiffAt
    ((sphereProductAmbientOpen D).isOpen.mem_nhds h)
  have he := sphereProductNormalize_inclusion D y
  exact (ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds (he.symm ▸ hy))).comp _ hN

/-- The selected chart differential read in an arbitrary product rotation frame. -/
def physicalRotationChartFrame (p : P) (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, V) P V ∞) (R : Rot) : V →L[ℝ] V :=
  fderiv ℝ (ambientChart ψ) (ambientRotationCentre p R) ∘L ambientRotationDirection p R

theorem continuousAt_physicalRotationChartFrame
    (p : P) (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, V) P V ∞) (R : D → SO₃)
    (hR : TiltedTorus.productRotation R p ∈ ψ.source) :
    ContinuousAt (physicalRotationChartFrame p ψ) (fun d ↦ (R d : Matrix (Fin 3) (Fin 3) ℝ)) := by
  have h := ((contMDiffAt_ambientChart ψ _ hR).contDiffAt.fderiv_right (m := ∞) (by simp)).continuousAt
  rw [← ambientRotationCentre_eq p R] at h
  have hc : Continuous (ambientRotationCentre p) :=
    readAmbient.continuous.comp (contDiff_graphPolygonRotatedCentre (k := ∞) p).continuous
  exact (h.comp hc.continuousAt).clm_comp (continuous_ambientRotationDirection p).continuousAt

theorem physicalRotationChartFrame_apply
    (p : P) (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, V) P V ∞) (R : D → SO₃)
    (hR : TiltedTorus.productRotation R p ∈ ψ.source) (v : V) :
    physicalRotationChartFrame p ψ (fun d ↦ (R d : Matrix (Fin 3) (Fin 3) ℝ)) v =
      partialChartFrame ψ (TiltedTorus.productRotation R p) hR (graphPolygonRotationTangent p R v) := by
  let y := TiltedTorus.productRotation R p
  let a := sphereProductInclusion D y
  have ha := sphereProductInclusion_mem_ambientOpen D y
  have hN := (((contMDiffOn_sphereProductNormalize D) _ ha).contMDiffAt
    ((sphereProductAmbientOpen D).isOpen.mem_nhds ha)).mdifferentiableAt (by simp)
  have he : sphereProductNormalize D a = y := sphereProductNormalize_inclusion D y
  have hx : sphereProductNormalize D a ∈ ψ.source := by
    rw [he]
    exact hR
  have hψ := ψ.mdifferentiableAt (by simp) hx
  have hcomp := mfderiv_comp a hψ hN
  rw [mfderiv_eq_fderiv] at hcomp
  have hv := congrArg (fun A : Ambient →L[ℝ] V ↦ A
    (mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D) y (graphPolygonRotationTangent p R v))) hcomp
  change fderiv ℝ (ambientChart ψ) a _ = _ at hv
  change _ = (mfderiv Iₛ 𝓘(ℝ, V) ψ (sphereProductNormalize D a) : V →L[ℝ] V)
    ((mfderiv 𝓘(ℝ, Ambient) Iₛ (sphereProductNormalize D) a : Ambient →L[ℝ] V)
      (mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D) y (graphPolygonRotationTangent p R v))) at hv
  have hnorm := sphereProductNormalize_mfderiv_inclusion D y (graphPolygonRotationTangent p R v)
  change (mfderiv 𝓘(ℝ, Ambient) Iₛ (sphereProductNormalize D) a : Ambient →L[ℝ] V)
      (mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D) y (graphPolygonRotationTangent p R v)) =
      (graphPolygonRotationTangent p R v : V) at hnorm
  rw [hnorm] at hv
  let df (q : P) : V →L[ℝ] V := mfderiv Iₛ 𝓘(ℝ, V) ψ q
  change _ = df (sphereProductNormalize D a) _ at hv
  rw [he] at hv
  have hc : df y = (partialChartFrame ψ y hR).toContinuousLinearMap :=
    (partialChartFrame_toContinuousLinearMap ψ y hR).symm
  rw [hc] at hv
  rw [physicalRotationChartFrame, ContinuousLinearMap.comp_apply, ambientRotationCentre_eq,
    ambientRotationDirection_eq]
  change _ = (partialChartFrame ψ y hR).toContinuousLinearMap (graphPolygonRotationTangent p R v)
  exact hv

private theorem productRotation_mul (R S : D → SO₃) :
    (TiltedTorus.productRotation (fun d ↦ R d * S d) : P → P) =
      TiltedTorus.productRotation R ∘ TiltedTorus.productRotation S := by
  funext x d
  exact TorusLune.sphereRotation_mul (R d) (S d) (x d)

/-- The round complex structure is constant in any round rotation frame. -/
theorem rotationTangent_intertwines (p : P) (R : D → SO₃) (v : V) :
    graphPolygonRotationTangent p R ((potentialProductStructure D).toEndomorphism p v) =
      (potentialProductStructure D).toEndomorphism (TiltedTorus.productRotation R p)
        (graphPolygonRotationTangent p R v) := by
  rw [graphPolygonRotationTangent_apply, graphPolygonRotationTangent_apply]
  exact (SmoothAlmostComplexStructure.eq_pullback_iff (TiltedTorus.productRotation R)
    (potentialProductStructure D)).1 (TiltedTorus.pullback_productRotation_J₀ R).symm p v

/-- The relative rotation fixing a reference point, expressed in its model fibre. -/
def fixedRotationFrame (p : P) (R : Rot) : V →L[ℝ] V :=
  mfderiv 𝓘(ℝ, Ambient) Iₛ (sphereProductNormalize D) (sphereProductInclusion D p) ∘L
    ambientRotationDirection p R

@[fun_prop] theorem continuous_fixedRotationFrame (p : P) : Continuous (fixedRotationFrame p) :=
  continuous_const.clm_comp (continuous_ambientRotationDirection p)

/-- The ambient readout agrees with the literal manifold frame for a
relative rotation fixing the reference point. -/
theorem fixedRotationFrame_apply (p : P) (R : D → SO₃)
    (hR : TiltedTorus.productRotation R p = p) (a : V) :
    fixedRotationFrame p (fun d ↦ (R d : Matrix (Fin 3) (Fin 3) ℝ)) a =
      graphPolygonRotationTangent p R a := by
  let N : Ambient →L[ℝ] V :=
    mfderiv 𝓘(ℝ, Ambient) Iₛ (sphereProductNormalize D) (sphereProductInclusion D p)
  let C (q : P) : V →L[ℝ] Ambient := mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D) q
  have h : ambientRotationDirection p (fun d ↦ (R d : Matrix (Fin 3) (Fin 3) ℝ)) a =
      C (TiltedTorus.productRotation R p) (graphPolygonRotationTangent p R a) := ambientRotationDirection_eq p R a
  change N (ambientRotationDirection p (fun d ↦ (R d : Matrix (Fin 3) (Fin 3) ℝ)) a) = _
  rw [h, hR]
  exact sphereProductNormalize_mfderiv_inclusion D p _

/-- The composite geometric frame is the frame of the composed rotations. -/
theorem rotationTangent_comp (p : P) (R S : D → SO₃) (v : V) :
    mfderiv Iₛ Iₛ (TiltedTorus.productRotation R) (TiltedTorus.productRotation S p)
      (graphPolygonRotationTangent p S v) = graphPolygonRotationTangent p (fun d ↦ R d * S d) v := by
  rw [graphPolygonRotationTangent_apply, graphPolygonRotationTangent_apply, productRotation_mul,
    mfderiv_comp p
      ((TiltedTorus.productRotation R).contMDiff.mdifferentiable (by simp) _)
      ((TiltedTorus.productRotation S).contMDiff.mdifferentiable (by simp) _)]
  rfl

end PhysicalChart

section EndPath

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "Point" => (ℝ × ℝ)
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "rk" => Fintype.card Dt
local notation "J₀" => potentialProductStructure Dt
local notation "P⋆" => selectedPair G φ
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)
local notation "Kd" => FloerGeometry.polygonData (Base) n X d₀.val
local notation "Rh" => harmonicAffineEndRadii d₀.val hn

variable (M : SelectedLocalModel G φ a hn X d₀ x z u) (k : Fin (n + 1))

/-- On a closed sufficiently deep end all the actual moved points lie in
the chord chart, and its round principal field is the selected one. -/
theorem exists_closedRoundEndChart :
    ∃ c : ℝ, selectedDeepDepth M k + 1 < c ∧
      ∀ q ∈ Floer.closedStrip, c < signedStripTailLength (decide (k = 0)) q →
        let v := chordFlowRawEnd (FloerGeometry.stripDataAtEnd (Base) X k)
          (u.toFun ∘ ((Kd).endChart k).toFun)
        v q ∈ (selectedEndChart M k).source ∧ endP M k q =
          stripEndChartPrincipal J₀ (selectedEndChart M k) v q := by
  let B := FloerGeometry.stripDataAtEnd (Base) X k
  let ψ := selectedEndChart M k
  let g := selectedEndChord M k
  let e := ((Kd).endChart k)
  let U := u.toFun ∘ e.toFun
  let v := chordFlowRawEnd B U
  let A := stripEndChartPrincipal J₀ ψ v
  have hech : ((selectedGeometry G φ a).polygonData n X d₀.val).endChart k = e := by
    rw [selectedGeometry_eq, blockSeedParameterGeometry, blockSeedFamilyFloerGeometry_chart]
  have hlim0 : TendstoUniformlyOn (fun s (t : ChordInterval) ↦ U (s,t)) g.val
      (endFilter (decide (k = 0))) univ := by
    have h := u.asymptotic k
    rw [selectedEndChord_endPaths M k, hech] at h
    exact h
  have hσ := (sphereProductForm_isSymplectic Dt).isNondegenerate
  have hlim := chordFlowRawEnd_tendsto B hσ g hlim0
  have hsrc := eventually_prod_principal_iff.mp
    (hlim.eventually (ψ.open_source.mem_nhds (selectedEndChord_spec M k).1))
  have hfar : ∃ c : ℝ, ∀ q ∈ Floer.closedStrip, c < signedStripTailLength (decide (k = 0)) q →
      v q ∈ ψ.source := by
    by_cases hk : k = 0
    · simp only [hk, decide_true, endFilter, ite_true] at hsrc
      obtain ⟨l,hl⟩ := eventually_atBot.mp hsrc
      refine ⟨-l, fun q hq hdep ↦ hl q.1 ?_ q.2 hq⟩
      simp only [signedStripTailLength, hk, decide_true, ite_true] at hdep
      linarith
    · simp only [hk, decide_false, endFilter, Bool.false_eq_true, ite_false] at hsrc
      obtain ⟨l,hl⟩ := eventually_atTop.mp hsrc
      refine ⟨l, fun q hq hdep ↦ hl q.1 ?_ q.2 hq⟩
      simpa only [signedStripTailLength, hk, decide_false, Bool.false_eq_true, ite_false] using hdep.le
  obtain ⟨c₀,hc₀⟩ := hfar
  let c := max c₀ (selectedDeepDepth M k + 1) + 1
  have hc : selectedDeepDepth M k + 1 < c := by dsimp [c]; linarith [le_max_right c₀ (selectedDeepDepth M k + 1)]
  have h0 : c₀ ≤ c := by dsimp [c]; linarith [le_max_left c₀ (selectedDeepDepth M k + 1)]
  let V := {q : Point | c < signedStripTailLength (decide (k = 0)) q}
  let S := Floer.closedStrip ∩ V
  have hV : IsOpen V := isOpen_depth_gt k c
  have hSd : S ⊆ endDeep (decide (k = 0)) (selectedEndModel M k).start := by
    intro q hq
    have hd : c < signedStripTailLength (decide (k = 0)) q := hq.2
    exact endDeep_of_collar M k hq.1 (by linarith)
  have hSsrc : MapsTo v S ψ.source := fun q hq ↦ hc₀ q hq.1 (h0.trans_lt hq.2)
  have hSHalf : S ⊆ endHalfStrip (decide (k = 0)) := fun q hq ↦
    endHalfStrip_of_deep M k (hSd hq).2 (hSd hq).1
  have hu : ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel Dt) ∞ U (endHalfStrip (decide (k = 0))) :=
    u.smooth.comp e.smooth.contMDiffOn e.mapsTo_surface
  have hv : ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel Dt) ∞ v S :=
    (contMDiffOn_chordFlowRawEnd B hσ hu).mono hSHalf
  have hA : ContinuousOn A S := ((contDiffOn_partialChartStructure J₀ ψ).comp
    (ψ.contMDiffOn.comp hv hSsrc).contDiffOn (fun q hq ↦ ψ.map_source (hSsrc hq))).continuousOn
  have hSS : openStrip ∩ V ⊆ S := fun _ hq ↦ ⟨Ioo_subset_Icc_self hq.1, hq.2⟩
  have he : EqOn (endP M k) A (openStrip ∩ V) := fun q hq ↦
    endP_eq_roundChart_open M k hq.1 (hSd (hSS hq)).1
  have hE := he.of_subset_closure ((continuousOn_endP M k).mono hSd) hA hSS
    (closure_openStrip_inter hV)
  exact ⟨c,hc,fun q hq hdep ↦ ⟨hSsrc ⟨hq,hdep⟩, hE ⟨hq,hdep⟩⟩⟩

local notation "P" => (Dt → UnitSphere)
local notation "Iₛ" => sphereProductModel Dt
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "XL" i:max => Fin.cases (X 0) (fun j ↦ X (Fin.castSucc j)) i
local notation "XU" i:max => Fin.cases (X (Fin.last n)) (fun j ↦ X (Fin.succ j)) i
local notation "B" => FloerGeometry.stripDataAtEnd (Base) X k
local notation "ψε" => selectedEndChart M k
set_option quotPrecheck false in
local notation "hσ" => (sphereProductForm_isSymplectic Dt).isNondegenerate
set_option quotPrecheck false in
local notation "endParam" => ((Kd).endChart k).toFun
set_option quotPrecheck false in
local notation "qflux" q:max => chordFlow B (Prod.snd (q : Point)) 0 (u.toFun (endParam q))

/-- The selected reverse flow at an end is the actual height rotation. -/
theorem selectedEnd_reverseFlow_eq_rotation (t : ℝ) :
    chordFlow B t 0 = TiltedTorus.productRotation
      (fun d ↦ sphereHeightRotation (roundGraphHeightAxes G φ (XL k) (XU k) d) (-t)) := by
  let H := roundGraphHeightPairData G φ (XL k) (XU k)
  have hh : (B).hamiltonian = H.hamiltonian := selectedStripDataAtEnd_hamiltonian (G := G) (φ := φ) X k
  calc
    _ = chordFlow H t 0 := funext (chordFlow_congr_hamiltonian' B H hh t 0)
    _ = _ := by
      rw [chordFlow_eq_productRotation_of_height H _ (roundGraphHeightPairData_vectorField G φ _ _), zero_sub]

/-- Along the selected end the source frame is the literal differential of
the rotated tube, the reverse flow, and the chord chart in that order. -/
theorem selectedEnd_C_eq_physical {q : Point}
    (hq : q ∈ endDeep (decide (k = 0)) (selectedEndModel M k).start)
    (hψ : qflux q ∈ (ψε).source) (v : Fibre) :
    (selectedEndModel M k).C q v =
      mfderiv Iₛ 𝓘(ℝ, Fibre) (ψε) (qflux q)
        (mfderiv Iₛ Iₛ (chordFlow B q.2 0) (u.toFun (endParam q))
          (graphPolygonRotationTangent (u.toFun 0) (M.A.transport.rotation (endParam q)) v)) := by
  let endParamRH := StripLikeEnd.toFun ((Rh).chart k)
  let T := M.A.tube G φ (FloerGeometry.sideLabels X)
  have hHalf := endHalfStrip_of_deep M k hq.2 hq.1
  have hE : endParamRH q = endParam q := ((selectedEndModel M k).end_eq hHalf).symm
  have hw : endParam q ∈ d₀.val.surface := endChart_mem_surface k hHalf
  have hy : T (endParamRH q, 0) = u.toFun (endParam q) := by
    rw [hE]
    exact M.A.tube_zero G φ (FloerGeometry.sideLabels X) hw
  have hSrc : chordFlow B q.2 0 (T (endParamRH q, 0)) ∈ (ψε).source := by
    rwa [hy]
  have h₁ : MDifferentiableAt 𝓘(ℝ, Fibre) Iₛ (fun a ↦ T (endParamRH q, a)) 0 :=
    (M.A.contMDiff_tube_fibre G φ (FloerGeometry.sideLabels X) (endParamRH q)).mdifferentiableAt (by simp)
  have hder := chartFibreFDeriv_polygonEndChartTube B hσ (ψε) endParamRH T q 0 h₁ hSrc
  obtain ⟨r,C,hr,_,_,U,hU,_⟩ := M.A.exists_tube_radius G φ (FloerGeometry.sideLabels X)
  have hr0 : (0 : Fibre) ∈ ball 0 r := mem_ball_self hr
  have hT := M.A.verticalZero_eq_rotationTangent G φ (FloerGeometry.sideLabels X) (endParamRH q) v
    (U (endParamRH q) 0 hr0) (hU (endParamRH q) 0 hr0)
  rw [selectedEndModel_C_eq M k]
  change JainFirst.Analysis.chartFibreFDeriv (polygonEndChartTube B (ψε) endParamRH T) q 0 v = _
  have hd := DFunLike.congr_fun hder v
  let df (x : P) : Fibre →L[ℝ] Fibre := mfderiv Iₛ 𝓘(ℝ, Fibre) (ψε) x
  let dΦ (x : P) : Fibre →L[ℝ] Fibre := mfderiv Iₛ Iₛ (chordFlow B q.2 0) x
  let y := chordFlow B q.2 0 (T (endParamRH q, 0))
  let w : Fibre := (mfderiv 𝓘(ℝ, Fibre) Iₛ (fun a ↦ T (endParamRH q, a)) 0) v
  let F := chordFlowTangentTransport B hσ y q.2
  change _ = (partialChartFrame (ψε) y hSrc).toContinuousLinearMap (F.symm w) at hd
  have hdf : ((partialChartFrame (ψε) y hSrc).toContinuousLinearMap : Fibre →L[ℝ] Fibre) = df y :=
    partialChartFrame_toContinuousLinearMap (ψε) y hSrc
  have hf := chordFlowTangentTransport_symm_apply B hσ y q.2 w
  change (F.symm w : Fibre) = dΦ (chordFlow B 0 q.2 y) w at hf
  have hrec : chordFlow B 0 q.2 y = T (endParamRH q, 0) := by
    unfold y
    rw [chordFlow_trans B hσ, chordFlow_self]
  rw [hrec] at hf
  have hw' : (w : Fibre) = graphPolygonRotationTangent (u.toFun 0) (M.A.transport.rotation (endParam q)) v := by
    change (mfderiv 𝓘(ℝ, Fibre) Iₛ (fun a ↦ T (endParamRH q, a)) 0) v = _
    rw [← hU (endParamRH q) 0 hr0]
    change ((U (endParamRH q) 0 hr0) v : Fibre) = _
    exact hT.trans (congrArg (fun z : ℂ ↦
      (graphPolygonRotationTangent (u.toFun 0) (M.A.transport.rotation z) v : Fibre)) hE)
  have hy' : y = qflux q := congrArg (chordFlow B q.2 0) hy
  have hd' : JainFirst.Analysis.chartFibreFDeriv (polygonEndChartTube B (ψε) endParamRH T) q 0 v =
      df y (F.symm w : Fibre) := hd.trans (congrArg (fun A : Fibre →L[ℝ] Fibre ↦ A (F.symm w)) hdf)
  change _ = df (qflux q) (dΦ (u.toFun (endParam q))
    (graphPolygonRotationTangent (u.toFun 0) (M.A.transport.rotation (endParam q)) v))
  calc
    _ = df y (F.symm w : Fibre) := hd'
    _ = df y (dΦ (T (endParamRH q, 0)) w) := congrArg (df y) hf
    _ = _ := by rw [hw', hy, hy']

/-- Pointwise comparison with the rotation readout that is continuous at the filled chord. -/
theorem selectedEnd_C_eq_rotationChartFrame {q : Point}
    (hq : q ∈ endDeep (decide (k = 0)) (selectedEndModel M k).start)
    (hψ : qflux q ∈ (ψε).source) (v : Fibre) :
    let R := M.A.transport.rotation (endParam q)
    let H := fun d ↦ sphereHeightRotation (roundGraphHeightAxes G φ (XL k) (XU k) d) (-q.2)
    (selectedEndModel M k).C q v = physicalRotationChartFrame (u.toFun 0) (ψε)
      (fun d ↦ ((H d * R d : SO₃) : Matrix (Fin 3) (Fin 3) ℝ)) v := by
  let R := M.A.transport.rotation (endParam q)
  let H := fun d ↦ sphereHeightRotation (roundGraphHeightAxes G φ (XL k) (XU k) d) (-q.2)
  have hw : endParam q ∈ d₀.val.surface := endChart_mem_surface_of_deep M k hq
  have hp := M.A.transport.rotation_base_eq (endParam q) hw
  have hh : TiltedTorus.productRotation (fun d ↦ H d * R d) (u.toFun 0) = qflux q := by
    rw [productRotation_mul, Function.comp_apply, hp, selectedEnd_reverseFlow_eq_rotation]
  have hsrc : TiltedTorus.productRotation (fun d ↦ H d * R d) (u.toFun 0) ∈ (ψε).source := hh.symm ▸ hψ
  change (selectedEndModel M k).C q v =
    physicalRotationChartFrame (u.toFun 0) (ψε) (fun d ↦ ((H d * R d : SO₃) : Matrix (Fin 3) (Fin 3) ℝ)) v
  rw [selectedEnd_C_eq_physical M k hq hψ, physicalRotationChartFrame_apply _ _ _ hsrc]
  let df (x : P) : Fibre →L[ℝ] Fibre := mfderiv Iₛ 𝓘(ℝ, Fibre) (ψε) x
  let dFlow (f : P → P) (x : P) : Fibre →L[ℝ] Fibre := mfderiv Iₛ Iₛ f x
  let y := TiltedTorus.productRotation (fun d ↦ H d * R d) (u.toFun 0)
  have hdf : ((partialChartFrame (ψε) y hsrc).toContinuousLinearMap : Fibre →L[ℝ] Fibre) = df y :=
    partialChartFrame_toContinuousLinearMap (ψε) y hsrc
  change df (qflux q) (dFlow (chordFlow B q.2 0) (u.toFun (endParam q))
    (graphPolygonRotationTangent (u.toFun 0) R v)) =
    (partialChartFrame (ψε) y hsrc).toContinuousLinearMap
      (graphPolygonRotationTangent (u.toFun 0) (fun d ↦ H d * R d) v)
  rw [hdf, show y = qflux q from hh]
  apply congrArg (df (qflux q))
  have he := rotationTangent_comp (u.toFun 0) H R v
  change dFlow (TiltedTorus.productRotation H) (TiltedTorus.productRotation R (u.toFun 0))
    (graphPolygonRotationTangent (u.toFun 0) R v) = _ at he
  have hRot : (TiltedTorus.productRotation H : P → P) = chordFlow B q.2 0 :=
    (selectedEnd_reverseFlow_eq_rotation (G := G) (φ := φ) (X := X) k q.2).symm
  rw [hRot, show TiltedTorus.productRotation R (u.toFun 0) = u.toFun (endParam q) from hp] at he
  exact he

/-- The selected body structure is literally the round structure in the
original rotating model on all sufficiently deep ends. -/
theorem selectedBodyJ_eq_round_on_deep
    {q : Point} (hq : q ∈ endDeep (decide (k = 0)) (selectedEndModel M k).start)
    (hψ : qflux q ∈ (ψε).source)
    (hP : endP M k q = (J₀).chartPushforward (ψε).toOpenPartialHomeomorph ((ψε) (qflux q))) :
    ∀ v : Fibre, selectedBodyJ M (endParam q) v = (J₀).toEndomorphism (u.toFun 0) v := by
  let p := u.toFun 0
  let R := M.A.transport.rotation (endParam q)
  let H := fun d ↦ sphereHeightRotation (roundGraphHeightAxes G φ (XL k) (XU k) d) (-q.2)
  have hw : endParam q ∈ d₀.val.surface := endChart_mem_surface_of_deep M k hq
  have hp := M.A.transport.rotation_base_eq (endParam q) hw
  have hh : TiltedTorus.productRotation (fun d ↦ H d * R d) p = qflux q := by
    rw [productRotation_mul, Function.comp_apply, hp, selectedEnd_reverseFlow_eq_rotation]
  have hsrc : TiltedTorus.productRotation (fun d ↦ H d * R d) p ∈ (ψε).source := hh.symm ▸ hψ
  let y := TiltedTorus.productRotation (fun d ↦ H d * R d) p
  let F := partialChartFrame (ψε) y hsrc
  let r := graphPolygonRotationTangent p (fun d ↦ H d * R d)
  have hC (v : Fibre) : (selectedEndModel M k).C q v = F (r v) := by
    exact (selectedEnd_C_eq_rotationChartFrame M k hq hψ v).trans
      (physicalRotationChartFrame_apply p (ψε) _ hsrc v)
  have hPy : endP M k q = (J₀).chartPushforward (ψε).toOpenPartialHomeomorph ((ψε) y) := by
    rw [show y = qflux q from hh]
    exact hP
  intro v
  apply selectedEnd_C_injective M k hq
  rw [← endP_conj M k hq, ((selectedEndModel M k).C_inv q hq _).2, hPy, hC v,
    hC ((J₀).toEndomorphism p v)]
  change (J₀).chartPushforward (ψε).toOpenPartialHomeomorph ((ψε) y) (F (r v)) =
    F (graphPolygonRotationTangent p (fun d ↦ H d * R d) ((J₀).toEndomorphism p v))
  rw [rotationTangent_intertwines]
  exact (partialChartFrame_structure (J₀) (ψε) hsrc (r v)).symm

end EndPath
end JainFirst.Unconditional.Polygon.Index

#print axioms JainFirst.Unconditional.Polygon.Index.exists_closedRoundEndChart
#print axioms JainFirst.Unconditional.Polygon.Index.continuousAt_physicalRotationChartFrame
#print axioms JainFirst.Unconditional.Polygon.Index.selectedEnd_C_eq_rotationChartFrame
#print axioms JainFirst.Unconditional.Polygon.Index.selectedBodyJ_eq_round_on_deep
