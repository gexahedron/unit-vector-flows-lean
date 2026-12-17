module

public import JainFirst.Pairwise.TrineHeightGluingCompactNeck
public import JainFirst.Pairwise.TrineSpatialGluingTrace
public import JainFirst.Pairwise.TrineHeightStationaryPlanes
public import JainFirst.Floer.V4.PairExistence.SpatialChordSpliceTube
public import JainFirst.Floer.V4.PairExistence.SpatialChordSpliceTrace
import all JainFirst.Floer.V4.PairExistence.SpatialChordSpliceCompatibility
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.GluingSpliceComparison

/-!
# Uniform physical splice tubes for prescribed-height trine strips

The two original native component tubes produce an actual spatial tube
on the spliced moving trace domain. A single positive fibre radius works
for all sufficiently long necks. Its zero section is the original
Hamiltonian pregluing and all admissible fibre displacements retain both
original nonlinear boundary conditions.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2
open TauCeti.Floer (contDiff_pregluingCutoff pregluingCutoff pregluingCutoff_of_le_neg_one
  pregluingCutoff_of_one_le)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8900000
set_option synthInstance.maxHeartbeats 160000

local notation "Target" => TrineProduct
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Features" => TrineSpatialFeatures
local notation "PairFeatures" => (Features × Features × ℝ)
local notation "hσ" => isSymplectic_trineProductForm
local notation "Brane" b => stripLabels globalTrine globalEquators b
local notation "time" b => (ite (b = true) (1 : ℝ) 0)
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) Target Fibre ∞

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {δ : ℝ}

private theorem small_ball_mapsTo_equiv (e : Fibre ≃L[ℝ] Fibre) {a r : ℝ}
    (hr : r ≤ a/(1+‖e.toContinuousLinearMap‖)) : MapsTo e (ball 0 r) (ball 0 a) := by
  intro x hx
  rw [mem_ball_iff_norm] at hx ⊢
  simp only [sub_zero] at hx ⊢
  calc
    ‖e x‖ ≤ ‖e.toContinuousLinearMap‖*‖x‖ := e.toContinuousLinearMap.le_opNorm x
    _ ≤ (1+‖e.toContinuousLinearMap‖)*‖x‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
    _ < (1+‖e.toContinuousLinearMap‖)*(a/(1+‖e.toContinuousLinearMap‖)) :=
      mul_lt_mul_of_pos_left (hx.trans_le hr) (by positivity)
    _ = a := by field_simp

private theorem trineGluingChordSource_of_feature
    (A : StripData trineProductForm)
    {input output : HamiltonianChord A globalTrine globalEquators}
    (u : Strip A input output)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (S : SpatialStripTube I₃ (M := Target) δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))
    (hS : S.compactTube = trineSpatialCompactTube u.map T)
    (ψ : Chart) {z : Point} (hz : z ∈ Floer.closedStrip) (x : Fibre)
    (hO : (trineSpatialResidualFeatureMap u.map T z,x) ∈ trineGluingChordReadoutDomain u.map A ψ) :
    (S.undoHamiltonian A (hσ).isNondegenerate).tube (z,x) ∈ ψ.source := by
  have h := hO.2
  change trineGluingChordReadoutPoint u.map A
    (trineSpatialFeatures u.map T (stripParameter z.1,chordParameter z.2),x) ∈ ψ.source at h
  rw [trineGluingChordReadoutPoint_features] at h
  rw [S.undoHamiltonian_tube A (hσ).isNondegenerate hz x,← S.compactTube_pullback z x,hS]
  have he : (chordParameter z.2 : ℝ) = z.2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  simpa only [he] using h

private theorem trineGluingChordJacobian_mem_plane
    (A : StripData trineProductForm)
    {input output : HamiltonianChord A globalTrine globalEquators}
    (u : Strip A input output)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (ψ : Chart) (B : Bool → Submodule ℝ Fibre)
    (hFlat₀ : ψ.toOpenPartialHomeomorph.IsImage globalTrine (B false))
    (hFlat₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow A 0 1 ⁻¹' globalEquators) (B true))
    (hDim : ∀ side, Module.finrank ℝ (B side) = 3)
    (side : Bool) (s : ℝ)
    (hSource : (trineSpatialResidualFeatureMap u.map T (s,time side),0) ∈
      trineGluingChordReadoutDomain u.map A ψ)
    (hInv : (fiberDerivative (trineGluingChordReadout u.map A ψ)
      (trineSpatialResidualFeatureMap u.map T (s,time side),0)).IsInvertible) :
    ∀ y, fiberDerivative (trineGluingChordReadout u.map A ψ)
      (trineSpatialResidualFeatureMap u.map T (s,time side),0) y ∈ B side ↔
      y ∈ trineSpatialPlanes u.map T (trineSpatialStripEdges u) side s := by
  have ht : chordParameter (time side) = if side then chordFinish else chordStart := by
    cases side <;> apply projIcc_of_mem
  have hFeature : trineSpatialResidualFeatureMap u.map T (s,time side) =
      trineSpatialFeatures u.map T (trineSpatialEdge side s) := by
    change trineSpatialFeatures u.map T (stripParameter s,chordParameter (time side)) = _
    rw [ht]
    rfl
  rw [hFeature] at hSource hInv ⊢
  apply trineGluingChordReadout_derivative_mem_plane u T ψ side s (B side) ?_
    (hDim side) hSource hInv
  cases side
  · have hFlow₀ : chordFlow A 0 0 = id := funext (chordFlow_self A 0)
    simpa only [Bool.false_eq_true,ite_false,hFlow₀,preimage_id,stripLabels] using hFlat₀
  · exact hFlat₁

private theorem trineGluingCompactNeck_eq
    (A : StripData trineProductForm)
    {input middle output : HamiltonianChord A globalTrine globalEquators}
    (u : Strip A middle output) (v : Strip A input middle)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (U : StripProductTransport (trineSpatialIndexedMap v.map))
    (ψ : Chart)
    (S₀ : SpatialStripTube I₃ (M := Target) δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))
    (S₁ : SpatialStripTube I₃ (M := Target) δ (trineSpatialPlanes v.map U (trineSpatialStripEdges v)))
    (h₀ : S₀.compactTube = trineSpatialCompactTube u.map T)
    (h₁ : S₁.compactTube = trineSpatialCompactTube v.map U)
    (eL eR : Fibre ≃L[ℝ] Fibre) (ℓ : ℝ) (z : Point)
    (q : PairFeatures) (hq : q =
      (trineSpatialFeatures u.map T (stripParameter (z.1+ℓ),chordParameter z.2),
        trineSpatialFeatures v.map U (stripParameter (z.1-ℓ),chordParameter z.2),pregluingCutoff z.1))
    (hU₀ : (q.1,0) ∈ trineGluingChordReadoutDomain u.map A ψ)
    (hU₁ : (q.2.1,0) ∈ trineGluingChordReadoutDomain v.map A ψ) (x : Fibre) :
    fiberDerivative (trineGluingChordReadout u.map A ψ) (q.1,0) =
      (chordFibreJacobian A (hσ).isNondegenerate ψ S₀ S₁ ℓ z).1 ∧
    fiberDerivative (trineGluingChordReadout v.map A ψ) (q.2.1,0) =
      (chordFibreJacobian A (hσ).isNondegenerate ψ S₀ S₁ ℓ z).2 ∧
    compactChordSplice (trineGluingChordReadout u.map A ψ) (trineGluingChordReadout v.map A ψ)
      eL eR (q,x) = chordSplicedCoordinate A (hσ).isNondegenerate ψ S₀ S₁ eL eR ℓ z x := by
  let F₀ := trineGluingChordReadout u.map A ψ
  let F₁ := trineGluingChordReadout v.map A ψ
  let a := trineSpatialFeatures u.map T
  let b := trineSpatialFeatures v.map U
  let K0 := chordFibreJacobian A (hσ).isNondegenerate ψ S₀ S₁
  subst q
  have hEval₀ (y : Fibre) := trineGluingChordReadout_eq_actual u.map T A ψ (trineSpatialStripEdges u) S₀ h₀ (z+(ℓ,0)) y
  have hEval₁ (y : Fibre) := trineGluingChordReadout_eq_actual v.map U A ψ (trineSpatialStripEdges v) S₁ h₁ (z-(ℓ,0)) y
  simp only [Prod.fst_add,Prod.snd_add,add_zero] at hEval₀
  simp only [Prod.fst_sub,Prod.snd_sub,sub_zero] at hEval₁
  have hD₀ := hasFDerivAt_fiberDerivative F₀
    ((((contDiffOn_trineGluingChordReadout u.map A ψ) _ hU₀).contDiffAt
      ((isOpen_trineGluingChordReadoutDomain u.map A ψ).mem_nhds hU₀)).differentiableAt (by simp))
  have hD₁ := hasFDerivAt_fiberDerivative F₁
    ((((contDiffOn_trineGluingChordReadout v.map A ψ) _ hU₁).contDiffAt
      ((isOpen_trineGluingChordReadoutDomain v.map A ψ).mem_nhds hU₁)).differentiableAt (by simp))
  have hK₀ : fiberDerivative F₀ (a (stripParameter (z.1+ℓ),chordParameter z.2),0) = (K0 ℓ z).1 := by
    rw [← hD₀.fderiv,funext hEval₀]
    rfl
  have hK₁ : fiberDerivative F₁ (b (stripParameter (z.1-ℓ),chordParameter z.2),0) = (K0 ℓ z).2 := by
    rw [← hD₁.fderiv,funext hEval₁]
    rfl
  refine ⟨hK₀,hK₁,?_⟩
  dsimp only [F₀,F₁,a,b,K0] at hK₀ hK₁
  simp only [compactChordSplice,compactChordSpliceLeft,compactChordSpliceRight,compactChordSpliceJacobian,
    chordSplicedCoordinate,chordSplicedFibreJacobian,hK₀,hK₁,hEval₀,hEval₁,StripGluing.cutoff_neg]

/-- The two original native component tubes supply a single-radius
physical tube around every sufficiently long pregluing. All boundary
planes, nonlinear boundary values, and actual fibre Jacobians are retained. -/
theorem exists_trineHeight_actual_spliceTube
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (A : StripData trineProductForm)
    (hH : ∀ t p, A.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set Target, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          A.complexStructure.tangentEndomorphism (t,p) w = triangleProductStructure p w)
    {input middle output : HamiltonianChord A globalTrine globalEquators}
    (u : Strip A middle output) (v : Strip A input middle)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (U : StripProductTransport (trineSpatialIndexedMap v.map))
    (hCertT : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix)
    (hCertU : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap v.map) i) (U.coords i).matrix)
    (S₀ : SpatialStripTube I₃ (M := Target) δ (trineSpatialPlanes u.map T (trineSpatialStripEdges u)))
    (S₁ : SpatialStripTube I₃ (M := Target) δ (trineSpatialPlanes v.map U (trineSpatialStripEdges v)))
    (h₀ : S₀.compactTube = trineSpatialCompactTube u.map T)
    (h₁ : S₁.compactTube = trineSpatialCompactTube v.map U)
    (hδ : 0 ≤ δ) (ψ : Chart) (B : Bool → Submodule ℝ Fibre)
    (hx : middle.val chordStart ∈ ψ.source) (hzero : ψ (middle.val chordStart) = 0)
    (hFrame : partialChartFrame ψ (middle.val chordStart) hx =
      tangentSpaceCastModel I₃ (middle.val chordStart))
    (hLower : ψ.toOpenPartialHomeomorph.IsImage globalTrine (B false))
    (hUpper : ψ.toOpenPartialHomeomorph.IsImage (chordFlow A 0 1 ⁻¹' globalEquators) (B true))
    (hMap₀ : S₀.map 0 = u.map) (hMap₁ : S₁.map 0 = v.map)
    {rChart : ℝ} (hrChart : 0 < rChart) (hChart : ball (0 : Fibre) rChart ⊆ ψ.target) :
    let fL := trineGluingChordReadout u.map A ψ
    let fR := trineGluingChordReadout v.map A ψ
    let a := trineSpatialFeatures u.map T
    let b := trineSpatialFeatures v.map U
    ∃ (eL eR : Fibre ≃L[ℝ] Fibre) (r : ℝ) (W : Set PairFeatures), 0 < r ∧ IsOpen W ∧
    MapsTo eL (ball 0 r) (ball 0 S₀.radius) ∧ MapsTo eR (ball 0 r) (ball 0 S₁.radius) ∧
    ContDiffOn ℝ ∞ (compactChordSplice fL fR eL eR) (W ×ˢ ball 0 r) ∧
    ∀ᶠ ℓ : ℝ in atTop, ∃ C : SpatialStripTube I₃ (M := Target) δ
        (chordSplicedPlanes A (hσ).isNondegenerate ψ S₀ S₁ eL eR B ℓ),
      C.radius = r ∧
      C.compactTube = chordFlowSplicedCompactTube A (hσ).isNondegenerate ψ S₀ S₁ eL eR ℓ ∧
      EqOn C.tube (chordFlowSplicedTube A (hσ).isNondegenerate ψ S₀ S₁ eL eR ℓ)
        (Floer.closedStrip ×ˢ univ) ∧
      EqOn (stripMap (C.map 0)) (chordFlowChartPreglue A (hσ) u v ψ ℓ) Floer.closedStrip ∧
      (∀ z ∈ Floer.closedStrip, |z.1| ≤ ℓ/2 → ∀ x ∈ ball (0 : Fibre) r,
        let N := chordSplicedCoordinate A (hσ).isNondegenerate ψ S₀ S₁ eL eR ℓ
        let q : PairFeatures := (a (stripParameter (z.1+ℓ),chordParameter z.2),
          b (stripParameter (z.1-ℓ),chordParameter z.2),pregluingCutoff z.1)
        q ∈ W ∧ compactChordSplice fL fR eL eR (q,x) = N z x ∧
        N z x ∈ ball 0 rChart ∧ C.tube (z,x) = chordFlowChartTube A ψ (z.2,N z x) ∧
        (fderiv ℝ (N z) x).IsInvertible) ∧
      (let J := chordSplicedFibreJacobian A (hσ).isNondegenerate ψ S₀ S₁ eL eR ℓ
       ContDiffOn ℝ ∞ J ({z : Point | |z.1| ≤ ℓ/2} ∩ Floer.closedStrip) ∧
       ∀ z ∈ Floer.closedStrip, |z.1| ≤ ℓ/2 →
        let q : PairFeatures := (a (stripParameter (z.1+ℓ),chordParameter z.2),
          b (stripParameter (z.1-ℓ),chordParameter z.2),pregluingCutoff z.1)
        J z = fiberDerivative (compactChordSplice fL fR eL eR) (q,0) ∧ (J z).IsInvertible) ∧
      (∀ side : Bool, ∀ s : ℝ, |s| ≤ ℓ/2 →
        let J := chordSplicedFibreJacobian A (hσ).isNondegenerate ψ S₀ S₁ eL eR ℓ
        chordSplicedPlanes A (hσ).isNondegenerate ψ S₀ S₁ eL eR B ℓ side s =
          (B side).comap (J (s,time side)).toLinearMap) ∧
      (∀ side : Bool, ∀ s : ℝ, ∀ x ∈ ball (0 : Fibre) r,
        x ∈ chordSplicedPlanes A (hσ).isNondegenerate ψ S₀ S₁ eL eR B ℓ side s →
        C.tube ((s,time side),x) ∈ Brane side) := by
  let F₀ := trineGluingChordReadout u.map A ψ
  let F₁ := trineGluingChordReadout v.map A ψ
  let O₀ := trineGluingChordReadoutDomain u.map A ψ
  let O₁ := trineGluingChordReadoutDomain v.map A ψ
  let a := trineSpatialFeatures u.map T
  let b := trineSpatialFeatures v.map U
  have hLag := prescribedHeight_normalizedChart_complementaryLagrangians A ε hH hε hπ
    middle ψ hx hFrame hLower hUpper
  have hDim (side : Bool) : Module.finrank ℝ (B side) = 3 := by
    have hd : Module.finrank ℝ Fibre = 6 := by simp [TrineArcFibre]
    cases side
    · have h : 2 * Module.finrank ℝ (B false) = 6 := hLag.2.1.two_mul_finrank.trans hd
      omega
    · have h : 2 * Module.finrank ℝ (B true) = 6 := hLag.2.2.1.two_mul_finrank.trans hd
      omega
  obtain ⟨eL,eR,W,r₀,hW,hr₀,hDiff,hWindow,hValid⟩ :=
    exists_trineHeight_compactNeck_ball ε hε hπ A hH hRound input middle output
      u v T U hCertT hCertU ψ hx hzero hFrame S₀.radius S₁.radius rChart
      S₀.radius_pos S₁.radius_pos hrChart
  let FV := compactChordSplice F₀ F₁ eL eR
  let r := min r₀ (min (S₀.radius/(1+‖eL.toContinuousLinearMap‖))
    (S₁.radius/(1+‖eR.toContinuousLinearMap‖)))
  have hr : 0 < r := lt_min hr₀ (lt_min (div_pos S₀.radius_pos (by positivity))
    (div_pos S₁.radius_pos (by positivity)))
  have hr' : ball (0 : Fibre) r ⊆ ball 0 r₀ := ball_subset_ball (min_le_left _ _)
  have heL : MapsTo eL (ball 0 r) (ball 0 S₀.radius) :=
    small_ball_mapsTo_equiv eL ((min_le_right _ _).trans (min_le_left _ _))
  have heR : MapsTo eR (ball 0 r) (ball 0 S₁.radius) :=
    small_ball_mapsTo_equiv eR ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨eL,eR,r,W,hr,hW,heL,heR,hDiff.mono (prod_mono_right hr'),?_⟩
  filter_upwards [hWindow,eventually_ge_atTop (4 : ℝ)] with ℓ hℓ hLong
  let M : Set Point := {z | z.1 ∈ Ioo (-2 : ℝ) 2} ∩ Floer.closedStrip
  let Wide : Set Point := {z | |z.1| ≤ ℓ/2} ∩ Floer.closedStrip
  have hWide : M ⊆ Wide := by
    intro z hz
    have hZ : z.1 ∈ Ioo (-2 : ℝ) 2 := hz.1
    have hlo : -2 < z.1 := hZ.1
    have hhi : z.1 < 2 := hZ.2
    have hℓ₂ : 2 ≤ ℓ/2 := by linarith only [hLong]
    have hAbs : |z.1| ≤ ℓ/2 := abs_le.mpr
      ⟨(neg_le_neg hℓ₂).trans hlo.le,hhi.le.trans hℓ₂⟩
    exact ⟨hAbs,hz.2⟩
  let q (z : Point) : PairFeatures :=
    (trineSpatialResidualFeatureMap u.map T (z+(ℓ,0)),
      trineSpatialResidualFeatureMap v.map U (z-(ℓ,0)),pregluingCutoff z.1)
  let K := chordFibreJacobian A (hσ).isNondegenerate ψ S₀ S₁ ℓ
  let J := chordSplicedFibreJacobian A (hσ).isNondegenerate ψ S₀ S₁ eL eR ℓ
  let N := chordSplicedCoordinate A (hσ).isNondegenerate ψ S₀ S₁ eL eR ℓ
  let P := chordFlowSplicedTube A (hσ).isNondegenerate ψ S₀ S₁ eL eR ℓ
  have hShift₀ {z : Point} (hz : z ∈ Floer.closedStrip) : z+(ℓ,0) ∈ Floer.closedStrip := by
    change (z+(ℓ,0)).2 ∈ Width
    rwa [Prod.snd_add,add_zero]
  have hShift₁ {z : Point} (hz : z ∈ Floer.closedStrip) : z-(ℓ,0) ∈ Floer.closedStrip := by
    change (z-(ℓ,0)).2 ∈ Width
    rwa [Prod.snd_sub,sub_zero]
  have hq (z : Point) : q z =
      (a (stripParameter (z.1+ℓ),chordParameter z.2),
        b (stripParameter (z.1-ℓ),chordParameter z.2),pregluingCutoff z.1) := by
    simp only [q,trineSpatialResidualFeatureMap,Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub,add_zero,sub_zero]
    rfl
  have hWq (z : Point) (hz : z ∈ Wide) : q z ∈ W := by
    rw [hq]
    exact hℓ z.1 (chordParameter z.2) hz.1
  have hRead (z : Point) (hz : z ∈ Wide) (x : Fibre) :
      fiberDerivative F₀ ((q z).1,0) = (K z).1 ∧
      fiberDerivative F₁ ((q z).2.1,0) = (K z).2 ∧ FV (q z,x) = N z x := by
    have hB := (hValid _ (hWq _ hz)).1
    exact trineGluingCompactNeck_eq A u v T U ψ S₀ S₁ h₀ h₁ eL eR ℓ z _ (hq z) hB.1 hB.2.1 x
  have hqD : ContDiffOn ℝ ∞ q Floer.closedStrip :=
    ((contDiffOn_trineSpatialResidualFeatureMap u.map T u.smooth).comp
      (contDiff_id.add contDiff_const).contDiffOn (fun _ h ↦ hShift₀ h)).prodMk
      (((contDiffOn_trineSpatialResidualFeatureMap v.map U v.smooth).comp
        (contDiff_id.sub contDiff_const).contDiffOn (fun _ h ↦ hShift₁ h)).prodMk
        ((contDiff_pregluingCutoff.comp contDiff_fst).contDiffOn))
  have hpr : MapsTo (Prod.fst : Point × Fibre → Point) (M ×ˢ ball 0 r) Floer.closedStrip :=
    fun p hp ↦ hp.1.2
  have hqAt : ContDiffOn ℝ ∞ (fun p : Point × Fibre ↦ (q p.1,p.2)) (M ×ˢ ball 0 r) :=
    (hqD.comp contDiff_fst.contDiffOn hpr).prodMk contDiff_snd.contDiffOn
  have hqW : MapsTo (fun p : Point × Fibre ↦ (q p.1,p.2)) (M ×ˢ ball 0 r) (W ×ˢ ball 0 r₀) :=
    fun p hp ↦ ⟨hWq p.1 (hWide hp.1),hr' hp.2⟩
  have hNC : ContDiffOn ℝ ∞ (fun p : Point × Fibre ↦ N p.1 p.2) (M ×ˢ ball 0 r) :=
    (hDiff.comp hqAt hqW).congr (fun p hp ↦ (hRead p.1 (hWide hp.1) p.2).2.2.symm)
  have hJac (z : Point) (hz : z ∈ Wide) : compactChordSpliceJacobian F₀ F₁ eL eR (q z) = J z := by
    have hE := hRead z hz (0 : Fibre)
    have hβ : (q z).2.2 = pregluingCutoff z.1 := rfl
    change (q z).2.2 • ((fiberDerivative F₀ ((q z).1,0)).comp eL.toContinuousLinearMap) +
      (1-(q z).2.2) • ((fiberDerivative F₁ ((q z).2.1,0)).comp eR.toContinuousLinearMap) =
      pregluingCutoff z.1 • ((K z).1.comp eL.toContinuousLinearMap) +
        pregluingCutoff (-z.1) • ((K z).2.comp eR.toContinuousLinearMap)
    rw [hE.1,hE.2.1,hβ,JainFirst.StripGluing.cutoff_neg]
  have hJleft (z : Point) (hz : z.1 ≤ -1) :
      J z = (K z).1.comp eL.toContinuousLinearMap := by
    change pregluingCutoff z.1 • ((K z).1.comp eL.toContinuousLinearMap) +
      pregluingCutoff (-z.1) • ((K z).2.comp eR.toContinuousLinearMap) = _
    rw [pregluingCutoff_of_le_neg_one hz,pregluingCutoff_of_one_le (by linarith only [hz]),
      one_smul,zero_smul,add_zero]
  have hJright (z : Point) (hz : 1 ≤ z.1) :
      J z = (K z).2.comp eR.toContinuousLinearMap := by
    change pregluingCutoff z.1 • ((K z).1.comp eL.toContinuousLinearMap) +
      pregluingCutoff (-z.1) • ((K z).2.comp eR.toContinuousLinearMap) = _
    rw [pregluingCutoff_of_one_le hz,pregluingCutoff_of_le_neg_one (by linarith only [hz]),
      zero_smul,one_smul,zero_add]
  have hMid (z : Point) (hz : z ∈ Wide) (x : Fibre) (hx : x ∈ ball (0 : Fibre) r) :
    N z x ∈ ψ.target ∧ P (z,x) = chordFlowChartTube A ψ (z.2,N z x) ∧
    (fderiv ℝ (N z) x).IsInvertible := by
    have hB := (hValid _ (hWq _ hz)).1
    have hV := (hValid _ (hWq _ hz)).2.2 x (hr' hx)
    have hE := hRead z hz x
    have hJ := hJac z hz
    have hSharp₀ : (K z).1.IsInvertible := hE.1 ▸ hB.2.2.1
    have hSharp₁ : (K z).2.IsInvertible := hE.2.1 ▸ hB.2.2.2
    have hNr : N z x ∈ ball (0 : Fibre) rChart := by
      rw [← hE.2.2]
      exact hV.2.2.2.2.1
    refine ⟨hChart hNr,?_,?_⟩
    · apply chordFlowSplicedTube_eq_chart A (hσ).isNondegenerate ψ S₀ S₁ eL eR ℓ x hz.2 hSharp₀ hSharp₁
      · intro h
        apply trineGluingChordSource_of_feature A u T S₀ h₀ ψ (hShift₀ hz.2)
        have hV₀ := hV.1
        change ((q z).1,(fiberDerivative F₀ ((q z).1,0)).inverse
          (compactChordSpliceJacobian F₀ F₁ eL eR (q z) x)) ∈ O₀ at hV₀
        rw [hE.1,hJ,hJleft z h,ContinuousLinearMap.comp_apply,
          clm_inverse_apply_apply_of_isInvertible hSharp₀] at hV₀
        exact hV₀
      · intro h
        apply trineGluingChordSource_of_feature A v U S₁ h₁ ψ (hShift₁ hz.2)
        have hV₁ := hV.2.1
        change ((q z).2.1,(fiberDerivative F₁ ((q z).2.1,0)).inverse
          (compactChordSpliceJacobian F₀ F₁ eL eR (q z) x)) ∈ O₁ at hV₁
        rw [hE.2.1,hJ,hJright z h,ContinuousLinearMap.comp_apply,
          clm_inverse_apply_apply_of_isInvertible hSharp₁] at hV₁
        exact hV₁
    · have hh := hasFDerivAt_fiberDerivative FV
        ((((hDiff (q z,x) ⟨hWq _ hz,hr' hx⟩).contDiffAt
          ((hW.prod isOpen_ball).mem_nhds ⟨hWq _ hz,hr' hx⟩))).differentiableAt (by simp))
      rw [funext fun y ↦ (hRead z hz y).2.2] at hh
      rw [hh.fderiv]
      exact hV.2.2.2.2.2
  have hJread (z : Point) (hz : z ∈ Wide) : J z = fiberDerivative FV (q z,0) := by
    have hqW' : q z ∈ W := hWq z hz
    have hK := (hValid _ hqW').1
    have hD₀ : DifferentiableAt ℝ F₀ ((q z).1,0) :=
      (((contDiffOn_trineGluingChordReadout u.map A ψ) _ hK.1).contDiffAt
        ((isOpen_trineGluingChordReadoutDomain u.map A ψ).mem_nhds hK.1)).differentiableAt (by simp)
    have hD₁ : DifferentiableAt ℝ F₁ ((q z).2.1,0) :=
      (((contDiffOn_trineGluingChordReadout v.map A ψ) _ hK.2.1).contDiffAt
        ((isOpen_trineGluingChordReadoutDomain v.map A ψ).mem_nhds hK.2.1)).differentiableAt (by simp)
    have hMem : (q z,(0 : Fibre)) ∈ W ×ˢ ball 0 r₀ := ⟨hqW',mem_ball_self hr₀⟩
    have hD : DifferentiableAt ℝ FV (q z,0) :=
      ((hDiff _ hMem).contDiffAt ((hW.prod isOpen_ball).mem_nhds hMem)).differentiableAt (by simp)
    exact (hJac z hz).symm.trans
      (TrineGluing.fiberDerivative_compactChordSplice_eq_jacobian F₀ F₁ eL eR (q z) hD₀ hD₁ hD hK.2.2.1 hK.2.2.2).symm
  have hJD : ContDiffOn ℝ ∞ J Wide := by
    have hd : ContDiffOn ℝ ∞ (fiberDerivative FV) (W ×ˢ ball 0 r₀) :=
      (hDiff.fderiv_of_isOpen (hW.prod isOpen_ball) (by simp)).clm_comp
        (contDiffOn_const (c := ContinuousLinearMap.inr ℝ PairFeatures Fibre))
    exact (hd.comp ((hqD.mono inter_subset_right).prodMk contDiffOn_const)
      (fun z hz ↦ ⟨hWq z hz,mem_ball_self hr₀⟩)).congr (fun z hz ↦ hJread z hz)
  have hInj (z : Point) (hz : z ∈ M) : InjOn (N z) (ball 0 r) := by
    rw [← funext fun y ↦ (hRead z (hWide hz) y).2.2]
    exact ((hValid _ (hWq _ (hWide hz))).2.1).mono hr'
  obtain ⟨C,hCr,hCompact,hEq⟩ := exists_spatialStripTube_chordSplice
    A (hσ).isNondegenerate ψ S₀ S₁ eL eR B ℓ hδ hr heL heR hNC (fun z hz ↦ hMid z (hWide hz)) hInj
  refine ⟨C,hCr,hCompact,hEq,fun z hz ↦ ?_,?_,?_,?_,?_⟩
  · rw [← spatialTube_zero_eq C z,hEq ⟨hz,mem_univ _⟩]
    exact chordFlowSplicedTube_zero A ψ S₀ S₁ u v (hσ) eL eR ℓ hMap₀ hMap₁ hz
  · intro z hz hWideZ x hx
    have hQ := hWq z ⟨hWideZ,hz⟩
    have hE := (hRead z ⟨hWideZ,hz⟩ x).2.2
    have hV := (hValid _ hQ).2.2 x (hr' hx)
    have hMid' := hMid z ⟨hWideZ,hz⟩ x hx
    have hNr : N z x ∈ ball (0 : Fibre) rChart := by
      rw [← hE]
      exact hV.2.2.2.2.1
    rw [hq] at hQ hE
    exact ⟨hQ,hE,hNr,
      (hEq ⟨hz,mem_univ _⟩).trans hMid'.2.1,hMid'.2.2⟩
  · refine ⟨hJD,?_⟩
    intro z hz hLong
    have hWs : z ∈ Wide := ⟨hLong,hz⟩
    have hJ := hJread z hWs
    have hInv := ((hValid _ (hWq z hWs)).2.2 0 (mem_ball_self hr₀)).2.2.2.2.2
    refine ⟨?_,?_⟩
    · rw [hq] at hJ
      exact hJ
    · rw [show chordSplicedFibreJacobian A (hσ).isNondegenerate ψ S₀ S₁ eL eR ℓ z = J z from rfl,hJ]
      exact hInv
  · intro side s hs
    let z : Point := (s,time side)
    have hz : z ∈ Floer.closedStrip := by cases side <;> norm_num [z,Floer.closedStrip]
    have hK := (hValid _ (hWq z ⟨hs,hz⟩)).1
    have hE := hRead z ⟨hs,hz⟩ (0 : Fibre)
    have hLeft := trineGluingChordJacobian_mem_plane A u T ψ B hLower hUpper hDim
      side (s+ℓ) (by simpa only [q,z,Prod.mk_add_mk,add_zero] using hK.1)
      (by simpa only [q,z,Prod.mk_add_mk,add_zero] using hK.2.2.1)
    have hRight := trineGluingChordJacobian_mem_plane A v U ψ B hLower hUpper hDim
      side (s-ℓ) (by simpa only [q,z,Prod.mk_sub_mk,sub_zero] using hK.2.1)
      (by simpa only [q,z,Prod.mk_sub_mk,sub_zero] using hK.2.2.2)
    change chordSplicedPlanes A (hσ).isNondegenerate ψ S₀ S₁ eL eR B ℓ side s =
      (B side).comap (J z).toLinearMap
    ext x
    change _ ↔ J z x ∈ B side
    by_cases hl : s ≤ -1
    · rw [chordSplicedPlanes,ite_eq_left hl,Submodule.mem_comap,hJleft z hl,
        ContinuousLinearMap.comp_apply,← hE.1]
      simpa only [q,z,Prod.mk_add_mk,add_zero,ContinuousLinearMap.coe_coe,ContinuousLinearEquiv.coe_coe,LinearEquiv.coe_coe,
        ContinuousLinearEquiv.coe_toLinearEquiv,F₀]
        using (hLeft (eL x)).symm
    · by_cases hr : 1 ≤ s
      · rw [chordSplicedPlanes,ite_eq_right hl,ite_eq_left hr,Submodule.mem_comap,hJright z hr,
          ContinuousLinearMap.comp_apply,← hE.2.1]
        simpa only [q,z,Prod.mk_sub_mk,sub_zero,ContinuousLinearMap.coe_coe,ContinuousLinearEquiv.coe_coe,LinearEquiv.coe_coe,
          ContinuousLinearEquiv.coe_toLinearEquiv,F₁]
          using (hRight (eR x)).symm
      · rw [chordSplicedPlanes,ite_eq_right hl,ite_eq_right hr]
        rfl
  · intro side s x hx hPlane
    have hz : (s,time side) ∈ Floer.closedStrip := by cases side <;> norm_num [Floer.closedStrip]
    rw [hEq ⟨hz,mem_univ _⟩]
    refine chordFlowSplicedTube_mem_boundary A (hσ).isNondegenerate ψ S₀ S₁ eL eR B ℓ
      (fun side ↦ Brane side) heL heR ?_ ?_ ?_ side s x hx hPlane ?_
    · intro side s y hy _
      rw [← S₀.compactTube_pullback (s,time side) y,h₀]
      have ht : chordParameter (time side) = if side then chordFinish else chordStart := by
        cases side <;> apply projIcc_of_mem
      rw [ht]
      exact trineSpatialCompactTube_boundary u.map T (trineSpatialStripEdges u) side s y hy
    · intro side s y hy _
      rw [← S₁.compactTube_pullback (s,time side) y,h₁]
      have ht : chordParameter (time side) = if side then chordFinish else chordStart := by
        cases side <;> apply projIcc_of_mem
      rw [ht]
      exact trineSpatialCompactTube_boundary v.map U (trineSpatialStripEdges v) side s y hy
    · intro side
      cases side
      · have hFlow₀ : chordFlow A 0 0 = id := funext (chordFlow_self A 0)
        simpa only [Bool.false_eq_true,ite_false,hFlow₀,preimage_id,stripLabels] using hLower
      · exact hUpper
    · intro hlo hhi
      let z : Point := (s,time side)
      have hs₂ : s ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith only [hlo],by linarith only [hhi]⟩
      have hM : z ∈ M := ⟨hs₂,hz⟩
      have hw := hWide hM
      have hB := (hValid _ (hWq _ hw)).1
      have hV := (hValid _ (hWq _ hw)).2.2 x (hr' hx)
      have hE := hRead z hw x
      have hJ := hJac z hw
      have hSharp₀ : (K z).1.IsInvertible := hE.1 ▸ hB.2.2.1
      have hSharp₁ : (K z).2.IsInvertible := hE.2.1 ▸ hB.2.2.2
      let y₀ := (K z).1.inverse (J z x)
      let y₁ := (K z).2.inverse (J z x)
      have hCL : compactChordSpliceLeft (trineGluingChordReadout u.map A ψ)
          (trineGluingChordReadout v.map A ψ) eL eR (q z,x) =
          (trineSpatialResidualFeatureMap u.map T (z+(ℓ,0)),y₀) := by
        change ((q z).1,(fiberDerivative F₀ ((q z).1,0)).inverse
          (compactChordSpliceJacobian F₀ F₁ eL eR (q z) x)) = _
        rw [hE.1,hJ]
      have hCR : compactChordSpliceRight (trineGluingChordReadout u.map A ψ)
          (trineGluingChordReadout v.map A ψ) eL eR (q z,x) =
          (trineSpatialResidualFeatureMap v.map U (z-(ℓ,0)),y₁) := by
        change ((q z).2.1,(fiberDerivative F₁ ((q z).2.1,0)).inverse
          (compactChordSpliceJacobian F₀ F₁ eL eR (q z) x)) = _
        rw [hE.2.1,hJ]
      refine ⟨hSharp₀,hSharp₁,?_,?_,?_,?_,?_,?_,(hMid _ hw _ hx).1⟩
      · have hSource : (trineSpatialResidualFeatureMap u.map T (s+ℓ,time side),0) ∈ O₀ := by
          simpa only [q,z,Prod.mk_add_mk,add_zero] using hB.1
        have hInv : (fiberDerivative F₀ (trineSpatialResidualFeatureMap u.map T (s+ℓ,time side),0)).IsInvertible := by
          simpa only [q,z,Prod.mk_add_mk,add_zero] using hB.2.2.1
        have hPlane₀ := trineGluingChordJacobian_mem_plane A u T ψ B hLower hUpper hDim
          side (s+ℓ) hSource hInv
        rw [← hE.1]
        simpa only [q,z,Prod.mk_add_mk,add_zero] using hPlane₀
      · have hSource : (trineSpatialResidualFeatureMap v.map U (s-ℓ,time side),0) ∈ O₁ := by
          simpa only [q,z,Prod.mk_sub_mk,sub_zero] using hB.2.1
        have hInv : (fiberDerivative F₁ (trineSpatialResidualFeatureMap v.map U (s-ℓ,time side),0)).IsInvertible := by
          simpa only [q,z,Prod.mk_sub_mk,sub_zero] using hB.2.2.2
        have hPlane₁ := trineGluingChordJacobian_mem_plane A v U ψ B hLower hUpper hDim
          side (s-ℓ) hSource hInv
        rw [← hE.2.1]
        simpa only [q,z,Prod.mk_sub_mk,sub_zero] using hPlane₁
      · have h := hV.2.2.1
        rw [hCL] at h
        exact h
      · have h := hV.2.2.2.1
        rw [hCR] at h
        exact h
      · have hy := hV.1
        rw [hCL] at hy
        have hs := trineGluingChordSource_of_feature A u T S₀ h₀ ψ (hShift₀ hz) y₀ hy
        simpa only [z,Prod.mk_add_mk,add_zero] using hs
      · have hy := hV.2.1
        rw [hCR] at hy
        have hs := trineGluingChordSource_of_feature A v U S₁ h₁ ψ (hShift₁ hz) y₁ hy
        simpa only [z,Prod.mk_sub_mk,sub_zero] using hs


end JainFirst.Pairwise.TrineAmbient
