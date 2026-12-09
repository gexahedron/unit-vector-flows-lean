module

public import JainFirst.Unconditional.Polygon.Index.ReferenceChordCaps
public import JainFirst.Floer.V4.PairExistence.RoundGraphHeightC1
public import JainFirst.Unconditional.Polygon.Index.AmbientMaslov
public import JainFirst.Floer.PolygonCapExtension
import all JainFirst.Floer.V4.PairExistence.RoundGraphHeightChordDegree
import all JainFirst.Floer.V4.PairExistence.ChordEndSpectrum
import all JainFirst.Unconditional.Polygon.Index.AmbientMaslov
import all JainFirst.Unconditional.Polygon.Index.ReferenceChordCaps

/-! Continuity and round complex linearity of the cap frame on the actual chord. -/

@[expose] public noncomputable section

open Bundle Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.Polygon.Index

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.Polygon.Caps JainFirst.Unconditional.Polygon.Caps.Degree

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {X Y : Option V2.Label}

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "M" => (D → UnitSphere)
local notation "F" => (D → EuclideanSpace ℝ (Fin 2))
local notation "J₀" => potentialProductStructure D
local notation "H" => roundGraphHeightPairData G φ X Y


/-- Keep the physical chart and cap symbol when using the height pair
with the same Hamiltonian. -/
def ChordCapModel.toHeight
    {P : StripData (I := Iₛ) (sphereProductForm D)}
    {gP : HamiltonianChord P (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
    (rP : ChordCapModel G φ X Y P gP) (hH : P.hamiltonian = (H).hamiltonian) :
    ChordCapModel G φ X Y H (roundGraphHeightChordOfSameHamiltonian G φ X Y P hH gP) := by
  refine ⟨rP.chart, rP.mem_source, rP.model, rP.centred, rP.lower, ?_, rP.principal, rP.invertible⟩
  have hf := funext (JainFirst.Unconditional.Polygon.Centre.chordFlow_congr_hamiltonian' P H hH 0 1)
  rw [← hf]
  exact rP.upper

/-- The physical cap at forward chord time has the parameter of the input
neck in the excision formula. -/
def chordCapTime (t : ChordInterval) : ℝ := -Real.cos (Real.pi * (t : ℝ))

theorem continuous_chordCapTime : Continuous chordCapTime :=
  (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)).neg

@[simp] theorem chordCapTime_start : chordCapTime chordStart = -1 := by
  simp [chordCapTime]

@[simp] theorem chordCapTime_finish : chordCapTime chordFinish = 1 := by
  simp [chordCapTime]

/-- The output interval replaces forward time by reversed time. The sign
agrees with reversal of the cap path in the analytic output cap. -/
theorem chordCapTime_reverse (t : ChordInterval) :
    chordCapTime (chordParameter (1 - (t : ℝ))) = -chordCapTime t := by
  have ht : 1 - (t : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr t.property.2, sub_le_self _ t.property.1⟩
  have hc : chordParameter (1 - (t : ℝ)) = ⟨1 - (t : ℝ), ht⟩ :=
    projIcc_of_mem zero_le_one ht
  rw [chordCapTime, hc, chordCapTime]
  change -Real.cos (Real.pi * (1 - (t : ℝ))) = - -Real.cos (Real.pi * (t : ℝ))
  rw [mul_sub, mul_one, Real.cos_pi_sub]

/-- Pull the model cap frame back by the actual start chart and transport it
along the actual Hamiltonian chord. -/
def ChordCapModel.physicalFrame
    {g : HamiltonianChord (roundGraphHeightPairData G φ X Y)
      (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
    (r : ChordCapModel G φ X Y (roundGraphHeightPairData G φ X Y) g) (t : ChordInterval) : F →L[ℝ] TangentSpace Iₛ (g.val t) :=
  (chordFlowTangentTransport H ((sphereProductForm_isSymplectic D).isNondegenerate) (g.val chordStart) t).toContinuousLinearMap.comp
    ((partialChartFrame r.chart (g.val chordStart) r.mem_source).symm.toContinuousLinearMap.comp
      (r.graphCap.frame (chordCapTime t)))

theorem ChordCapModel.physicalFrame_injective
    {g : HamiltonianChord (roundGraphHeightPairData G φ X Y)
      (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
    (r : ChordCapModel G φ X Y (roundGraphHeightPairData G φ X Y) g) (t : ChordInterval) :
    Function.Injective (r.physicalFrame t) :=
  (chordFlowTangentTransport H ((sphereProductForm_isSymplectic D).isNondegenerate) (g.val chordStart) t).injective.comp
    ((partialChartFrame r.chart (g.val chordStart) r.mem_source).symm.injective.comp
      (r.graphCap.frame_injective _))

/-- The transported cap frame is a genuine continuous frame along the
physical chord, in the real tangent bundle topology. -/
theorem ChordCapModel.physicalFrame_continuous
    {g : HamiltonianChord (roundGraphHeightPairData G φ X Y)
      (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
    (r : ChordCapModel G φ X Y (roundGraphHeightPairData G φ X Y) g) (v : F) :
    Continuous (fun t : ChordInterval ↦ (⟨g.val t, r.physicalFrame t v⟩ : TangentBundle Iₛ M)) := by
  let A := partialChartFrame r.chart (g.val chordStart) r.mem_source
  let p := g.val chordStart
  have hc : Continuous (fun t : ChordInterval ↦ A.symm (r.graphCap.frame (chordCapTime t) v)) :=
    A.symm.continuous.comp (((continuous_clm_apply.mp r.graphCap.smooth.continuous) v).comp continuous_chordCapTime)
  let a (t : ChordInterval) : TangentBundle Iₛ M := ⟨p, A.symm (r.graphCap.frame (chordCapTime t) v)⟩
  have ha : Continuous a :=
    (FiberBundle.totalSpaceMk_isEmbedding F (TangentSpace Iₛ : M → Type) p).continuous.comp hc
  have hfor : ContMDiff (𝓘(ℝ).prod Iₛ) Iₛ ∞ (uncurry (chordFlow H 0)) :=
    (chordFlow_contMDiff H ((sphereProductForm_isSymplectic D).isNondegenerate)).comp
      ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)
  refine ((hfor.contMDiff_tangentMap_family (n := ∞) (by simp)).continuous.comp
    (continuous_subtype_val.prodMk ha)).congr ?_
  intro t
  change (⟨chordFlow H 0 t p, mfderiv Iₛ Iₛ (chordFlow H 0 t) p
    (A.symm (r.graphCap.frame (chordCapTime t) v))⟩ : TangentBundle Iₛ M) = _
  rw [← chordFlowTangentTransport_apply]
  exact congrArg (fun q : M ↦ (⟨q, r.physicalFrame t v⟩ : TangentBundle Iₛ M))
    (chord_eq_flow H ((sphereProductForm_isSymplectic D).isNondegenerate) g t)

/-- The frame intertwines the cap structure with the round complex structure
on the tangent space at forward chord time. -/
theorem ChordCapModel.physicalFrame_complex
    {g : HamiltonianChord (roundGraphHeightPairData G φ X Y)
      (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
    (r : ChordCapModel G φ X Y (roundGraphHeightPairData G φ X Y) g) (t : ChordInterval) (v : F) :
    r.physicalFrame t (r.model.complexStructure v) =
      (J₀).toEndomorphism (g.val t) (r.physicalFrame t v) := by
  let p := g.val chordStart
  let A := partialChartFrame r.chart p r.mem_source
  let e : F ≃L[ℝ] F := chordFlowTangentTransport H ((sphereProductForm_isSymplectic D).isNondegenerate) p (t : ℝ)
  let f := r.graphCap.frame (chordCapTime t)
  have he (w : F) : e ((J₀).toEndomorphism p w) =
      (J₀).toEndomorphism (g.val t) (e w) := by
    have hh := roundGraphHeightPairData_pulledStructure G φ X Y (t : ℝ) p w
    unfold chordFlowPulledStructure at hh
    change e.symm ((H).complexStructure.tangentEndomorphism (t, chordFlow H 0 t p) (e w)) =
      (J₀).toEndomorphism p w at hh
    have hh' := congrArg e hh
    rw [e.apply_symm_apply, roundGraphHeightPairData_complexStructure,
      chord_eq_flow H ((sphereProductForm_isSymplectic D).isNondegenerate) g t] at hh'
    exact hh'.symm
  have hA (w : F) : A.symm (r.model.complexStructure w) =
      (J₀).toEndomorphism p (A.symm w) := by
    have hh := partialChartFrame_structure (J₀) r.chart r.mem_source (A.symm w)
    rw [r.centred, r.principal] at hh
    change A ((J₀).toEndomorphism p (A.symm w)) = r.model.complexStructure (A (A.symm w)) at hh
    rw [A.apply_symm_apply] at hh
    exact A.symm_apply_eq.mpr hh.symm
  change e (A.symm (f (r.model.complexStructure v))) =
    (J₀).toEndomorphism (g.val t) (e (A.symm (f v)))
  rw [r.graphCap.complexLinear, hA, he]

/-- The start chart and forward Hamiltonian flow, read in the fixed ambient
complex coordinates at the physical chord. -/
def ChordCapModel.complexCoordinatesTransport
    {g : HamiltonianChord (roundGraphHeightPairData G φ X Y)
      (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
    (r : ChordCapModel G φ X Y (roundGraphHeightPairData G φ X Y) g) (t : ChordInterval) : F ≃L[ℝ] (D → ℂ) :=
  (partialChartFrame r.chart (g.val chordStart) r.mem_source).symm.trans
    ((chordFlowTangentTransport H ((sphereProductForm_isSymplectic D).isNondegenerate) (g.val chordStart) t).trans
      ((potentialSphereCoordinates D).mfderivToContinuousLinearEquiv (by simp) (g.val t)))

/-- The physical cap frame, read in the fixed ambient complex coordinates. -/
def ChordCapModel.complexCoordinatesFrame
    {g : HamiltonianChord (roundGraphHeightPairData G φ X Y)
      (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
    (r : ChordCapModel G φ X Y (roundGraphHeightPairData G φ X Y) g) (t : ChordInterval) : F ≃L[ℝ] (D → ℂ) :=
  let γ := r.graphCap
  let x := chordCapTime t
  let B : F ≃L[ℝ] F :=
    { toLinearEquiv :=
      { (γ.frame x).toLinearMap with
        invFun := γ.frameInv x
        left_inv := γ.inv_frame x
        right_inv := γ.frame_inv x }
      continuous_toFun := (γ.frame x).continuous
      continuous_invFun := (γ.frameInv x).continuous }
  B.trans (r.complexCoordinatesTransport t)

theorem ChordCapModel.complexCoordinatesFrame_plane
    {g : HamiltonianChord (roundGraphHeightPairData G φ X Y)
      (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
    (r : ChordCapModel G φ X Y (roundGraphHeightPairData G φ X Y) g) (t : ChordInterval) :
    r.model.lowerPlane.map (r.complexCoordinatesFrame t).toLinearMap =
      (r.graphCap.plane (chordCapTime t)).map (r.complexCoordinatesTransport t).toLinearMap := by
  rw [CapPath.plane, ← Submodule.map_comp]
  rfl

/-- The ambient read of the cap frame intertwines multiplication by the
model structure with multiplication by the complex unit. -/
theorem ChordCapModel.complexCoordinatesFrame_I
    {g : HamiltonianChord (roundGraphHeightPairData G φ X Y)
      (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
    (r : ChordCapModel G φ X Y (roundGraphHeightPairData G φ X Y) g) (t : ChordInterval) (v : F) :
    r.complexCoordinatesFrame t (r.model.complexStructure v) =
      Complex.I • r.complexCoordinatesFrame t v := by
  let m : F ≃L[ℝ] (D → ℂ) :=
    (potentialSphereCoordinates D).mfderivToContinuousLinearEquiv (by simp) (g.val t)
  change m (r.physicalFrame t (r.model.complexStructure v)) = Complex.I • m (r.physicalFrame t v)
  rw [r.physicalFrame_complex]
  have hm (w : F) : m w =
      mfderiv Iₛ 𝓘(ℝ, D → ℂ) (potentialSphereCoordinates D) (g.val t) w :=
    DFunLike.congr_fun ((potentialSphereCoordinates D).mfderivToContinuousLinearEquiv_coe
      (by simp) (x := g.val t)) w
  rw [hm, hm]
  exact roundComplexCoordinates_mfderiv_I D (g.val t) (r.physicalFrame t v)

/-- Vectors in the ambient read of the cap frame depend continuously on
the actual chord time in the complex tangent bundle. -/
theorem ChordCapModel.complexCoordinatesFrame_continuous
    {g : HamiltonianChord (roundGraphHeightPairData G φ X Y)
      (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
    (r : ChordCapModel G φ X Y (roundGraphHeightPairData G φ X Y) g) (v : F) :
    Continuous (fun t : ChordInterval ↦
      (⟨g.val t, r.complexCoordinatesFrame t v⟩ : (roundComplexTangentCore D).TotalSpace)) := by
  refine (roundComplexTangentCore_continuous_mfderiv D g.val (fun t ↦ r.physicalFrame t v)
    (r.physicalFrame_continuous v)).congr ?_
  intro t
  apply congrArg (TotalSpace.mk' (D → ℂ) (g.val t))
  exact (DFunLike.congr_fun ((potentialSphereCoordinates D).mfderivToContinuousLinearEquiv_coe
    (by simp) (x := g.val t)) (r.physicalFrame t v)).symm

theorem capCoordinates_lower_realized
    {g : HamiltonianChord (roundGraphHeightPairData G φ X Y)
      (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
    (r : ChordCapModel G φ X Y (roundGraphHeightPairData G φ X Y) g) :
    r.model.lowerPlane.map (r.complexCoordinatesFrame chordStart).toLinearMap =
      graphBraneComplexPlane G φ X (braneLowerParam G φ H rfl g) := by
  let a := braneLowerParam G φ H rfl g
  let p := g.val chordStart
  let B := NativeInterface.V2.graphBranes G φ (V2.decoration X)
  let : IsManifold B.model ∞ B.carrier := (graphBranes_valid G φ (V2.decoration X)).1
  let A := partialChartFrame r.chart p r.mem_source
  let Dκ : F ≃L[ℝ] (D → ℂ) := (potentialSphereCoordinates D).mfderivToContinuousLinearEquiv (by simp) p
  have hb : B.embedding a = p := braneLowerParam_image G φ H rfl g
  have hflow : chordFlow H 0 0 = id := funext (chordFlow_self H 0)
  have he (v : F) : chordFlowTangentTransport H ((sphereProductForm_isSymplectic D).isNondegenerate) p 0 v = v := by
    rw [chordFlowTangentTransport_apply, hflow, mfderiv_id]
    rfl
  have hLo := range_braneLowerDiff G φ H rfl g r.chart r.mem_source r.lower
  have hB := (graphBranes_valid G φ (V2.decoration X)).2.1.isImmersion.contMDiff
  have hd := mfderiv_comp a
    (((potentialSphereCoordinates D).contMDiff (B.embedding a)).mdifferentiableAt (by simp))
    ((hB a).mdifferentiableAt (by simp))
  rw [r.complexCoordinatesFrame_plane, chordCapTime_start, r.graphCap.plane_of_le (-1) le_rfl,
    ← hLo, ← LinearMap.range_comp, graphBraneComplexPlane, hd]
  apply congrArg LinearMap.range
  apply LinearMap.ext
  intro v
  change Dκ (chordFlowTangentTransport H ((sphereProductForm_isSymplectic D).isNondegenerate) p 0
    (A.symm (A (mfderiv B.model Iₛ B.embedding a v)))) =
    mfderiv Iₛ 𝓘(ℝ, D → ℂ) (potentialSphereCoordinates D) (B.embedding a)
      (mfderiv B.model Iₛ B.embedding a v)
  rw [A.symm_apply_apply, he]
  have hm (w : F) : Dκ w =
      mfderiv Iₛ 𝓘(ℝ, D → ℂ) (potentialSphereCoordinates D) p w :=
    DFunLike.congr_fun ((potentialSphereCoordinates D).mfderivToContinuousLinearEquiv_coe
      (by simp) (x := p)) w
  rw [hm]
  exact ((congrArg (fun q : M ↦ (mfderiv Iₛ 𝓘(ℝ, D → ℂ)
    (potentialSphereCoordinates D) q (mfderiv B.model Iₛ B.embedding a v) : D → ℂ)) hb).symm)

/-- The upper end of the chord cap reads the genuine upper tangent, after
undoing the reverse Hamiltonian flow in the start chart. -/
theorem capCoordinates_upper_realized
    {g : HamiltonianChord (roundGraphHeightPairData G φ X Y)
      (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
    (r : ChordCapModel G φ X Y (roundGraphHeightPairData G φ X Y) g) :
    r.model.lowerPlane.map (r.complexCoordinatesFrame chordFinish).toLinearMap =
      graphBraneComplexPlane G φ Y (braneUpperParam G φ H rfl g) := by
  let b := braneUpperParam G φ H rfl g
  let p := g.val chordStart
  let B := NativeInterface.V2.graphBranes G φ (V2.decoration Y)
  let : IsManifold B.model ∞ B.carrier := (graphBranes_valid G φ (V2.decoration Y)).1
  let A := partialChartFrame r.chart p r.mem_source
  let Dκ : F ≃L[ℝ] (D → ℂ) := (potentialSphereCoordinates D).mfderivToContinuousLinearEquiv (by simp) (g.val chordFinish)
  let e : F ≃L[ℝ] F := chordFlowTangentTransport H ((sphereProductForm_isSymplectic D).isNondegenerate) p 1
  have hb : B.embedding b = g.val chordFinish :=
    roundGraphHeightChordUpperParam_image G φ X Y g
  have hb' : B.embedding b = chordFlow H 0 1 p := hb.trans (chord_eq_flow H ((sphereProductForm_isSymplectic D).isNondegenerate) g chordFinish).symm
  have hUp := range_braneUpperDiff G φ H rfl g r.chart r.mem_source r.upper
  have hB := (graphBranes_valid G φ (V2.decoration Y)).2.1.isImmersion.contMDiff
  have hflow : ContMDiff Iₛ Iₛ ∞ (chordFlow H 1 0) :=
    (chordFlow_contMDiff H ((sphereProductForm_isSymplectic D).isNondegenerate)).comp ((contMDiff_const (c := (1, 0))).prodMk contMDiff_id)
  have hD₁ := mfderiv_comp b ((hflow (B.embedding b)).mdifferentiableAt (by simp))
    ((hB b).mdifferentiableAt (by simp))
  have hD₂ := mfderiv_comp b
    (((potentialSphereCoordinates D).contMDiff (B.embedding b)).mdifferentiableAt (by simp))
    ((hB b).mdifferentiableAt (by simp))
  rw [r.complexCoordinatesFrame_plane, chordCapTime_finish, r.graphCap.plane_of_ge 1 le_rfl,
    ← hUp, ← LinearMap.range_comp, graphBraneComplexPlane, hD₂]
  apply congrArg LinearMap.range
  apply LinearMap.ext
  intro v
  change Dκ (e (A.symm (A (mfderiv B.model Iₛ (chordFlow H 1 0 ∘ B.embedding) b v)))) =
    mfderiv Iₛ 𝓘(ℝ, D → ℂ) (potentialSphereCoordinates D) (B.embedding b)
      (mfderiv B.model Iₛ B.embedding b v)
  rw [A.symm_apply_apply, hD₁]
  change Dκ (e (mfderiv Iₛ Iₛ (chordFlow H 1 0) (B.embedding b)
      (mfderiv B.model Iₛ B.embedding b v))) = _
  have hev (w : F) : mfderiv Iₛ Iₛ (chordFlow H 1 0) (B.embedding b) w = e.symm w :=
    (congrArg (fun q : M ↦ (mfderiv Iₛ Iₛ (chordFlow H 1 0) q w : F)) hb').trans
      (chordFlowTangentTransport_symm_apply H ((sphereProductForm_isSymplectic D).isNondegenerate) p 1 w).symm
  rw [hev, e.apply_symm_apply]
  have hm (w : F) : Dκ w =
      mfderiv Iₛ 𝓘(ℝ, D → ℂ) (potentialSphereCoordinates D) (g.val chordFinish) w :=
    DFunLike.congr_fun ((potentialSphereCoordinates D).mfderivToContinuousLinearEquiv_coe
      (by simp) (x := g.val chordFinish)) w
  rw [hm]
  exact ((congrArg (fun q : M ↦ (mfderiv Iₛ 𝓘(ℝ, D → ℂ)
    (potentialSphereCoordinates D) q (mfderiv B.model Iₛ B.embedding b v) : D → ℂ)) hb).symm)

/-- The physical cap planes are independent of the chart used to read the
same chord. This applies to both the selected polygon and strip end charts. -/
theorem ChordCapModel.capCoordinates_plane_eq
    {g : HamiltonianChord (roundGraphHeightPairData G φ X Y)
      (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
    (r : ChordCapModel G φ X Y (roundGraphHeightPairData G φ X Y) g)
    (r' : ChordCapModel G φ X Y H g) (t : ChordInterval) :
    r.model.lowerPlane.map (r.complexCoordinatesFrame t).toLinearMap =
      r'.model.lowerPlane.map (r'.complexCoordinatesFrame t).toLinearMap := by
  let p := g.val chordStart
  let A := partialChartFrame r.chart p r.mem_source
  let A' := partialChartFrame r'.chart p r'.mem_source
  let T := A.symm.trans A'
  have hJ : (J₀).chartPushforward r.chart.toOpenPartialHomeomorph (r.chart p) =
      r.model.principal 0 :=
    (congrArg ((J₀).chartPushforward r.chart.toOpenPartialHomeomorph) r.centred).trans r.principal
  have hJ' : (J₀).chartPushforward r'.chart.toOpenPartialHomeomorph (r'.chart p) =
      r'.model.principal 0 :=
    (congrArg ((J₀).chartPushforward r'.chart.toOpenPartialHomeomorph) r'.centred).trans r'.principal
  obtain ⟨hc, h₀, h₁⟩ := chordEndChartEquiv_spec G φ X Y H rfl g r.chart r'.chart
    r.mem_source r'.mem_source r.model r'.model r.lower r'.lower r.upper r'.upper hJ hJ'
  have hγ : (r.graphCap.plane (chordCapTime t)).map T.toLinearMap =
      r'.graphCap.plane (chordCapTime t) :=
    graphCapPath_plane_map r.model.compatible r.model.lowerLagrangian r.model.upperLagrangian
      r.model.transverse r'.model.compatible r'.model.lowerLagrangian r'.model.upperLagrangian
      r'.model.transverse T hc h₀ h₁ (chordCapTime t)
  have he : (r'.complexCoordinatesTransport t).toLinearMap ∘ₗ T.toLinearMap =
      (r.complexCoordinatesTransport t).toLinearMap := by
    apply LinearMap.ext
    intro w
    let Q := (chordFlowTangentTransport H ((sphereProductForm_isSymplectic D).isNondegenerate) p (t : ℝ)).trans
      ((potentialSphereCoordinates D).mfderivToContinuousLinearEquiv (by simp) (g.val t))
    change Q (A'.symm (A' (A.symm w))) = Q (A.symm w)
    rw [A'.symm_apply_apply]
  rw [r.complexCoordinatesFrame_plane, r'.complexCoordinatesFrame_plane, ← hγ,
    ← Submodule.map_comp, he]

/-- A positive determinant ray on the chord can be read using a continuous
ambient complex frame that carries the fixed real reference plane to the cap. -/
theorem ChordCapModel.exists_roundComplexCapFrame
    {g : HamiltonianChord (roundGraphHeightPairData G φ X Y)
      (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
    (r : ChordCapModel G φ X Y (roundGraphHeightPairData G φ X Y) g) :
    ∃ R : ChordInterval → (D → ℂ) ≃L[ℂ] (D → ℂ),
      (∀ v, Continuous (fun t : ChordInterval ↦
        (⟨g.val t, R t v⟩ : (roundComplexTangentCore D).TotalSpace))) ∧
      ∀ t, (roundReferencePlane D).map ((R t).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
        r.model.lowerPlane.map (r.complexCoordinatesFrame t).toLinearMap := by
  let B := r.complexCoordinatesFrame
  let L₀ := r.model.lowerPlane.map (B chordStart).toLinearMap
  have hB : ((LinearMap.lsmul ℂ (D → ℂ) Complex.I).restrictScalars ℝ) ∘ₗ
      (B chordStart).toLinearMap =
        (B chordStart).toLinearMap ∘ₗ r.model.complexStructure.toLinearMap := by
    apply LinearMap.ext
    intro w
    exact (r.complexCoordinatesFrame_I chordStart w).symm
  have hL₀ : IsComplexRealForm L₀ := ((B chordStart).toLinearEquiv.isMaximalTotallyReal_map_iff
    hB).2 (r.model.lowerLagrangian.isMaximalTotallyReal_of_compatible r.model.compatible)
  obtain ⟨A, hA⟩ := (roundReferencePlane_isRealForm D).exists_linearEquiv_map_eq hL₀
  let a := A.toContinuousLinearEquiv.restrictScalars ℝ
  let T (t : ChordInterval) := a.trans ((B chordStart).symm.trans (B t))
  have hi (w : D → ℂ) :
      (B chordStart).symm (Complex.I • w) = r.model.complexStructure ((B chordStart).symm w) := by
    apply (B chordStart).injective
    rw [(B chordStart).apply_symm_apply, r.complexCoordinatesFrame_I, (B chordStart).apply_symm_apply]
  have hc (t : ChordInterval) (w : D → ℂ) : T t (Complex.I • w) = Complex.I • T t w := by
    change B t ((B chordStart).symm (A (Complex.I • w))) =
      Complex.I • B t ((B chordStart).symm (A w))
    rw [map_smul, hi, r.complexCoordinatesFrame_I]
  let R (t : ChordInterval) := complexEquivOfCommute (T t).toLinearMap (hc t) (T t).injective
  refine ⟨R, fun v ↦ ?_, fun t ↦ ?_⟩
  · exact r.complexCoordinatesFrame_continuous ((B chordStart).symm (A v))
  · have hT : (R t).toLinearEquiv.toLinearMap.restrictScalars ℝ =
        (B t).toLinearMap ∘ₗ (B chordStart).symm.toLinearMap ∘ₗ A.toLinearMap.restrictScalars ℝ := by
      apply LinearMap.ext
      intro v
      rfl
    have hId : (B chordStart).symm.toLinearMap ∘ₗ (B chordStart).toLinearMap = LinearMap.id := by
      apply LinearMap.ext
      intro v
      exact (B chordStart).symm_apply_apply v
    have hback : L₀.map (B chordStart).symm.toLinearMap = r.model.lowerPlane := by
      change ((r.model.lowerPlane).map (B chordStart).toLinearMap).map (B chordStart).symm.toLinearMap = _
      rw [← Submodule.map_comp, hId, Submodule.map_id]
    simp only [hT, Submodule.map_comp, hA, hback]
    rfl

section ChordBoundarySection

variable (G φ X Y)

theorem capCoordinates_isRealForm
    {g : HamiltonianChord (roundGraphHeightPairData G φ X Y)
      (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
    (r : ChordCapModel G φ X Y (roundGraphHeightPairData G φ X Y) g) (t : ChordInterval) :
    IsComplexRealForm (r.model.lowerPlane.map (r.complexCoordinatesFrame t).toLinearMap) := by
  let B := r.complexCoordinatesFrame t
  have he : ((LinearMap.lsmul ℂ (D → ℂ) Complex.I).restrictScalars ℝ) ∘ₗ B.toLinearMap =
      B.toLinearMap ∘ₗ r.model.complexStructure.toLinearMap := by
    apply LinearMap.ext
    intro w
    exact (r.complexCoordinatesFrame_I t w).symm
  exact (B.toLinearEquiv.isMaximalTotallyReal_map_iff he).2
    (r.model.lowerLagrangian.isMaximalTotallyReal_of_compatible r.model.compatible)

/-- A boundary section on the forward chord cap, with the exact two values of
the chosen brane determinant sections. -/
structure ChordBoundarySection
    (g : HamiltonianChord H (V2.decoratedLabels G X) (V2.decoratedLabels G Y)) where
  sectionMap : C(ChordInterval, (roundDeterminantPair (E := E)).snd)
  base_eq : ∀ t, (sectionMap t).val.proj = g.val t
  lower_eq : (sectionMap chordStart).val.2 =
    graphBraneDeterminantSection G φ X (g.val chordStart)
  upper_eq : (sectionMap chordFinish).val.2 =
    graphBraneDeterminantSection G φ Y (g.val chordFinish)
  ray : ∀ t, let r := referenceChordCapModel G φ X Y g
    ((sectionMap t).val.2 : ℂ) ∈ determinantSquareRay (roundReferencePlane_isRealForm D)
      (capCoordinates_isRealForm G φ X Y r t)

/-- The graph cap and its fixed physical tangent frame admit a section with
the actual prescribed brane endpoints. -/
theorem exists_chordBoundarySection
    (g : HamiltonianChord H (V2.decoratedLabels G X) (V2.decoratedLabels G Y)) :
    Nonempty (ChordBoundarySection G φ X Y g) := by
  let r := referenceChordCapModel G φ X Y g
  let L₀ := roundReferencePlane_isRealForm D
  obtain ⟨R, hR, hplane⟩ := r.exists_roundComplexCapFrame
  have hray (t : ChordInterval) :
      determinantSquareRay L₀ (L₀.map_linearEquiv (R t).toLinearEquiv) =
        determinantSquareRay L₀ (capCoordinates_isRealForm G φ X Y r t) := by
    unfold determinantSquareRay
    rw [L₀.maslovPhase_congr _ _ (hplane t)]
  let v₀ := graphBraneDeterminantSection G φ X (g.val chordStart)
  let v₁ := graphBraneDeterminantSection G φ Y (g.val chordFinish)
  have he₀ : (v₀ : ℂ) ∈ determinantSquareRay L₀ (L₀.map_linearEquiv (R chordStart).toLinearEquiv) := by
    rw [hray]
    let a := braneLowerParam G φ H rfl g
    have ha := braneLowerParam_image G φ H rfl g
    let B := NativeInterface.V2.graphBranes G φ (V2.decoration X)
    have hsec := graphBraneDeterminantSection_ray G φ X a
    change (graphBraneDeterminantSection G φ X (B.embedding a) : ℂ) ∈ _ at hsec
    rw [ha] at hsec
    unfold determinantSquareRay at hsec ⊢
    rw [L₀.maslovPhase_congr _ _ (capCoordinates_lower_realized r)]
    exact hsec
  have he₁ : (v₁ : ℂ) ∈ determinantSquareRay L₀ (L₀.map_linearEquiv (R chordFinish).toLinearEquiv) := by
    rw [hray]
    let b := braneUpperParam G φ H rfl g
    let B := NativeInterface.V2.graphBranes G φ (V2.decoration Y)
    have hb : B.embedding b = g.val chordFinish := roundGraphHeightChordUpperParam_image G φ X Y g
    have hsec := graphBraneDeterminantSection_ray G φ Y b
    change (graphBraneDeterminantSection G φ Y (B.embedding b) : ℂ) ∈ _ at hsec
    rw [hb] at hsec
    unfold determinantSquareRay at hsec ⊢
    rw [L₀.maslovPhase_congr _ _ (capCoordinates_upper_realized r)]
    exact hsec
  obtain ⟨b, hb, hb₀, hb₁, hr⟩ := exists_determinantBoundaryPath
    (roundComplexTangentCore D) g.val R hR L₀ v₀ v₁ he₀ he₁
  refine ⟨⟨b,hb,hb₀,hb₁,fun t ↦ ?_⟩⟩
  change ((b t).val.2 : ℂ) ∈ determinantSquareRay L₀ (capCoordinates_isRealForm G φ X Y r t)
  exact (congrArg (fun S : Set ℂ ↦ ((b t).val.2 : ℂ) ∈ S) (hray t)).mp (hr t)

/-- Fix this choice once for the physical chord, irrespective of how it
occurs as an end. -/
def referenceChordBoundarySection
    (g : HamiltonianChord H (V2.decoratedLabels G X) (V2.decoratedLabels G Y)) :
    ChordBoundarySection G φ X Y g :=
  Classical.choice (exists_chordBoundarySection G φ X Y g)

/-- The selected section has the same determinant ray in every end chart. -/
theorem ChordBoundarySection.ray_of_model
    {g : HamiltonianChord (roundGraphHeightPairData G φ X Y)
      (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
    (b : ChordBoundarySection G φ X Y g)
    (r : ChordCapModel G φ X Y (roundGraphHeightPairData G φ X Y) g)
    (t : ChordInterval) :
    ((b.sectionMap t).val.2 : ℂ) ∈ determinantSquareRay (roundReferencePlane_isRealForm D)
      (capCoordinates_isRealForm G φ X Y r t) := by
  let L₀ := roundReferencePlane_isRealForm D
  have he := (referenceChordCapModel G φ X Y g).capCoordinates_plane_eq r t
  have h := b.ray t
  change ((b.sectionMap t).val.2 : ℂ) ∈ determinantSquareRay L₀
    (capCoordinates_isRealForm G φ X Y (referenceChordCapModel G φ X Y g) t) at h
  unfold determinantSquareRay at h ⊢
  rw [L₀.maslovPhase_congr _ _ he] at h
  exact h

end ChordBoundarySection

end JainFirst.Unconditional.Polygon.Index
