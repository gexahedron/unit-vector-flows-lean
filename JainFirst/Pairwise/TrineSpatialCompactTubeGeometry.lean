module

public import JainFirst.Pairwise.TrineArcLabels
public import JainFirst.Pairwise.TrineProductReindex
public import JainFirst.Floer.V4.PairExistence.GraphAxisSmooth
public import JainFirst.Floer.V4.PairExistence.GraphBlendedAxes
import all JainFirst.Floer.V4.PairExistence.GraphAxisRotation
import all JainFirst.Floer.V4.PairExistence.GraphBraneRotationLift
import all JainFirst.Floer.V4.PairExistence.TrineRotationAxisLift
import all JainFirst.Pairwise.TrineLabelManifolds
import all JainFirst.NativeInterface.V2.Data
import all JainFirst.Pairwise.TrineGlobalStrips
import all JainFirst.Floer.CliffordTorus

/-!
# Original-frame rotation chart for the actual trine and equator labels

Both axis rules induce the same prescribed sphere tangent. The transverse
interpolation preserves the literal lower trine and upper equator boundary
for every actual label tangent. No Hamiltonian straightening is used here.
-/

@[expose] public noncomputable section

open Function LieAlgebra.Orthogonal Manifold Matrix Metric NormedSpace Set TauCeti WithLp
open scoped BigOperators ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 TrineReindex

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "R³" => (Fin 3 → ℝ)
local notation "P" => (Fin 3 → UnitSphere)
local notation "Raw" => (Fin 3 → R³)
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)

/-- The two isotropic boundary-preserving axis rules in the original frame. -/
def trineSpatialBlendedAxis (t : ℝ) (x v : Raw) : Raw :=
  (1 - t) • trineRotationAxis x v + t • (fun i ↦ x i ⨯₃ v i)

theorem contDiff_trineSpatialBlendedAxis {n : ℕ∞ω} :
    ContDiff ℝ n (fun z : ℝ × (Raw × Raw) ↦ trineSpatialBlendedAxis z.1 z.2.1 z.2.2) := by
  have hL : ContDiff ℝ n (fun z : ℝ × (Raw × Raw) ↦ trineRotationAxis z.2.1 z.2.2) :=
    contDiff_pi.2 fun i ↦ (contDiff_trineRotationAxis i).comp contDiff_snd
  have hR : ContDiff ℝ n (fun z : ℝ × (Raw × Raw) ↦ fun i ↦ z.2.1 i ⨯₃ z.2.2 i) :=
    contDiff_pi.2 fun i ↦ (contDiff_crossProduct (n := n)).comp
      ((show ContDiff ℝ n (fun z : ℝ × (Raw × Raw) ↦ z.2.1 i) by fun_prop).prodMk
        (show ContDiff ℝ n (fun z : ℝ × (Raw × Raw) ↦ z.2.2 i) by fun_prop))
  exact ((contDiff_const.sub contDiff_fst).smul hL).add (contDiff_fst.smul hR)

theorem trineSpatialBlendedAxis_smul (t : ℝ) (x v : Raw) (a : ℝ) :
    trineSpatialBlendedAxis t x (a • v) = a • trineSpatialBlendedAxis t x v := by
  have hL : trineRotationAxis x (a • v) = a • trineRotationAxis x v := by
    funext i
    exact trineRotationAxis_smul x v a i
  have hR : (fun i ↦ x i ⨯₃ (a • v) i) = a • (fun i ↦ x i ⨯₃ v i) := by
    funext i
    exact (crossProduct (x i)).map_smul a (v i)
  rw [trineSpatialBlendedAxis, hL, hR, trineSpatialBlendedAxis, smul_add,
    smul_comm (1 - t) a, smul_comm t a]

/-- The physical coordinates of an actual native indexed tangent. -/
def trineSpatialIndexedRawTangent (x : P) (v : TangentSpace Iπ x) : Raw :=
  fun i ↦ sphereRawTangent (x i) (v i)

private theorem trineSpatialIndexedRawTangent_mfderiv
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    (f : M → P) (p : M) (hf : MDifferentiableAt I Iπ f p) (v : TangentSpace I p) (i : Fin 3) :
    trineSpatialIndexedRawTangent (f p) (mfderiv I Iπ f p v) i =
      mvfderiv I (fun q ↦ ofLp (f q i : Vec3)) p v := by
  have h (j : Fin 3) : MDifferentiableAt I (𝓡 2) (fun q ↦ f q j) p :=
    ((contMDiff_apply (i := j) : ContMDiff Iπ (𝓡 2) ∞ (fun q : P ↦ q j)).mdifferentiableAt
      (by simp)).comp p hf
  unfold trineSpatialIndexedRawTangent
  rw [TauCeti.mfderiv_pi h]
  exact sphereRawTangent_mfderiv _ _ (h i) v

/-- The central derivative of the interpolation is the prescribed physical tangent. -/
theorem trineSpatialBlendedAxis_cross (t : ℝ) (x : P) (v : TangentSpace Iπ x) (i : Fin 3) :
    trineSpatialBlendedAxis t (fun j ↦ ofLp (x j : Vec3)) (trineSpatialIndexedRawTangent x v) i ⨯₃
      ofLp (x i : Vec3) = trineSpatialIndexedRawTangent x v i := by
  let p := ofLp (x i : Vec3)
  let w := trineSpatialIndexedRawTangent x v i
  have h₀ : p ⬝ᵥ p = 1 := unitSphere_dotProduct_self (x i)
  have h₁ : w ⬝ᵥ p = 0 := sphereRawTangent_dotProduct (x i) (v i)
  have hL : trineRotationAxis (fun j ↦ ofLp (x j : Vec3)) (trineSpatialIndexedRawTangent x v) i ⨯₃ p = w :=
    sphereRotationAxis_cross _ _ _ h₀ h₁
  have hR : (p ⨯₃ w) ⨯₃ p = w := by
    simpa only [sphereRotationAxis, zero_smul, add_zero] using sphereRotationAxis_cross p w 0 h₀ h₁
  change (trineSpatialBlendedAxis t (fun j ↦ ofLp (x j : Vec3)) (trineSpatialIndexedRawTangent x v) i) ⨯₃ p = w
  simp only [trineSpatialBlendedAxis, Pi.add_apply, Pi.smul_apply, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, hL, show ofLp (x i : Vec3) = p from rfl,
    show trineSpatialIndexedRawTangent x v i = w from rfl, hR, ← add_smul, sub_add_cancel, one_smul]

/-- The finite-dimensional spatial fibre formula, in the unstraightened sphere frame. -/
def trineSpatialRawTube (t : ℝ) (x : P) (v : Raw) : P :=
  graphAxisRotation (trineSpatialBlendedAxis t (fun i ↦ ofLp (x i : Vec3)) v) 1 x

/-- Its unrestricted Euclidean formula in finite features. -/
def trineSpatialAmbientTube (t : ℝ) (x v : Raw) (i : Fin 3) : Vec3 :=
  sphereAxisAmbient (trineSpatialBlendedAxis t x v i) 1 (toLp 2 (x i))

theorem trineSpatialAmbientTube_eq_rawTube (t : ℝ) (x : P) (v : Raw) (i : Fin 3) :
    trineSpatialAmbientTube t (fun j ↦ ofLp (x j : Vec3)) v i = (trineSpatialRawTube t x v i : Vec3) := by
  rw [trineSpatialAmbientTube, toLp_ofLp]
  exact sphereAxisAmbient_eq_graphAxisRotation _ _ _ _

theorem contDiff_trineSpatialAmbientTube {n : ℕ∞ω} :
    ContDiff ℝ n (fun z : ℝ × (Raw × Raw) ↦ trineSpatialAmbientTube z.1 z.2.1 z.2.2) := by
  apply contDiff_pi.2
  intro i
  let Q := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  have ha : ContDiff ℝ n (fun z : ℝ × (Raw × Raw) ↦ trineSpatialBlendedAxis z.1 z.2.1 z.2.2 i) :=
    (contDiff_pi.1 contDiff_trineSpatialBlendedAxis) i
  have hx : ContDiff ℝ n (fun z : ℝ × (Raw × Raw) ↦ Q.symm (z.2.1 i)) :=
    Q.symm.contDiff.comp (by fun_prop)
  exact contDiff_sphereAxisAmbient.comp ((ha.prodMk (contDiff_const (c := (1 : ℝ)))).prodMk hx)

/-- The same formula is smoothly sphere-valued on the actual manifold. -/
theorem contMDiff_trineSpatialRawTube :
    ContMDiff ((𝓘(ℝ)).prod ((Iπ).prod 𝓘(ℝ, Raw))) Iπ ∞
      (fun z : ℝ × (P × Raw) ↦ trineSpatialRawTube z.1 z.2.1 z.2.2) := by
  let I' := (𝓘(ℝ)).prod ((Iπ).prod 𝓘(ℝ, Raw))
  have ht : ContMDiff I' 𝓘(ℝ) ∞ (fun z : ℝ × (P × Raw) ↦ z.1) := contMDiff_fst
  have hx : ContMDiff I' Iπ ∞ (fun z : ℝ × (P × Raw) ↦ z.2.1) := contMDiff_fst.comp contMDiff_snd
  have hr : ContMDiff I' 𝓘(ℝ, Raw) ∞ (fun z : ℝ × (P × Raw) ↦ fun i ↦ ofLp (z.2.1 i : Vec3)) :=
    contMDiff_pi_module_iff.2 fun _ ↦ contMDiff_unitSphere_raw.comp (contMDiff_apply.comp hx)
  have hv : ContMDiff I' 𝓘(ℝ, Raw) ∞ (fun z : ℝ × (P × Raw) ↦ z.2.2) :=
    contMDiff_snd.comp contMDiff_snd
  have hp : ContMDiff I' 𝓘(ℝ, Raw × Raw) ∞ (fun z : ℝ × (P × Raw) ↦
      ((fun d ↦ ofLp (z.2.1 d : Vec3)), z.2.2)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hr.prodMk hv
  have hq : ContMDiff I' 𝓘(ℝ, ℝ × (Raw × Raw)) ∞
      (fun z : ℝ × (P × Raw) ↦ (z.1, (fun d ↦ ofLp (z.2.1 d : Vec3)), z.2.2)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact ht.prodMk hp
  let f (z : ℝ × (P × Raw)) : Fin 3 → Vec3 :=
    trineSpatialAmbientTube z.1 (fun i ↦ ofLp (z.2.1 i : Vec3)) z.2.2
  have hf : ContMDiff I' 𝓘(ℝ, Fin 3 → Vec3) ∞ f :=
    contDiff_trineSpatialAmbientTube.contMDiff.comp hq
  apply contMDiff_pi_iff.2
  intro i
  let g (z : ℝ × (P × Raw)) : Vec3 := f z i
  have hg : ContMDiff I' 𝓘(ℝ, Vec3) ∞ g :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ Vec3) i).contDiff.contMDiff.comp hf
  have he (z : ℝ × (P × Raw)) : g z = (trineSpatialRawTube z.1 z.2.1 z.2.2 i : Vec3) :=
    trineSpatialAmbientTube_eq_rawTube _ _ _ _
  have hmem (z : ℝ × (P × Raw)) : g z ∈ Metric.sphere (0 : Vec3) 1 := by
    rw [he z]
    exact (trineSpatialRawTube z.1 z.2.1 z.2.2 i).property
  have hcod : (fun z : ℝ × (P × Raw) ↦ trineSpatialRawTube z.1 z.2.1 z.2.2 i) =
      Set.codRestrict g _ hmem := funext fun z ↦ Subtype.ext (he z).symm
  rw [hcod]
  let : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp⟩
  exact hg.codRestrict_sphere hmem

@[simp] theorem trineSpatialRawTube_zero (t : ℝ) (x : P) : trineSpatialRawTube t x 0 = x := by
  have hz : trineSpatialBlendedAxis t (fun i ↦ ofLp (x i : Vec3)) 0 = (0 : Raw) := by
    simpa only [zero_smul] using trineSpatialBlendedAxis_smul t (fun i ↦ ofLp (x i : Vec3)) (0 : Raw) 0
  rw [trineSpatialRawTube, hz]
  exact graphAxisRotation_zero_axis 1 x

/-- The raw fibre derivative at its centre is the literal prescribed tangent. -/
theorem hasDerivAt_trineSpatialRawTube_direction_zero (t : ℝ) (x : P)
    (v : TangentSpace Iπ x) (i : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ ofLp (trineSpatialRawTube t x (s • trineSpatialIndexedRawTangent x v) i : Vec3))
      (trineSpatialIndexedRawTangent x v i) 0 := by
  let a := trineSpatialBlendedAxis t (fun j ↦ ofLp (x j : Vec3)) (trineSpatialIndexedRawTangent x v)
  have hc : a i ⨯₃ ofLp (x i : Vec3) = trineSpatialIndexedRawTangent x v i :=
    trineSpatialBlendedAxis_cross t x v i
  have h := hasDerivAt_graphAxisRotation_coordinate_zero a x i
  rw [hc] at h
  have he : (fun s : ℝ ↦ ofLp (trineSpatialRawTube t x (s • trineSpatialIndexedRawTangent x v) i : Vec3)) =
      fun s : ℝ ↦ ofLp (graphAxisRotation a s x i : Vec3) := by
    funext s
    rw [trineSpatialRawTube, trineSpatialBlendedAxis_smul, graphAxisRotation_smul_axis, one_mul]
  rw [he]
  exact h

private theorem tupleBrane_tangentAt_iff (b : Bool) (x : TrineProduct) (v : TangentSpace I₃ x) :
    (trineArcBrane b).TangentAt x v ↔
    ∃ p : (trineArcBrane b).carrier, ∃ _ : (trineArcBrane b).embedding p = x,
      ∃ w : TangentSpace (trineArcBrane b).model p,
        (mfderiv (trineArcBrane b).model I₃ (trineArcBrane b).embedding p w : TrineArcFibre) = v := by
  unfold BraneData.TangentAt
  constructor
  · rintro ⟨p, hp, hv⟩
    change v ∈ ((trineArcBrane b).tangent p).map (LinearMap.id (R := ℝ) (M := TrineArcFibre)) at hv
    rw [Submodule.map_id] at hv
    exact ⟨p, hp, hv⟩
  · rintro ⟨p, hp, hv⟩
    refine ⟨p, hp, ?_⟩
    change v ∈ ((trineArcBrane b).tangent p).map (LinearMap.id (R := ℝ) (M := TrineArcFibre))
    rw [Submodule.map_id]
    exact hv

private theorem trineLevel_indexed_velocity (p : TrineLevel) (v : TangentSpace Iₜ p) (i : Fin 3) :
    trineSpatialIndexedRawTangent (toPi p.val)
      (mfderiv I₃ Iπ toPi p.val (mfderiv Iₜ I₃ (Subtype.val : TrineLevel → TrineProduct) p v)) i =
      trineLevelRawVelocity p v i := by
  let f : TrineLevel → P := toPi ∘ Subtype.val
  have hp := isLagrangianEmbedding_trineLevel.isImmersion.contMDiff
  have hd := mfderiv_comp_apply p (contMDiff_toPi.mdifferentiableAt (by simp))
    (hp.mdifferentiableAt (by simp)) v
  have hi (j : Fin 3) : MDifferentiableAt Iₜ (𝓡 2) (fun p ↦ f p j) p :=
    (contMDiff_trineLevelCoordinate j).mdifferentiableAt (by simp)
  unfold trineSpatialIndexedRawTangent trineLevelRawVelocity
  rw [← hd, TauCeti.mfderiv_pi hi]
  rfl

/-- Lower literal trine tangents produce a common axis, not only an infinitesimal
moment-kernel constraint. -/
theorem trineSpatialAxis_of_lowerTangent (x : TrineProduct) (v : TangentSpace I₃ x)
    (hv : (trineArcBrane false).TangentAt x v) :
    ∃ a : R³, trineSpatialBlendedAxis 0 (fun i ↦ ofLp (toPi x i : Vec3))
      (trineSpatialIndexedRawTangent (toPi x) (mfderiv I₃ Iπ toPi x v)) = fun _ ↦ a := by
  obtain ⟨p, rfl, w, rfl⟩ := (tupleBrane_tangentAt_iff false x v).1 hv
  let p' : TrineLevel := p
  let w' : TangentSpace Iₜ p' := w
  obtain ⟨a, ha⟩ := exists_trineLevel_commonRotationAxis p' w'
  obtain ⟨hn, hg, hs⟩ := trineLevel_raw_coordinates p'
  refine ⟨a, ?_⟩
  simp only [trineSpatialBlendedAxis, sub_zero, one_smul, zero_smul, add_zero]
  let y (i : Fin 3) : R³ := ofLp (trineLevelCoordinate p' i : Vec3)
  change trineRotationAxis y (trineSpatialIndexedRawTangent (toPi p'.val)
    (mfderiv I₃ Iπ toPi p'.val (mfderiv Iₜ I₃ (Subtype.val : TrineLevel → TrineProduct) p' w'))) = _
  have he : trineSpatialIndexedRawTangent (toPi p'.val)
    (mfderiv I₃ Iπ toPi p'.val (mfderiv Iₜ I₃ (Subtype.val : TrineLevel → TrineProduct) p' w')) =
      fun i ↦ a ⨯₃ y i := funext fun i ↦ (trineLevel_indexed_velocity p' w' i).trans (ha i)
  rw [he]
  exact funext fun i ↦ trineRotationAxis_of_common_axis y hn hg hs a i

private theorem equators_indexed_velocity_height_zero
    (p : globalEquators) :
    letI := globalEquatorCharts
    ∀ (v : TangentSpace Iₜ p) (i : Fin 3), trineSpatialIndexedRawTangent (toPi p.val)
      (mfderiv I₃ Iπ toPi p.val (mfderiv Iₜ I₃ (Subtype.val : globalEquators → TrineProduct) p v)) i 2 = 0 := by
  let := globalEquatorCharts
  intro v i
  let f : globalEquators → P := toPi ∘ Subtype.val
  let h (p : globalEquators) : R³ := ofLp (f p i : Vec3)
  let L : R³ →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have hp := globalEquator_val_isSmoothEmbedding.contMDiff
  have hf : ContMDiff Iₜ Iπ ∞ f := contMDiff_toPi.comp hp
  have hs : ContMDiff Iₜ 𝓘(ℝ, R³) ∞ h :=
    contMDiff_unitSphere_raw.comp (contMDiff_apply.comp hf)
  have hc : L ∘ h = fun _ ↦ 0 := by
    funext p
    have he := p.property
    change (p.val.1 : Vec3) 2 = 0 ∧ (p.val.2.1 : Vec3) 2 = 0 ∧ (p.val.2.2 : Vec3) 2 = 0 at he
    fin_cases i
    · exact he.1
    · exact he.2.1
    · exact he.2.2
  have hd := mfderiv_comp_apply p (contMDiff_toPi.mdifferentiableAt (by simp))
    (hp.mdifferentiableAt (by simp)) v
  rw [← hd]
  change trineSpatialIndexedRawTangent (f p) (mfderiv Iₜ Iπ f p v) i 2 = 0
  rw [trineSpatialIndexedRawTangent_mfderiv _ _ (hf.mdifferentiableAt (by simp)), mvfderiv_apply_eq_mfderiv_apply]
  have hl := mfderiv_comp_apply p L.differentiableAt.mdifferentiableAt (hs.mdifferentiableAt (by simp)) v
  rw [hc, mfderiv_const, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hl
  exact hl.symm

/-- Upper equator tangents give exactly vertical axes, factor by factor. -/
theorem trineSpatialAxis_of_upperTangent (x : TrineProduct) (v : TangentSpace I₃ x)
    (hv : (trineArcBrane true).TangentAt x v) (i : Fin 3) :
    let a := trineSpatialBlendedAxis 1 (fun i ↦ ofLp (toPi x i : Vec3))
      (trineSpatialIndexedRawTangent (toPi x) (mfderiv I₃ Iπ toPi x v)) i
    a 0 = 0 ∧ a 1 = 0 := by
  obtain ⟨p, rfl, w, rfl⟩ := (tupleBrane_tangentAt_iff true x v).1 hv
  let p' : globalEquators := p
  let := globalEquatorCharts
  let w' : TangentSpace Iₜ p' := w
  have hv' := equators_indexed_velocity_height_zero p' w' i
  have hx : ofLp (toPi p'.val i : Vec3) 2 = 0 := by
    have h := p'.property
    change (p'.val.1 : Vec3) 2 = 0 ∧ (p'.val.2.1 : Vec3) 2 = 0 ∧ (p'.val.2.2 : Vec3) 2 = 0 at h
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  let y := ofLp (toPi p'.val i : Vec3)
  let w₀ := trineSpatialIndexedRawTangent (toPi p'.val)
    (mfderiv I₃ Iπ toPi p'.val (mfderiv Iₜ I₃ (Subtype.val : globalEquators → TrineProduct) p' w')) i
  dsimp only [trineSpatialBlendedAxis]
  simp only [sub_self, zero_smul, one_smul, zero_add]
  change (y ⨯₃ w₀) 0 = 0 ∧ (y ⨯₃ w₀) 1 = 0
  have hx' : y 2 = 0 := hx
  have hv'' : w₀ 2 = 0 := hv'
  constructor
  · change y 1 * w₀ 2 - y 2 * w₀ 1 = 0
    rw [hx', hv'', mul_zero, zero_mul, sub_zero]
  · change y 2 * w₀ 0 - y 0 * w₀ 2 = 0
    rw [hx', hv'', mul_zero, zero_mul, sub_zero]

private theorem trineSpatialRotation_mem_trine (a : R³) (x : P) (hx : x ∈ trine) :
    graphAxisRotation (fun _ ↦ a) 1 x ∈ trine := by
  change ∑ i, (x i : Vec3) = 0 at hx
  change ∑ i, (graphAxisRotation (fun _ ↦ a) 1 x i : Vec3) = 0
  apply ofLp_injective (p := 2)
  rw [ofLp_sum, ofLp_zero]
  simp only [graphAxisRotation_coordinates]
  rw [← mulVec_sum, ← ofLp_sum, hx, ofLp_zero, mulVec_zero]

/-- The nonlinear original-frame fibre map preserves either actual label
on its exact tangent space, globally in the fibre parameter. -/
theorem trineSpatialRawTube_boundary (b : Bool) (x : TrineProduct) (v : TangentSpace I₃ x)
    (hx : x ∈ stripLabels globalTrine globalEquators b) (hv : (trineArcBrane b).TangentAt x v) :
    toTuple (trineSpatialRawTube (if b then 1 else 0) (toPi x)
      (trineSpatialIndexedRawTangent (toPi x) (mfderiv I₃ Iπ toPi x v))) ∈ stripLabels globalTrine globalEquators b := by
  cases b
  · change x ∈ globalTrine at hx
    change _ ∈ globalTrine
    have hπ : toPi x ∈ trine := (trineMomentCoordinates_eq_zero_iff_mem_trine x).mp hx
    change trineMomentCoordinates _ = 0
    rw [trineMomentCoordinates_eq_zero_iff_mem_trine]
    change toPi (toTuple (trineSpatialRawTube 0 (toPi x)
      (trineSpatialIndexedRawTangent (toPi x) (mfderiv I₃ Iπ toPi x v)))) ∈ trine
    rw [toPi_toTuple]
    obtain ⟨a, ha⟩ := trineSpatialAxis_of_lowerTangent x v hv
    rw [trineSpatialRawTube, ha]
    exact trineSpatialRotation_mem_trine a _ hπ
  · change x ∈ globalEquators at hx
    let y := toPi x
    let a := trineSpatialBlendedAxis 1 (fun i ↦ ofLp (y i : Vec3))
      (trineSpatialIndexedRawTangent y (mfderiv I₃ Iπ toPi x v))
    have he (i : Fin 3) : (graphAxisRotation a 1 y i : Vec3) 2 = 0 := by
      have ha := trineSpatialAxis_of_upperTangent x v hv i
      rw [graphAxisRotation_coordinate_two a 1 y i ha.1 ha.2]
      change (x.1 : Vec3) 2 = 0 ∧ (x.2.1 : Vec3) 2 = 0 ∧ (x.2.2 : Vec3) 2 = 0 at hx
      fin_cases i
      · exact hx.1
      · exact hx.2.1
      · exact hx.2.2
    exact ⟨he 0, he 1, he 2⟩

end JainFirst.Pairwise.TrineAmbient
