module

public import JainFirst.Pairwise.TrineReindexedChords
public import JainFirst.Floer.StripTopologyCore
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripTopologyCore

/-! Native Floer strips under the explicit three-sphere coordinate regrouping.
The construction preserves the equation, energy, compactified map, translation,
and the compact-open topology. -/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineReindex

open Floer NativeTorusWeights

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "Square" => ChordInterval × ChordInterval

set_option backward.isDefEq.respectTransparency false

/-- Read a compactified indexed strip in tuple coordinates. -/
def tupleMap (f : C(Square,Fin 3 → UnitSphere)) : C(Square,TrineProduct) := toTupleC.comp f

/-- Read a compactified tuple strip in indexed coordinates. -/
def piMap (f : C(Square,TrineProduct)) : C(Square,Fin 3 → UnitSphere) := toPiC.comp f

@[simp] theorem tupleMap_piMap (f : C(Square,TrineProduct)) : tupleMap (piMap f)=f := by
  ext z : 1
  exact toTuple_toPi _

@[simp] theorem piMap_tupleMap (f : C(Square,Fin 3 → UnitSphere)) : piMap (tupleMap f)=f := by
  ext z : 1
  exact toPi_toTuple _

theorem tupleMap_smooth {f : C(Square,Fin 3 → UnitSphere)}
    (hf : ContMDiffOn IP Iπ ∞ (stripMap f) closedStrip) :
    ContMDiffOn IP I₃ ∞ (stripMap (tupleMap f)) closedStrip :=
  contMDiff_toTuple.comp_contMDiffOn hf

theorem piMap_smooth {f : C(Square,TrineProduct)}
    (hf : ContMDiffOn IP I₃ ∞ (stripMap f) closedStrip) :
    ContMDiffOn IP Iπ ∞ (stripMap (piMap f)) closedStrip :=
  contMDiff_toPi.comp_contMDiffOn hf

theorem tupleMap_derivative {f : C(Square,Fin 3 → UnitSphere)}
    (hf : ContMDiffOn IP Iπ ∞ (stripMap f) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) (v : ℝ × ℝ) :
    mfderiv IP I₃ (stripMap (tupleMap f)) z v =
      mfderiv Iπ I₃ toTuple (stripMap f z) (mfderiv IP Iπ (stripMap f) z v) := by
  have ho : IsOpen (openStrip : Set (ℝ × ℝ)) := isOpen_Ioo.preimage continuous_snd
  have hd := ((hf.mono (fun _ h ↦ Ioo_subset_Icc_self h)).mdifferentiableOn
    (by simp)).mdifferentiableAt (ho.mem_nhds hz)
  exact mfderiv_comp_apply z (contMDiff_toTuple.mdifferentiable (by simp) _) hd v

variable (D : StripData trineProductForm)

/-- The perturbed time derivative obeys the same concrete coordinate change. -/
theorem tupleMap_timeDerivative {f : C(Square,Fin 3 → UnitSphere)}
    (hf : ContMDiffOn IP Iπ ∞ (stripMap f) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    stripTimeDerivative D (tupleMap f) z =
      mfderiv Iπ I₃ toTuple (stripMap f z) (stripTimeDerivative (piData D) f z) := by
  unfold stripTimeDerivative
  rw [tupleMap_derivative hf hz, map_sub, piData_hamiltonianVectorField]
  rfl

/-- The exact geometric energy density is unchanged. -/
theorem tupleMap_density {f : C(Square,Fin 3 → UnitSphere)}
    (hf : ContMDiffOn IP Iπ ∞ (stripMap f) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    stripDensity D (tupleMap f) z = stripDensity (piData D) f z := by
  unfold stripDensity
  rw [tupleMap_derivative hf hz, tupleMap_timeDerivative D hf hz]
  exact toTuple_area _ _ _

/-- The native Floer residual is carried by the coordinate derivative. -/
theorem tupleMap_residual {f : C(Square,Fin 3 → UnitSphere)}
    (hf : ContMDiffOn IP Iπ ∞ (stripMap f) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    mfderiv IP I₃ (stripMap (tupleMap f)) z (1,0) +
      D.complexStructure.tangentEndomorphism (z.2,stripMap (tupleMap f) z)
        (stripTimeDerivative D (tupleMap f) z) =
      mfderiv Iπ I₃ toTuple (stripMap f z)
        (mfderiv IP Iπ (stripMap f) z (1,0) +
          (piData D).complexStructure.tangentEndomorphism (z.2,stripMap f z)
            (stripTimeDerivative (piData D) f z)) := by
  rw [tupleMap_derivative hf hz,tupleMap_timeDerivative D hf hz,map_add,piData_structure]
  rfl

/-- The coordinate regrouping identifies the two native equations pointwise. -/
theorem tupleMap_equation_iff {f : C(Square,Fin 3 → UnitSphere)}
    (hf : ContMDiffOn IP Iπ ∞ (stripMap f) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    (mfderiv IP I₃ (stripMap (tupleMap f)) z (1,0) +
      D.complexStructure.tangentEndomorphism (z.2,stripMap (tupleMap f) z)
        (stripTimeDerivative D (tupleMap f) z) = 0) ↔
    (mfderiv IP Iπ (stripMap f) z (1,0) +
      (piData D).complexStructure.tangentEndomorphism (z.2,stripMap f z)
        (stripTimeDerivative (piData D) f z) = 0) := by
  rw [tupleMap_residual D hf hz]
  exact (coordinateDiffeomorph.isInvertible_mfderiv (by simp)
    (x := stripMap f z)).injective.eq_iff' (map_zero _)

variable {x y : HamiltonianChord (piData D) (piLabels false) (piLabels true)}

/-- Every indexed strip gives the actual tuple strip. -/
def tupleStrip (u : Strip (piData D) x y) : Strip D (tupleChord D x) (tupleChord D y) where
  map := tupleMap u.map
  atOutput t := congrArg toTuple (u.atOutput t)
  atInput t := congrArg toTuple (u.atInput t)
  atLower s := (toTuple_mem_nativeLabels false _).mpr (u.atLower s)
  atUpper s := (toTuple_mem_nativeLabels true _).mpr (u.atUpper s)
  smooth := tupleMap_smooth u.smooth
  equation z hz := (tupleMap_equation_iff D u.smooth hz).2 (u.equation z hz)
  finiteEnergy := u.finiteEnergy.congr_fun
    (fun _z hz ↦ (tupleMap_density D u.smooth hz).symm)
    (isOpen_Ioo.preimage continuous_snd).measurableSet

/-- Every tuple strip with the corresponding ends gives an actual indexed strip. -/
def piStrip (u : Strip D (tupleChord D x) (tupleChord D y)) : Strip (piData D) x y where
  map := piMap u.map
  atOutput t := by
    change toPi (u.map (chordStart,t))=y.val t
    rw [u.atOutput,tupleChord_val,toPi_toTuple]
  atInput t := by
    change toPi (u.map (chordFinish,t))=x.val t
    rw [u.atInput,tupleChord_val,toPi_toTuple]
  atLower s := (toPi_mem_piLabels false _).mpr (u.atLower s)
  atUpper s := (toPi_mem_piLabels true _).mpr (u.atUpper s)
  smooth := piMap_smooth u.smooth
  equation z hz := by
    apply (tupleMap_equation_iff D (piMap_smooth u.smooth) hz).1
    rw [tupleMap_piMap]
    exact u.equation z hz
  finiteEnergy := by
    refine u.finiteEnergy.congr_fun (fun z hz ↦ ?_)
      (isOpen_Ioo.preimage continuous_snd).measurableSet
    have h := tupleMap_density D (piMap_smooth u.smooth) hz
    rwa [tupleMap_piMap] at h

private theorem strip_ext_map {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {σ : SmoothTwoForm I M} {A : StripData σ}
    {L₀ L₁ : Set M} {a b : HamiltonianChord A L₀ L₁} {u v : Strip A a b}
    (h : u.map=v.map) : u=v := by
  cases u
  cases v
  cases h
  rfl

@[simp] theorem tupleStrip_piStrip (u : Strip D (tupleChord D x) (tupleChord D y)) :
    tupleStrip D (piStrip D u)=u := strip_ext_map (tupleMap_piMap u.map)

@[simp] theorem piStrip_tupleStrip (u : Strip (piData D) x y) :
    piStrip D (tupleStrip D u)=u := strip_ext_map (piMap_tupleMap u.map)

/-- An equivalence of the actual finite-energy strip carriers. -/
def stripEquiv : Strip (piData D) x y ≃ Strip D (tupleChord D x) (tupleChord D y) where
  toFun := tupleStrip D
  invFun := piStrip D
  left_inv := piStrip_tupleStrip D
  right_inv := tupleStrip_piStrip D

/-- The same equivalence for the native compact-open strip topologies. -/
def stripHomeomorph : Strip (piData D) x y ≃ₜ Strip D (tupleChord D x) (tupleChord D y) where
  toEquiv := stripEquiv D
  continuous_toFun := by
    apply continuous_induced_rng.2
    exact (ContinuousMap.continuous_postcomp toTupleC).comp continuous_induced_dom
  continuous_invFun := by
    apply continuous_induced_rng.2
    exact (ContinuousMap.continuous_postcomp toPiC).comp continuous_induced_dom

/-- Native strip energies agree exactly. -/
theorem tupleStrip_energy (u : Strip (piData D) x y) : (tupleStrip D u).energy=u.energy := by
  apply setIntegral_congr_fun (isOpen_Ioo.preimage continuous_snd).measurableSet
  intro z hz
  exact tupleMap_density D u.smooth hz

/-- The coordinate transport preserves nonstationarity. -/
theorem tupleStrip_nonstationary_iff (u : Strip (piData D) x y) :
    (tupleStrip D u).Nonstationary ↔ u.Nonstationary := by
  constructor
  · rintro ⟨s,s',t,h⟩
    exact ⟨s,s',t,fun he ↦ h (congrArg toTuple he)⟩
  · rintro ⟨s,s',t,h⟩
    exact ⟨s,s',t,fun he ↦ h (coordinateDiffeomorph.injective he)⟩

/-- The same translation parameter identifies the original and transported maps. -/
theorem tupleStrip_translation_iff (u v : Strip (piData D) x y) (a : ℝ) :
    (∀ s t, (tupleStrip D u).map (stripParameter s,t) =
      (tupleStrip D v).map (stripParameter (s+a),t)) ↔
    (∀ s t, u.map (stripParameter s,t)=v.map (stripParameter (s+a),t)) := by
  constructor
  · intro h s t
    exact coordinateDiffeomorph.injective (h s t)
  · intro h s t
    exact congrArg toTuple (h s t)

end JainFirst.Pairwise.TrineReindex
