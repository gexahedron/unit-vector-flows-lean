module

public import JainFirst.Floer.V4.PairExistence.NativeStripComparison
public import JainFirst.Pairwise.TrineHeightIsolatedSymmetries
public import JainFirst.Pairwise.TrineKleinFreeness
public import JainFirst.Pairwise.TrineSpatialResidualDomain
public import JainFirst.Floer.V4.PairExistence.IntrinsicStripRegularPoints
public import JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
public import JainFirst.Floer.V4.PairExistence.ChordFlowPhysicalFreeRegion
import all JainFirst.Pairwise.TrineHeightIsolatedSymmetries
import all JainFirst.Pairwise.TrineHeightData
import all JainFirst.Native.StripReversal
import all JainFirst.Floer.V4.PairExistence.ChordFlowAutonomousGeometry
import all JainFirst.Floer.V4.PairExistence.IntrinsicStripRegularPoints
import all TauCeti.Geometry.Symplectic.StandardCompatible
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Symplectic.SymplecticTransport
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Complete companion separation for actual symmetric height strips

Every nonstationary strip for the prescribed height datum has an open
dense set of points whose complete time slice avoids the antipodal,
factor-swapped and combined companion images. The three companions are
actual solutions for the same datum. Their nontranslation follows from
the literal geometric involutions, and their endpoint avoidance follows
from comparison with the actual stationary Hamiltonian chords.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Square" => (ChordInterval × ChordInterval)

/-- Complete-slice avoidance of the three nonidentity target companions.
The source point lies in the open physical strip; all comparison positions
range over the closed compactified longitudinal interval. -/
def trineNativeCompanionSeparatingPoints (u : C(Square, TrineProduct)) : Set openStrip :=
  {z | ∀ s : ChordInterval,
    u (stripParameter z.val.1, chordParameter z.val.2) ≠
      ambientAntipode (u (s, chordParameter z.val.2)) ∧
    u (stripParameter z.val.1, chordParameter z.val.2) ≠
      swapLast (u (s, chordParameter z.val.2)) ∧
    u (stripParameter z.val.1, chordParameter z.val.2) ≠
      ambientAntipode (swapLast (u (s, chordParameter z.val.2)))}

private theorem trineNativeStraightened_regularPoints_open_dense
    {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D input output) (hu : u.Nonstationary) :
    let w := stripMap (chordFlowStraightenedMap isSymplectic_trineProductForm.isNondegenerate u)
    let R := intrinsicStripRegularPoints (I := I₃) w
      (output.val chordStart) (input.val chordStart)
    IsOpen R ∧ openStrip ⊆ closure R := by
  let hσ := isSymplectic_trineProductForm.isNondegenerate
  let w := stripMap (chordFlowStraightenedMap hσ u)
  let J := chordFlowPulledFamily D hσ
  let A := Fin 3 → Vec3
  let W := PiLp 2 (fun _ : Fin 3 ↦ Vec3)
  let e : W ≃ₗ[ℝ] A := WithLp.linearEquiv 2 ℝ A
  let σ : SymplecticForm (A × A) :=
    (stdSymplecticForm (V := W)).transport (e.prodCongr e)
  have hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I₃ 2 w
      (Set.prod (univ : Set ℝ) (Ioo (0 : ℝ) 1)) :=
    ((chordFlowStraightenedMap_smooth hσ u).mono
      (show Set.prod (univ : Set ℝ) (Ioo (0 : ℝ) 1) ⊆ closedStrip from
        fun _ hz ↦ Ioo_subset_Icc_self hz.2)).of_le (by simp)
  have hCR (z : ℝ × ℝ) (hz : z ∈ Set.prod (univ : Set ℝ) (Ioo (0 : ℝ) 1)) :
      mfderiv 𝓘(ℝ, ℝ × ℝ) I₃ w z (1, 0) +
        J.tangentEndomorphism (z.2, w z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I₃ w z (0, 1)) = 0 := by
    rw [chordFlowPulledFamily_apply]
    exact chordFlowStraightenedMap_equation hσ u hz.2
  have hNon : ∃ z ∈ Set.prod (univ : Set ℝ) (Ioo (0 : ℝ) 1),
      mfderiv 𝓘(ℝ, ℝ × ℝ) I₃ w z (1, 0) ≠ 0 := by
    by_contra! h
    apply u.not_nonstationary_of_energy_eq_zero _ hu
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
    have hd := (chordFlowStraightenedMap_derivatives hσ u hz).1
    rw [h z ⟨mem_univ _, hz⟩, map_zero] at hd
    rw [u.density_eq_tame_square hz, ← hd]
    exact SmoothBundleForm.eval₂_zero_left _ _ _
  have hreg := intrinsicStripRegularPoints_open_dense trineSpatialInclusion trineSpatialNormalize J σ
    (sphereProductAmbientOpen (Fin 3)).isOpen
    contMDiff_trineSpatialInclusion contMDiffOn_trineSpatialNormalize
    (fun p _ ↦ trineSpatialInclusion_mem_ambientOpen p) trineSpatialNormalize_inclusion
    hs (chordFlowStraightened_tendsto_end isSymplectic_trineProductForm u true)
    (chordFlowStraightened_tendsto_end isSymplectic_trineProductForm u false) hCR hNon
  exact ⟨hreg.1, fun _ hz ↦ hreg.2 ⟨mem_univ _, hz⟩⟩

variable (ε : ℝ) (D : StripData trineProductForm)
  (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
  (hρ : ∀ (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
    D.complexStructure.tangentEndomorphism (t, ambientAntipode p)
      (mfderiv I₃ I₃ ambientAntipode p v) =
        -mfderiv I₃ I₃ ambientAntipode p
          (D.complexStructure.tangentEndomorphism (t, p) v))
  (hP : ∀ (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
    D.complexStructure.tangentEndomorphism (t, swapLast p)
      (mfderiv I₃ I₃ swapLast p v) =
        mfderiv I₃ I₃ swapLast p
          (D.complexStructure.tangentEndomorphism (t, p) v))
  {input output : HamiltonianChord D globalTrine globalEquators}

include hH hρ hP

/-- For every actual nonstationary symmetric height strip, simultaneous
avoidance of all three complete compactified companion slices is open and
dense. No separating point, native unique-continuation certificate, decay
estimate, or parameter-regularity assumption is supplied. -/
theorem trineHeight_companionSeparatingPoints_open_dense
    (u : Strip D input output) (hu : u.Nonstationary) :
    IsOpen (trineNativeCompanionSeparatingPoints u.map) ∧
      Dense (trineNativeCompanionSeparatingPoints u.map) := by
  let R := prescribedHeightReversal ε D hH hρ
  let S := prescribedHeightSwapReversal ε D hH hρ hP
  let a : Fin 3 → HamiltonianChord D globalTrine globalEquators :=
    ![R.chord output, S.chord (R.chord input), S.chord output]
  let b : Fin 3 → HamiltonianChord D globalTrine globalEquators :=
    ![R.chord input, S.chord (R.chord output), S.chord input]
  let v : ∀ j, Strip D (a j) (b j) :=
    Fin.cases (R.strip u)
      (Fin.cases (prescribedHeightSwapStripHomeomorph ε D hH hρ hP u)
        (Fin.cases (S.strip u) (fun j ↦ Fin.elim0 j)))
  have hv : ∀ j, (v j).Nonstationary := by
    intro j
    fin_cases j
    · exact (R.strip_nonstationary_iff u).mpr hu
    · exact (S.strip_nonstationary_iff (R.strip u)).mpr
        ((R.strip_nonstationary_iff u).mpr hu)
    · exact (S.strip_nonstationary_iff u).mpr hu
  have hv₀ (q : Square) : (v 0).map q =
      ambientAntipode (u.map (reflectStripLength q.1, q.2)) := rfl
  have hv₁ (q : Square) : (v 1).map q = swapLast (u.map q) :=
    prescribedHeightSwapStripHomeomorph_map ε D hH hρ hP u q
  have hv₂ (q : Square) : (v 2).map q =
      swapLast (ambientAntipode (u.map (reflectStripLength q.1, q.2))) := rfl
  have hnot : ∀ j (c : ℝ), u.map ≠ compactStripShift c (v j).map := by
    intro j c he
    fin_cases j
    · change u.map = compactStripShift c (v 0).map at he
      apply ambientAntipode_map_not_translation u.map
      refine ⟨-c, fun s t ↦ ?_⟩
      have h := congrArg (fun m : C(Square, TrineProduct) ↦
        m (stripParameter (s - c), t)) he
      rw [compactStripShift_finite, sub_add_cancel, hv₀,
        reflectStripLength_stripParameter] at h
      simpa only [sub_eq_add_neg] using h.symm
    · change u.map = compactStripShift c (v 1).map at he
      apply swapLast_strip_not_translation u
      refine ⟨-c, fun s t ↦ ?_⟩
      have h := congrArg (fun m : C(Square, TrineProduct) ↦
        m (stripParameter (s - c), t)) he
      rw [compactStripShift_finite, sub_add_cancel, hv₁] at h
      simpa only [sub_eq_add_neg] using h.symm
    · change u.map = compactStripShift c (v 2).map at he
      apply swapLast_ambientAntipode_map_not_translation u.map
      refine ⟨-c, fun s t ↦ ?_⟩
      have h := congrArg (fun m : C(Square, TrineProduct) ↦
        m (stripParameter (s - c), t)) he
      rw [compactStripShift_finite, sub_add_cancel, hv₂,
        reflectStripLength_stripParameter] at h
      simpa only [sub_eq_add_neg] using h.symm
  let A := Fin 3 → Vec3
  let W := PiLp 2 (fun _ : Fin 3 ↦ Vec3)
  let e : W ≃ₗ[ℝ] A := WithLp.linearEquiv 2 ℝ A
  let σ : SymplecticForm (A × A) :=
    (stdSymplecticForm (V := W)).transport (e.prodCongr e)
  have hd := nativeStrip_noCompactCompanions_open_dense
    isSymplectic_trineProductForm.isNondegenerate trineSpatialInclusion trineSpatialNormalize σ
    (sphereProductAmbientOpen (Fin 3)).isOpen
    contMDiff_trineSpatialInclusion contMDiffOn_trineSpatialNormalize
    (fun p _ ↦ trineSpatialInclusion_mem_ambientOpen p) trineSpatialNormalize_inclusion
    u hu a b v hv hnot
  have hset : {z : openStrip | ∀ j (s : ChordInterval),
      u.map (stripParameter z.val.1, chordParameter z.val.2) ≠
        (v j).map (s, chordParameter z.val.2)} =
        trineNativeCompanionSeparatingPoints u.map := by
    ext z
    constructor
    · intro h s
      refine ⟨?_, ?_, ?_⟩
      · simpa only [hv₀, reflectStripLength_involutive] using h 0 (reflectStripLength s)
      · simpa only [hv₁] using h 1 s
      · simpa only [hv₂, reflectStripLength_involutive, swapLast_ambientAntipode] using
          h 2 (reflectStripLength s)
    · intro h j s
      fin_cases j
      · change u.map (stripParameter z.val.1, chordParameter z.val.2) ≠
          (v 0).map (s, chordParameter z.val.2)
        rw [hv₀]
        exact (h (reflectStripLength s)).1
      · change u.map (stripParameter z.val.1, chordParameter z.val.2) ≠
          (v 1).map (s, chordParameter z.val.2)
        rw [hv₁]
        exact (h s).2.1
      · change u.map (stripParameter z.val.1, chordParameter z.val.2) ≠
          (v 2).map (s, chordParameter z.val.2)
        rw [hv₂, swapLast_ambientAntipode]
        exact (h (reflectStripLength s)).2.2
  rwa [hset] at hd

/-- Any nonempty open region outside a prescribed closed frozen set
contains a point separated from all three complete companion slices. -/
theorem exists_trineHeight_companionSeparatingPoint_outside
    (u : Strip D input output) (hu : u.Nonstationary)
    {K : Set TrineProduct} (hK : IsClosed K)
    (hEscape : ∃ z ∈ openStrip, stripMap u.map z ∉ K) :
    ∃ z : openStrip, z ∈ trineNativeCompanionSeparatingPoints u.map ∧
      stripMap u.map z.val ∉ K := by
  have hd := (trineHeight_companionSeparatingPoints_open_dense ε D hH hρ hP u hu).2
  have hcont : Continuous (fun z : openStrip ↦ stripMap u.map z.val) :=
    u.map.continuous.comp
      ((continuous_stripParameter.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_projIcc.comp (continuous_snd.comp continuous_subtype_val)))
  have ho : IsOpen {z : openStrip | stripMap u.map z.val ∉ K} :=
    hK.isOpen_compl.preimage hcont
  obtain ⟨z, hz, hzK⟩ := hEscape
  obtain ⟨w, hwK, hw⟩ := hd.inter_open_nonempty _ ho ⟨⟨z, hz⟩, hzK⟩
  exact ⟨w, hw, hwK⟩

/-- The separated point outside the frozen set can also be chosen with
nonzero actual Hamiltonian-transverse derivative and an isolated preimage
in time-target space. No invariance of the frozen set under the Hamiltonian
flow is needed. -/
theorem exists_trineHeight_regularCompanionSeparatingPoint_outside
    (u : Strip D input output) (hu : u.Nonstationary)
    {K : Set TrineProduct} (hK : IsClosed K)
    (hEscape : ∃ z ∈ openStrip, stripMap u.map z ∉ K) :
    ∃ z : openStrip, z ∈ trineNativeCompanionSeparatingPoints u.map ∧
      stripMap u.map z.val ∉ K ∧ stripTimeDerivative D u.map z.val ≠ 0 ∧
      (𝓝 (z.val.2, stripMap u.map z.val)).comap
        (fun q ↦ (q.2, stripMap u.map q)) ≤ 𝓝 z.val := by
  let hσ := isSymplectic_trineProductForm.isNondegenerate
  let w := stripMap (chordFlowStraightenedMap hσ u)
  let R := intrinsicStripRegularPoints (I := I₃) w
    (output.val chordStart) (input.val chordStart)
  have hreg := trineNativeStraightened_regularPoints_open_dense u hu
  dsimp only at hreg
  have hDense : Dense {z : openStrip | z.val ∈ R} := by
    apply Subtype.dense_iff.mpr
    refine hreg.2.trans (closure_mono ?_)
    intro z hz
    exact ⟨⟨z, hz.1.2⟩, hz, rfl⟩
  have hsep := trineHeight_companionSeparatingPoints_open_dense ε D hH hρ hP u hu
  have hcont : Continuous (fun z : openStrip ↦ stripMap u.map z.val) :=
    u.map.continuous.comp
      ((continuous_stripParameter.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_projIcc.comp (continuous_snd.comp continuous_subtype_val)))
  have ho : IsOpen (trineNativeCompanionSeparatingPoints u.map ∩
      {z : openStrip | stripMap u.map z.val ∉ K}) :=
    hsep.1.inter (hK.isOpen_compl.preimage hcont)
  obtain ⟨z, hzSep, hzK⟩ :=
    exists_trineHeight_companionSeparatingPoint_outside ε D hH hρ hP u hu hK hEscape
  obtain ⟨q, hq, hqReg⟩ := hDense.inter_open_nonempty _ ho ⟨z, hzSep, hzK⟩
  have htv : mfderiv 𝓘(ℝ, ℝ × ℝ) I₃ w q.val (0, 1) ≠ 0 := by
    intro hzero
    have hCR := chordFlowStraightenedMap_equation hσ u q.property
    dsimp only at hCR
    rw [hzero, map_zero] at hCR
    change mfderiv 𝓘(ℝ, ℝ × ℝ) I₃ w q.val (1, 0) +
      (0 : TangentSpace I₃ (w q.val)) = 0 at hCR
    exact hqReg.2.1 ((add_zero _).symm.trans hCR)
  have hwc : ContinuousOn w (Set.prod (univ : Set ℝ) (Ioo (0 : ℝ) 1)) :=
    (chordFlowStraightenedMap_smooth hσ u).continuousOn.mono
      (fun _ hz ↦ Ioo_subset_Icc_self hz.2)
  have hloc := comap_nhds_intrinsicStripRegularPoints hwc
    (chordFlowStraightened_tendsto_end isSymplectic_trineProductForm u true)
    (chordFlowStraightened_tendsto_end isSymplectic_trineProductForm u false) hqReg
  have hW : ∀ z ∈ ({q.val} : Set (ℝ × ℝ)),
      z ∈ openStrip ∧ w z ∉ (∅ : Set TrineProduct) ∧
      mfderiv 𝓘(ℝ, ℝ × ℝ) I₃ w z (0, 1) ≠ 0 ∧
        (𝓝 (z.2, w z)).comap (fun x ↦ (x.2, w x)) ≤ 𝓝 z := by
    intro z hz
    rcases mem_singleton_iff.mp hz with rfl
    exact ⟨q.property, notMem_empty _, htv, hloc⟩
  have hp := chordFlow_physical_freeRegion D hσ u hW q.val (mem_singleton _)
  exact ⟨q, hq.1, hq.2, hp.2.2⟩

end JainFirst.Pairwise.TrineAmbient
