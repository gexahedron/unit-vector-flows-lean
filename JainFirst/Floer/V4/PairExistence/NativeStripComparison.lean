module

public import JainFirst.Floer.V4.PairExistence.IntrinsicStripComparison
public import JainFirst.Floer.V4.PairExistence.ChordFlowFamily
public import JainFirst.Floer.CompactStripShift
public import JainFirst.Floer.HamiltonianStationaryStripCore
public import JainFirst.StripCompactnessHamiltonianEnergy
public import JainFirst.Native.StripCompanionSeparation
import all JainFirst.Floer.V4.PairExistence.ChordFlowStrip
import all JainFirst.Floer.V4.PairExistence.ChordFlowFamily
import all JainFirst.Floer.HamiltonianStationaryStripCore
import all JainFirst.Floer.Strip

/-!
# Same-time separation of actual Hamiltonian strips

The exact Hamiltonian flow removes the perturbation from both equations.
Its pointwise inverse preserves all same-time equalities. Consequently the
native comparison theorem applies to actual strips and to every actual
Hamiltonian chord, with no supplied equation or regular-point certificate.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

section Topology

variable {M : Type} [TopologicalSpace M] [T2Space M]

/-- Agreement on the open physical strip determines both compactified ends
and both boundary sides. -/
theorem compactStripMap_eq_of_eqOn_openStrip
    {u v : C(ChordInterval × ChordInterval, M)}
    (h : EqOn (stripMap u) (stripMap v) openStrip) : u = v := by
  apply compactStripMap_ext
  intro s t
  have htime : Continuous (fun r : ℝ ↦ (stripParameter s, chordParameter r)) :=
    continuous_const.prodMk continuous_projIcc
  have he : EqOn (fun r : ℝ ↦ u (stripParameter s, chordParameter r))
      (fun r : ℝ ↦ v (stripParameter s, chordParameter r)) (Ioo (0 : ℝ) 1) :=
    fun r hr ↦ h (show (s, r) ∈ openStrip from hr)
  have hc := he.of_subset_closure (u.continuous.comp htime).continuousOn
    (v.continuous.comp htime).continuousOn Ioo_subset_Icc_self
    (by rw [closure_Ioo zero_ne_one])
  have ht := hc t.property
  dsimp only at ht
  rwa [show chordParameter (t : ℝ) = t from projIcc_of_mem zero_le_one t.property] at ht

end Topology

variable {E H M A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {form : SmoothTwoForm I M} {P : StripData form}

local notation "Hₛ" => 𝓘(ℝ, ℝ × ℝ)
local notation "S₀" => Set.prod (univ : Set ℝ) (Ioo (0 : ℝ) 1)

variable (hform : form.IsNondegenerate)
  (i : M → A) (r : A → M) (σ : SymplecticForm (A × A))
  {U : Set A} (hU : IsOpen U) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i)
  (hr : ContMDiffOn 𝓘(ℝ, A) I ∞ r U) (hiU : MapsTo i univ U) (hleft : LeftInverse r i)
  {L₀ L₁ L₀' L₁' : Set M}
  {input output : HamiltonianChord P L₀ L₁}
  {input' output' : HamiltonianChord P L₀' L₁'}

include hform i r σ hU hi hr hiU hleft

/-- Every actual Hamiltonian strip is densely separated from a second
nonstationary strip unless their compactified maps are translates. The
Hamiltonian, target structure, boundary labels and ends are the actual ones. -/
theorem nativeStrip_noComparisonPartner_dense
    (u : Strip P input output) (v : Strip P input' output')
    (hv : v.Nonstationary)
    (hnot : ∀ c : ℝ, u.map ≠ compactStripShift c v.map) :
    openStrip ⊆ closure (openStrip ∩
      {z | ∀ s, stripMap v.map (s, z.2) ≠ stripMap u.map z}) := by
  let J := chordFlowPulledFamily P hform
  have hsmooth {K₀ K₁ : Set M} {a b : HamiltonianChord P K₀ K₁}
      (q : Strip P a b) : ContMDiffOn Hₛ I 2
      (stripMap (chordFlowStraightenedMap hform q)) S₀ :=
    ((chordFlowStraightenedMap_smooth hform q).mono
      (show S₀ ⊆ closedStrip from fun _ hz ↦ Ioo_subset_Icc_self hz.2)).of_le (by simp)
  have hCR {K₀ K₁ : Set M} {a b : HamiltonianChord P K₀ K₁}
      (q : Strip P a b) (z : ℝ × ℝ) (hz : z ∈ S₀) :
      mfderiv Hₛ I (stripMap (chordFlowStraightenedMap hform q)) z (1, 0) +
        J.tangentEndomorphism (z.2, stripMap (chordFlowStraightenedMap hform q) z)
          (mfderiv Hₛ I (stripMap (chordFlowStraightenedMap hform q)) z (0, 1)) = 0 := by
    rw [chordFlowPulledFamily_apply]
    exact chordFlowStraightenedMap_equation hform q hz.2
  have hNon : ∃ z ∈ S₀,
      mfderiv Hₛ I (stripMap (chordFlowStraightenedMap hform v)) z (1, 0) ≠ 0 := by
    by_contra! h
    apply v.not_nonstationary_of_energy_eq_zero _ hv
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
    have hd := (chordFlowStraightenedMap_derivatives hform v hz).1
    rw [h z ⟨mem_univ _, hz⟩, map_zero] at hd
    rw [v.density_eq_tame_square hz, ← hd]
    exact SmoothBundleForm.eval₂_zero_left _ _ _
  have hneq (c : ℝ) : ¬ EqOn (stripMap (chordFlowStraightenedMap hform u))
      (fun z ↦ stripMap (chordFlowStraightenedMap hform v) (z + (c, 0))) S₀ := by
    intro he
    apply hnot c
    apply compactStripMap_eq_of_eqOn_openStrip
    intro z hz
    have h := he ⟨mem_univ _, hz⟩
    dsimp only at h
    have hzc : z + (c, 0) ∈ closedStrip := by
      change z.2 + 0 ∈ Icc (0 : ℝ) 1
      simpa only [add_zero] using Ioo_subset_Icc_self hz
    rw [stripMap_chordFlowStraightenedMap hform u (Ioo_subset_Icc_self hz),
      stripMap_chordFlowStraightenedMap hform v hzc] at h
    have h' := congrArg (chordFlow P 0 z.2) h
    have hzc' : z + (c, 0) = (z.1 + c, z.2) := Prod.ext rfl (add_zero _)
    simpa only [Prod.snd_add, add_zero, chordFlow_trans P hform, chordFlow_self,
      stripMap_compactStripShift, hzc'] using h'
  have hd := intrinsicStrip_noComparisonPartner_dense i r J σ hU hi hr hiU hleft
    (hsmooth u) (hsmooth v) (hCR u) (hCR v) hNon hneq
  intro z hz
  apply closure_mono (s := S₀ ∩ {z | ∀ s,
    stripMap (chordFlowStraightenedMap hform v) (s, z.2) ≠
      stripMap (chordFlowStraightenedMap hform u) z}) ?_ (hd ⟨mem_univ _, hz⟩)
  intro z hz
  refine ⟨hz.1.2, fun s he ↦ hz.2 s ?_⟩
  rw [stripMap_chordFlowStraightenedMap hform v (z := (s, z.2))
      (Ioo_subset_Icc_self hz.1.2),
    stripMap_chordFlowStraightenedMap hform u (Ioo_subset_Icc_self hz.1.2), he]

/-- A nonstationary native strip avoids every prescribed Hamiltonian chord
on a dense subset of the open strip, including chords with other ends. -/
theorem nativeStrip_noChord_dense (u : Strip P input output) (hu : u.Nonstationary)
    (x : HamiltonianChord P L₀' L₁') :
    openStrip ⊆ closure (openStrip ∩
      {z | stripMap u.map z ≠ x.val (chordParameter z.2)}) := by
  have hnot (c : ℝ) : (chordStationaryStrip P x).map ≠ compactStripShift c u.map := by
    intro he
    obtain ⟨a, b, t, hab⟩ := hu
    have ht (s : ℝ) : u.map (stripParameter s, t) = x.val t := by
      have h := congrArg (fun m : C(ChordInterval × ChordInterval, M) ↦
        m (stripParameter (s - c), t)) he
      simpa only [compactStripShift_finite, sub_add_cancel,
        chordStationaryStrip, chordStationaryMap, ContinuousMap.comp_apply,
        ContinuousMap.snd_apply] using h.symm
    exact hab ((ht a).trans (ht b).symm)
  have hd := nativeStrip_noComparisonPartner_dense hform i r σ hU hi hr hiU hleft
    (chordStationaryStrip P x) u hu hnot
  refine hd.trans (closure_mono ?_)
  intro z hz
  exact ⟨hz.1, hz.2 z.1⟩

/-- A finite family of actual nontranslation companions has an open dense
complete-slice separating set. Both compactified ends are included; their
avoidance follows from comparison with the actual stationary chords. -/
theorem nativeStrip_noCompactCompanions_open_dense {κ : Type*} [Fintype κ]
    (u : Strip P input output) (hu : u.Nonstationary)
    (a b : κ → HamiltonianChord P L₀' L₁') (v : ∀ j, Strip P (a j) (b j))
    (hv : ∀ j, (v j).Nonstationary)
    (hnot : ∀ j (c : ℝ), u.map ≠ compactStripShift c (v j).map) :
    IsOpen {z : openStrip | ∀ j (s : ChordInterval),
      u.map (stripParameter z.val.1, chordParameter z.val.2) ≠
        (v j).map (s, chordParameter z.val.2)} ∧
    Dense {z : openStrip | ∀ j (s : ChordInterval),
      u.map (stripParameter z.val.1, chordParameter z.val.2) ≠
        (v j).map (s, chordParameter z.val.2)} := by
  let : BaireSpace openStrip :=
    (isOpen_Ioo.preimage continuous_snd : IsOpen openStrip).baireSpace
  let q (z : openStrip) := (stripParameter z.val.1, chordParameter z.val.2)
  have hq : Continuous q :=
    (continuous_stripParameter.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_projIcc.comp (continuous_snd.comp continuous_subtype_val))
  apply isOpen_dense_no_compactSlice_companions u.map (fun j ↦ (v j).map) q hq
  · intro j n
    apply Subtype.dense_iff.mpr
    have hd := nativeStrip_noComparisonPartner_dense hform i r σ hU hi hr hiU hleft
      u (v j) (hv j) (hnot j)
    refine hd.trans (closure_mono ?_)
    intro z hz
    refine ⟨⟨z, hz.1⟩, ?_, rfl⟩
    intro s _
    exact (hz.2 s).symm
  · intro j d
    apply Subtype.dense_iff.mpr
    have hd := nativeStrip_noChord_dense hform i r σ hU hi hr hiU hleft
      u hu (if d then a j else b j)
    refine hd.trans (closure_mono ?_)
    intro z hz
    refine ⟨⟨z, hz.1⟩, ?_, rfl⟩
    cases d
    · change u.map (q ⟨z, hz.1⟩) ≠ (v j).map (chordStart, chordParameter z.2)
      rw [(v j).atOutput]
      exact hz.2
    · change u.map (q ⟨z, hz.1⟩) ≠ (v j).map (chordFinish, chordParameter z.2)
      rw [(v j).atInput]
      exact hz.2

end JainFirst.Floer.V4
