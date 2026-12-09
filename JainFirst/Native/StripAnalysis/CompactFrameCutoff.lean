module

public import JainFirst.Native.StripAnalysis.LocalFrameRestriction
public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import all JainFirst.Native.StripAnalysis.FibreCutoff

/-! Compact scalar multipliers of an actual local transverse frame.
The read coefficient carries the original scalar and its insertion guard is
one near that coefficient's support. -/

public noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace JainFirst.Native.StripAnalysis

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- A smooth scalar supported in an ambient open set permits multiplication
by a coefficient specified smoothly within the original source. -/
theorem contDiffOn_smul_of_tsupport_subset_open
    {X W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U s : Set X} (hU : IsOpen U) {χ : X → ℝ}
    (hχ : ContDiffOn ℝ ∞ χ s) (hχU : tsupport χ ⊆ U) {A : X → W}
    (hA : ContDiffOn ℝ ∞ A (U ∩ s)) :
    ContDiffOn ℝ ∞ (fun z ↦ χ z • A z) s := by
  intro z hz
  by_cases hzU : z ∈ U
  · have hN : U ∩ s ∈ 𝓝[s] z :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hzU)) self_mem_nhdsWithin
    exact (hχ z hz).smul ((hA z ⟨hzU,hz⟩).mono_of_mem_nhdsWithin hN)
  · have hz' : z ∉ tsupport χ := fun h ↦ hzU (hχU h)
    apply ContDiffAt.contDiffWithinAt
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz'] with y hy
    change χ y • A y = 0
    rw [image_eq_zero_of_notMem_tsupport hy,zero_smul]

namespace StripTransverseLocalFrame

local notation "Point" => (ℝ × ℝ)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P : Bool → ℝ → Submodule ℝ V} {J : Point → V →L[ℝ] V} {κ : ℝ}

/-- The compact source scalar together with a larger insertion guard in the
same actual frame region. -/
structure CompactCutoff (F : StripTransverseLocalFrame P J κ) (χ : Point → ℝ) where
  sourceCompact : HasCompactSupport χ
  sourceSupport : tsupport χ ⊆ F.region
  guard : Point → ℝ
  guardSmooth : ContDiff ℝ ∞ guard
  guardCompact : HasCompactSupport guard
  guardSupport : tsupport guard ⊆ F.region
  guardOneNear : ∀ z ∈ tsupport χ, guard =ᶠ[𝓝 z] fun _ ↦ 1

theorem nonempty_compactCutoff (F : StripTransverseLocalFrame P J κ)
    {χ : Point → ℝ} (hc : HasCompactSupport χ) (hU : tsupport χ ⊆ F.region) :
    Nonempty (CompactCutoff F χ) := by
  obtain ⟨η,hη,_,hOne,hηc,hηU⟩ :=
    hc.exists_contDiff_cutoff_eventuallyEq_one F.regionOpen hU
  exact ⟨⟨hc,hU,η,hη,hηc,hηU,hOne⟩⟩

namespace CompactCutoff

variable {F : StripTransverseLocalFrame P J κ} {χ : Point → ℝ} (C : CompactCutoff F χ)

/-- The original scalar multiplies the read frame. -/
@[expose] def read (_ : CompactCutoff F χ) : Point → V →L[ℝ] V :=
  fun q ↦ χ q • F.intoModel q

/-- The larger guard multiplies the inverse frame. -/
@[expose] def write : Point → V →L[ℝ] V := fun q ↦ C.guard q • F.outOfModel q

theorem read_tsupport_subset_source : tsupport C.read ⊆ tsupport χ :=
  cutoff_mul_tsupport_subset χ F.intoModel

theorem read_tsupport_subset : tsupport C.read ⊆ F.region :=
  C.read_tsupport_subset_source.trans C.sourceSupport

theorem write_tsupport_subset : tsupport C.write ⊆ F.region :=
  (cutoff_mul_tsupport_subset C.guard F.outOfModel).trans C.guardSupport

theorem read_compactSupport : HasCompactSupport C.read :=
  hasCompactSupport_cutoff_smul C.sourceCompact F.intoModel

theorem write_compactSupport : HasCompactSupport C.write :=
  hasCompactSupport_cutoff_smul C.guardCompact F.outOfModel

theorem guard_one_near_read {q : Point} (hq : q ∈ tsupport C.read) :
    C.guard =ᶠ[𝓝 q] fun _ ↦ 1 :=
  C.guardOneNear q (C.read_tsupport_subset_source hq)

theorem read_contDiffOn (hχ : ContDiffOn ℝ ∞ χ closedStrip) :
    ContDiffOn ℝ ∞ C.read closedStrip :=
  contDiffOn_smul_of_tsupport_subset_open F.regionOpen hχ C.sourceSupport F.intoSmooth

theorem write_contDiffOn : ContDiffOn ℝ ∞ C.write closedStrip :=
  contDiffOn_closedStrip_cutoff_smul F.regionOpen C.guardSmooth C.guardSupport F.outSmooth

theorem read_contDiff (hRegion : F.region ⊆ closedStrip) (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ C.read :=
  contDiffOn_univ.mp (contDiffOn_smul_of_tsupport_subset_open F.regionOpen hχ.contDiffOn
    C.sourceSupport (F.intoSmooth.mono (fun _ hq ↦ ⟨hq.1,hRegion hq.1⟩)))

theorem write_contDiff (hRegion : F.region ⊆ closedStrip) :
    ContDiff ℝ ∞ C.write :=
  contDiffOn_univ.mp (contDiffOn_smul_of_tsupport_subset_open F.regionOpen C.guardSmooth.contDiffOn
    C.guardSupport (F.outSmooth.mono (fun _ hq ↦ ⟨hq.1,hRegion hq.1⟩)))

theorem read_preserves_trace (s : ℝ) :
    MapsTo (C.read (s,0)) (P false s) F.model.lowerPlane ∧
      MapsTo (C.read (s,1)) (P true s) F.model.upperPlane :=
  ⟨cutoff_maps_plane χ F.intoModel C.sourceSupport (s,0) _ _ (F.intoPlanes s).1,
    cutoff_maps_plane χ F.intoModel C.sourceSupport (s,1) _ _ (F.intoPlanes s).2⟩

theorem write_preserves_trace (s : ℝ) :
    MapsTo (C.write (s,0)) F.model.lowerPlane (P false s) ∧
      MapsTo (C.write (s,1)) F.model.upperPlane (P true s) :=
  ⟨cutoff_maps_plane C.guard F.outOfModel C.guardSupport (s,0) _ _ (F.outPlanes s).1,
    cutoff_maps_plane C.guard F.outOfModel C.guardSupport (s,1) _ _ (F.outPlanes s).2⟩

theorem read_intertwines {q : Point} (hq : q ∈ closedStrip) (v : V) :
    F.model.principal q (C.read q v) = C.read q (J q v) := by
  change F.model.principal q (χ q • F.intoModel q v) = χ q • F.intoModel q (J q v)
  by_cases hχ : χ q = 0
  · simp only [hχ,zero_smul,map_zero]
  have hqF : q ∈ F.region ∩ closedStrip := ⟨C.sourceSupport (subset_tsupport χ hχ),hq⟩
  rw [map_smul,F.principal q hqF v]

theorem write_intertwines {q : Point} (hq : q ∈ closedStrip) (v : V) :
    J q (C.write q v) = C.write q (F.model.principal q v) := by
  change J q (C.guard q • F.outOfModel q v) = C.guard q • F.outOfModel q (F.model.principal q v)
  by_cases hη : C.guard q = 0
  · simp only [hη,zero_smul,map_zero]
  have hqF : q ∈ F.region ∩ closedStrip := ⟨C.guardSupport (subset_tsupport C.guard hη),hq⟩
  have hp := F.principal q hqF (F.outOfModel q v)
  rw [(F.inverse q hqF).2 v] at hp
  have hi : J q (F.outOfModel q v) = F.outOfModel q (F.model.principal q v) := calc
    _ = F.outOfModel q (F.intoModel q (J q (F.outOfModel q v))) :=
      ((F.inverse q hqF).1 _).symm
    _ = _ := congrArg (fun x : V ↦ F.outOfModel q x) hp.symm
  rw [map_smul,hi]

/-- The physical scalar is carried once in the round trip. -/
theorem write_read {q : Point} (hq : q ∈ closedStrip) (v : V) :
    C.write q (C.read q v) = χ q • v := by
  change C.guard q • F.outOfModel q (χ q • F.intoModel q v) = _
  by_cases hχ : χ q = 0
  · simp only [hχ,zero_smul,map_zero,smul_zero]
  have hs := subset_tsupport χ hχ
  have hqF : q ∈ F.region ∩ closedStrip := ⟨C.sourceSupport hs,hq⟩
  have hη : C.guard q = 1 := (C.guardOneNear q hs).self_of_nhds
  rw [hη,one_smul,map_smul,(F.inverse q hqF).1 v]

end CompactCutoff
end StripTransverseLocalFrame
end JainFirst.Native.StripAnalysis
