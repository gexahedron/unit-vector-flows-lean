module

public import JainFirst.StripRegularityCokernel
public import JainFirst.Native.BlockF3Parameters
import all JainFirst.StripRegularPoints

/-!
# Regular strip points in the available target region

The dense regular-point theorem is restricted to the open part of the strip
whose image avoids the closed frozen neighbourhood. A single point outside
that neighbourhood gives a nonempty open region of regular injective points.
The target-time map has the neighbourhood-comap injectivity required by the
supported variation theorem. The equation here has zero Hamiltonian.

For a geometric strip the remaining escape input is the local-exactness
argument excluding strips contained in the frozen neighbourhood. This file
does not assume or assert an explicit classification of mixed strips.
-/

public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff

namespace JainFirst.Native.Slice.Block.F3

open JainFirst.UREG

set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]
  {u : ℝ × ℝ → V} {xm xp : ℝ → V} {T : Set ℝ}

/-- The source region in which a compatible perturbation is permitted. -/
def freeStripRegion (u : ℝ × ℝ → V) (T : Set ℝ) (U : Set V) : Set (ℝ × ℝ) :=
  (univ ×ˢ T) ∩ u ⁻¹' Uᶜ

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Avoidance of a closed target neighbourhood is open in the source strip. -/
theorem isOpen_freeStripRegion (hT : IsOpen T) {U : Set V} (hU : IsClosed U)
    (hu : ContinuousOn u (univ ×ˢ T)) : IsOpen (freeStripRegion u T U) := by
  exact hu.isOpen_inter_preimage (isOpen_univ.prod hT) hU.isOpen_compl

set_option linter.unusedSectionVars false in
/-- Dense regular points remain dense after restriction to the available open region. -/
theorem freeStripRegion_subset_closure_regular (hT : IsOpen T) {U : Set V}
    (hU : IsClosed U) (hu : ContinuousOn u (univ ×ˢ T))
    (hdense : univ ×ˢ T ⊆ closure (univ ×ˢ T ∩ regularPoints u xm xp)) :
    freeStripRegion u T U ⊆
      closure (freeStripRegion u T U ∩ regularPoints u xm xp) := by
  intro z hz
  have hfree := isOpen_freeStripRegion hT hU hu
  have h := hfree.closure_inter ⟨hdense hz.1, hz⟩
  apply closure_mono _ h
  rintro y ⟨hreg, hy⟩
  exact ⟨hy, hreg.2⟩

/-- A strip which reaches the available target region has an injective regular point there. -/
theorem exists_regularPoint_outside (hT : IsOpen T) {U : Set V}
    (hU : IsClosed U) (hu : ContinuousOn u (univ ×ˢ T))
    (hdense : univ ×ˢ T ⊆ closure (univ ×ˢ T ∩ regularPoints u xm xp))
    (hescape : ∃ z ∈ univ ×ˢ T, u z ∉ U) :
    ∃ z, z ∈ univ ×ˢ T ∧ u z ∉ U ∧ z ∈ regularPoints u xm xp := by
  obtain ⟨z, hz, hzu⟩ := hescape
  have hzfree : z ∈ freeStripRegion u T U := ⟨hz, hzu⟩
  have hc := freeStripRegion_subset_closure_regular hT hU hu hdense hzfree
  obtain ⟨y, _, hy⟩ := mem_closure_iff.1 hc (freeStripRegion u T U)
    (isOpen_freeStripRegion hT hU hu) hzfree
  exact ⟨y, hy.1.1, hy.1.2, hy.2⟩

/-- The free regular points form a nonempty open set when the strip escapes.
Uniform end limits supply openness; no restriction on the integer index occurs. -/
theorem free_regularPoints_open_nonempty (hT : IsOpen T) {U : Set V}
    (hU : IsClosed U) (hu : ContDiffOn ℝ 1 u (univ ×ˢ T))
    (hxm : ContinuousOn xm T) (hxp : ContinuousOn xp T)
    (hm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot T)
    (hp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop T)
    (hdense : univ ×ˢ T ⊆ closure (univ ×ˢ T ∩ regularPoints u xm xp))
    (hescape : ∃ z ∈ univ ×ˢ T, u z ∉ U) :
    IsOpen (freeStripRegion u T U ∩ regularPoints u xm xp) ∧
      (freeStripRegion u T U ∩ regularPoints u xm xp).Nonempty := by
  have hopen := (isOpen_freeStripRegion hT hU hu.continuousOn).inter
    (isOpen_univ_prod_inter_regularPoints hT hu hxm hxp hm hp)
  have heq : freeStripRegion u T U ∩ (univ ×ˢ T ∩ regularPoints u xm xp) =
      freeStripRegion u T U ∩ regularPoints u xm xp := by
    ext z
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, h.1.1, h.2⟩⟩
  rw [heq] at hopen
  obtain ⟨z, hz, hzu, hreg⟩ := exists_regularPoint_outside hT hU hu.continuousOn hdense hescape
  exact ⟨hopen, z, ⟨hz, hzu⟩, hreg⟩

/-- The zero-Hamiltonian equation makes the transverse derivative nonzero at each
regular point, as required by a compatible target-time variation. -/
theorem transverseDerivative_ne_zero {σ : SymplecticForm V}
    {J : ℝ → V → V →L[ℝ] V}
    (heq : ∀ z ∈ univ ×ˢ T,
      σ.floerOperator (fun z x ↦ J z.2 x) (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z = 0)
    {z : ℝ × ℝ} (hz : z ∈ univ ×ˢ T) (hreg : z ∈ regularPoints u xm xp) :
    fderiv ℝ u z stdComplexLineImag ≠ 0 := by
  intro hzero
  apply (mem_regularPoints.1 hreg).1
  simpa [SymplecticForm.floerOperator_def, hzero] using heq z hz

end JainFirst.Native.Slice.Block.F3
