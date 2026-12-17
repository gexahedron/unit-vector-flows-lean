module

public import JainFirst.StripCapsChart
public import JainFirst.StripRelativeClass
import all JainFirst.StripCapsChart

/-!
# Joining two smooth caps to a strip window

Three overlapping constant portions allow two radial caps and a reparametrized strip window
to be joined smoothly. No theorem about matching infinitely many derivatives is needed at
the two joins. Smooth ambient boundary curves lift to smooth curves in embedded labels.
-/

public noncomputable section

open Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "P" => 𝓘(ℝ, ℝ × ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth strip window with constant portions before and after its two end slices. -/
def stripCapsWindow (u : ℝ × ℝ → M) (a b : ℝ) (z : ℝ × ℝ) : M :=
  u (a + (b - a) * Real.smoothTransition (6 * z.1 - 5 / 2), Real.smoothTransition z.2)

/-- The plane map formed from a left cap, a strip window, and a reversed right cap. -/
def stripCapsJoin (u cm cp : ℝ × ℝ → M) (a b : ℝ) (z : ℝ × ℝ) : M :=
  if z.1 ≤ 1 / 3 then cm (6 * z.1, z.2) else
    if z.1 ≤ 2 / 3 then stripCapsWindow u a b z else cp (6 * (1 - z.1), z.2)

private theorem contMDiff_stripCapsWindow {u : ℝ × ℝ → M} {a b : ℝ}
    (hu : ContMDiffOn P I ∞ u S) : ContMDiff P I ∞ (stripCapsWindow u a b) := by
  have hparam : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦
      (a + (b - a) * Real.smoothTransition (6 * z.1 - 5 / 2),
        Real.smoothTransition z.2)) := by fun_prop
  exact hu.comp_contMDiff hparam.contMDiff fun z ↦
    ⟨mem_univ _, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The cap-window join is smooth when the caps are smooth and constant in the radial
direction beyond their attaching sides. -/
theorem contMDiff_stripCapsJoin {u cm cp : ℝ × ℝ → M} {a b : ℝ}
    (hu : ContMDiffOn P I ∞ u S) (hm : ContMDiff P I ∞ cm) (hp : ContMDiff P I ∞ cp)
    (hm₁ : ∀ r, 1 ≤ r → ∀ t, cm (r, t) = u (a, Real.smoothTransition t))
    (hp₁ : ∀ r, 1 ≤ r → ∀ t, cp (r, t) = u (b, Real.smoothTransition t)) :
    ContMDiff P I ∞ (stripCapsJoin u cm cp a b) := by
  let fm := fun z : ℝ × ℝ ↦ cm (6 * z.1, z.2)
  let fp := fun z : ℝ × ℝ ↦ cp (6 * (1 - z.1), z.2)
  let fw := stripCapsWindow u a b
  let A : Set (ℝ × ℝ) := {z | z.1 ≤ 1 / 3}
  let B : Set (ℝ × ℝ) := {z | z.1 ≤ 2 / 3}
  have hfm : ContMDiff P I ∞ fm :=
    hm.comp (show ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ (6 * z.1, z.2)) by fun_prop).contMDiff
  have hfp : ContMDiff P I ∞ fp :=
    hp.comp (show ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ (6 * (1 - z.1), z.2)) by
      fun_prop).contMDiff
  have hfw := contMDiff_stripCapsWindow hu (a := a) (b := b)
  have hwp : ∀ z ∈ frontier B, fw =ᶠ[𝓝 z] fp := by
    intro z hz
    have hz₁ : z.1 = (2 / 3 : ℝ) :=
      frontier_le_subset_eq continuous_fst continuous_const hz
    have hN : {w : ℝ × ℝ | 7 / 12 < w.1 ∧ w.1 < 5 / 6} ∈ 𝓝 z :=
      (isOpen_lt continuous_const continuous_fst |>.inter
        (isOpen_lt continuous_fst continuous_const)).mem_nhds (by
          change 7 / 12 < z.1 ∧ z.1 < 5 / 6
          rw [hz₁]
          norm_num)
    filter_upwards [hN] with w hw
    change u (a + (b - a) * Real.smoothTransition (6 * w.1 - 5 / 2),
      Real.smoothTransition w.2) = cp (6 * (1 - w.1), w.2)
    rw [Real.smoothTransition.one_of_one_le (x := 6 * w.1 - 5 / 2)
      (by linarith [hw.1]), mul_one,
      show a + (b - a) = b by ring, hp₁ _ (by linarith [hw.2])]
  have hwmp : ∀ z ∈ frontier A, fm =ᶠ[𝓝 z] (B.piecewise fw fp) := by
    intro z hz
    have hz₁ : z.1 = (1 / 3 : ℝ) :=
      frontier_le_subset_eq continuous_fst continuous_const hz
    have hN : {w : ℝ × ℝ | 1 / 6 < w.1 ∧ w.1 < 5 / 12} ∈ 𝓝 z :=
      (isOpen_lt continuous_const continuous_fst |>.inter
        (isOpen_lt continuous_fst continuous_const)).mem_nhds (by
          change 1 / 6 < z.1 ∧ z.1 < 5 / 12
          rw [hz₁]
          norm_num)
    filter_upwards [hN] with w hw
    rw [Set.piecewise_eq_of_mem B fw fp (by dsimp [B]; linarith [hw.2])]
    change cm (6 * w.1, w.2) = u
      (a + (b - a) * Real.smoothTransition (6 * w.1 - 5 / 2), Real.smoothTransition w.2)
    rw [hm₁ _ (by linarith [hw.1]),
      Real.smoothTransition.zero_of_nonpos (x := 6 * w.1 - 5 / 2)
        (by linarith [hw.2]), mul_zero, add_zero]
  exact hfm.piecewise (hfw.piecewise hfp hwp) hwmp

section Labelled

variable {F H' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  {L : Fin 2 → Set M} [∀ j, ChartedSpace H' (L j)] {xm xp : M}

/-- Two smooth caps with labelled boundary curves give an actual smooth labelled square.
All cap assumptions are geometric properties of maps of the plane; the intrinsic smoothness
of the two side curves follows from the smooth embeddings of the labels. -/
def smoothLabelledSquare_of_stripCaps
    (hL : ∀ j, IsSmoothEmbedding I' I ∞ (Subtype.val : L j → M))
    {u cm cp : ℝ × ℝ → M} {a b : ℝ}
    (hu : ContMDiffOn P I ∞ u S) (hm : ContMDiff P I ∞ cm) (hp : ContMDiff P I ∞ cp)
    (hb₀ : ∀ s, u (s, 0) ∈ L 0) (hb₁ : ∀ s, u (s, 1) ∈ L 1)
    (hm₀ : ∀ t, cm (0, t) = xm) (hp₀ : ∀ t, cp (0, t) = xp)
    (hm₁ : ∀ r, 1 ≤ r → ∀ t, cm (r, t) = u (a, Real.smoothTransition t))
    (hp₁ : ∀ r, 1 ≤ r → ∀ t, cp (r, t) = u (b, Real.smoothTransition t))
    (hmb : ∀ r, cm (r, 0) ∈ L 0) (hmt : ∀ r, cm (r, 1) ∈ L 1)
    (hpb : ∀ r, cp (r, 0) ∈ L 0) (hpt : ∀ r, cp (r, 1) ∈ L 1) :
    SmoothLabelledSquare I I' L xm xp := by
  let W := stripCapsJoin u cm cp a b
  have hW : ContMDiff P I ∞ W := contMDiff_stripCapsJoin hu hm hp hm₁ hp₁
  have hbottom (s : ℝ) : W (s, 0) ∈ L 0 := by
    dsimp [W, stripCapsJoin]
    split_ifs
    · exact hmb _
    · simpa [stripCapsWindow] using hb₀
        (a + (b - a) * Real.smoothTransition (6 * s - 5 / 2))
    · exact hpb _
  have htop (s : ℝ) : W (s, 1) ∈ L 1 := by
    dsimp [W, stripCapsJoin]
    split_ifs
    · exact hmt _
    · simpa [stripCapsWindow] using hb₁
        (a + (b - a) * Real.smoothTransition (6 * s - 5 / 2))
    · exact hpt _
  let w : LabelledSquare L xm xp :=
    { toContinuousMap := ⟨fun p ↦ W (p.1, p.2),
        hW.continuous.comp (continuous_subtype_val.prodMap continuous_subtype_val)⟩
      mem_bottom := fun s ↦ hbottom s
      mem_top := fun s ↦ htop s
      apply_left := by intro t; simpa [W, stripCapsJoin] using hm₀ t
      apply_right := by
        intro t
        norm_num [W, stripCapsJoin]
        exact hp₀ t }
  have hcurve (t : ℝ) : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun s : ℝ ↦ W (s, t)) :=
    hW.comp (show ContDiff ℝ ∞ (fun s : ℝ ↦ (s, t)) from
      contDiff_id.prodMk contDiff_const).contMDiff
  exact
    { toLabelledSquare := w
      map := W
      domain := univ
      isOpen_domain := isOpen_univ
      unitSquare_subset := subset_univ _
      contMDiffOn_map := hW.contMDiffOn
      apply_eq := fun _ ↦ rfl
      bottomCurve := fun s ↦ ⟨W (s, 0), hbottom s⟩
      bottomDomain := univ
      isOpen_bottomDomain := isOpen_univ
      Icc_subset_bottomDomain := subset_univ _
      contMDiffOn_bottomCurve :=
        (contMDiff_stripCap_labelCurve (hL 0) (hcurve 0) hbottom).contMDiffOn
      bottomCurve_eq := fun _ ↦ rfl
      topCurve := fun s ↦ ⟨W (s, 1), htop s⟩
      topDomain := univ
      isOpen_topDomain := isOpen_univ
      Icc_subset_topDomain := subset_univ _
      contMDiffOn_topCurve :=
        (contMDiff_stripCap_labelCurve (hL 1) (hcurve 1) htop).contMDiffOn
      topCurve_eq := fun _ ↦ rfl }

end Labelled

end JainFirst
