module

public import JainFirst.Floer.V4.PairExistence.SpatialSpliceCoefficientAssembly

/-! The original component backgrounds and the middle near-chord
first jets form one bounded background for the actual whole-strip section. -/

public noncomputable section

open Function Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff

namespace JainFirst.Floer.V4

open TauCeti.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {X Y Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [ProperSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]

local notation "Point" => (ℝ × ℝ)
local notation "Feature" => (X × Y × Z × ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1

private theorem spatialSpliceExteriorWeight_mem_Icc (side : Bool) (s : ℝ) :
    spatialSpliceExteriorWeight side s ∈ Width := by
  unfold spatialSpliceExteriorWeight
  exact ⟨pregluingCutoff_nonneg _,pregluingCutoff_le_one _⟩

/-- The literal finite feature data used by the two exterior coefficients,
the middle coefficient and their exact overlap weights. -/
def spatialSpliceWholeBackground (left : Point →ᵇ X) (right : Point →ᵇ Y)
    (middle : Point →ᵇ Z) (ℓ : ℝ) : Point →ᵇ Feature := by
  let b (z : Point) : Feature :=
    (left (z+(ℓ,0)),right (z-(ℓ,0)),middle z,
      spatialSpliceExteriorWeight false z.1,spatialSpliceExteriorWeight true z.1)
  have hc : Continuous b :=
    (left.continuous.comp (continuous_id.add continuous_const)).prodMk
      ((right.continuous.comp (continuous_id.sub continuous_const)).prodMk
        (middle.continuous.prodMk
          (((contDiff_spatialSpliceExteriorWeight false).continuous.comp continuous_fst).prodMk
            ((contDiff_spatialSpliceExteriorWeight true).continuous.comp continuous_fst))))
  let K : Set Feature := closure (range left) ×ˢ closure (range right) ×ˢ
    closure (range middle) ×ˢ Width ×ˢ Width
  have hK : IsCompact K := left.isBounded_range.isCompact_closure.prod
    (right.isBounded_range.isCompact_closure.prod
      (middle.isBounded_range.isCompact_closure.prod (isCompact_Icc.prod isCompact_Icc)))
  have hb (z : Point) : b z ∈ K :=
    ⟨subset_closure (mem_range_self _),subset_closure (mem_range_self _),
      subset_closure (mem_range_self _),spatialSpliceExteriorWeight_mem_Icc false z.1,
      spatialSpliceExteriorWeight_mem_Icc true z.1⟩
  have hBound := hK.isBounded.exists_norm_le
  exact BoundedContinuousFunction.ofNormedAddCommGroup b hc (Classical.choose hBound)
    (fun z ↦ Classical.choose_spec hBound _ (hb z))

set_option linter.unusedSectionVars false in
theorem spatialSpliceWholeBackground_apply (left : Point →ᵇ X) (right : Point →ᵇ Y)
    (middle : Point →ᵇ Z) (ℓ : ℝ) (z : Point) :
    spatialSpliceWholeBackground left right middle ℓ z =
      (left (z+(ℓ,0)),right (z-(ℓ,0)),middle z,
        spatialSpliceExteriorWeight false z.1,spatialSpliceExteriorWeight true z.1) := by
  unfold spatialSpliceWholeBackground
  rfl

/-- The exact feature map is jointly smooth on the physical open strip
when the three translated profiles are. -/
theorem contDiffOn_spatialSpliceWholeBackground
    (left : Point →ᵇ X) (right : Point →ᵇ Y) (mid : Point →ᵇ Z) (ℓ : ℝ)
    (hl : ContDiffOn ℝ ∞ (left : Point → X) Floer.openStrip)
    (hr : ContDiffOn ℝ ∞ (right : Point → Y) Floer.openStrip)
    (hm : ContDiffOn ℝ ∞ (mid : Point → Z) Floer.openStrip) :
    ContDiffOn ℝ ∞ (spatialSpliceWholeBackground left right mid ℓ : Point → Feature) Floer.openStrip := by
  have hL : ContDiffOn ℝ ∞ (fun z : Point ↦ left (z+(ℓ,0))) Floer.openStrip := by
    apply hl.comp (contDiff_id.add contDiff_const).contDiffOn
    intro z hz
    change (z+(ℓ,0)).2 ∈ Ioo (0 : ℝ) 1
    rwa [Prod.snd_add,add_zero]
  have hR : ContDiffOn ℝ ∞ (fun z : Point ↦ right (z-(ℓ,0))) Floer.openStrip := by
    apply hr.comp (contDiff_id.sub contDiff_const).contDiffOn
    intro z hz
    change (z-(ℓ,0)).2 ∈ Ioo (0 : ℝ) 1
    rwa [Prod.snd_sub,sub_zero]
  have hc := hL.prodMk (hR.prodMk (hm.prodMk
    (((contDiff_spatialSpliceExteriorWeight false).comp contDiff_fst).contDiffOn.prodMk
      ((contDiff_spatialSpliceExteriorWeight true).comp contDiff_fst).contDiffOn)))
  exact hc.congr (fun z _ ↦ spatialSpliceWholeBackground_apply left right mid ℓ z)

/-- A fixed compact region for each actual background gives a fixed
compact region for the entire closed range of the whole feature map. -/
theorem spatialSpliceWholeBackground_closure_range
    (left : Point →ᵇ X) (right : Point →ᵇ Y) (middle : Point →ᵇ Z) (ℓ : ℝ)
    {K₀ : Set X} {K₁ : Set Y} {K₂ : Set Z} (hK₀ : IsClosed K₀) (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂)
    (h₀ : range left ⊆ K₀) (h₁ : range right ⊆ K₁) (h₂ : range middle ⊆ K₂) :
    closure (range (spatialSpliceWholeBackground left right middle ℓ)) ⊆
      K₀ ×ˢ K₁ ×ˢ K₂ ×ˢ Width ×ˢ Width := by
  apply closure_minimal _ (hK₀.prod (hK₁.prod (hK₂.prod (isClosed_Icc.prod isClosed_Icc))))
  rintro _ ⟨z,rfl⟩
  rw [spatialSpliceWholeBackground_apply]
  exact ⟨h₀ (mem_range_self _),h₁ (mem_range_self _),h₂ (mem_range_self _),
    spatialSpliceExteriorWeight_mem_Icc false z.1,spatialSpliceExteriorWeight_mem_Icc true z.1⟩

end JainFirst.Floer.V4
