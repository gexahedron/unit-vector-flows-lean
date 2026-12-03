module

public import JainFirst.Pairwise.CobordismFixedBoundaryAmbientFrame
public import JainFirst.Pairwise.CobordismFixedBoundaryCarriers

/-!
# The literal weighted value chart for ordinary cylindrical cobordism strips

The lower edge is the selected planar curve times the selected moved
compact brane. The upper edge is the actual cylindrical trace times the
remaining chosen brane. Here the frame is constructed from the actual
strip, not assumed, and the zero-Hamiltonian chords are the literal
constant end paths. This module does not assert Fredholm regularity.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer GraphTrace NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "S²" => UnitSphere
local notation "R²" => (EuclideanSpace ℝ (Fin 2))
local notation "Iᶜ" => 𝓘(ℝ, ℂ)
local notation "Iₚ" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => (ModelWithCorners.prod Iᶜ Iₚ)
local notation "Iᵥ" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (D : Type) [Fintype D]

local notation "Rest" => (D → S²)
local notation "Target" => CobordismFixedBoundaryAmbient Rest
local notation "Iᵣ" => (sphereProductModel D)
local notation "Iₘ" => (ModelWithCorners.prod Iₜ Iᵣ)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "W" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))

/-- The actual smooth embedding of the planar and sphere ambient product
in its standard finite-dimensional real vector space. -/
def cobordismFixedBoundary_fullAmbientInclusion : SmoothEmbedding Iₘ 𝓘(ℝ, W) ∞ Target W :=
  cobordismFixedBoundary_prodAmbient
    (cobordismFixedBoundary_prodAmbient (SmoothEmbedding.id (I := Iᶜ))
      (cobordismFixedBoundary_prodAmbient cobordismFixedBoundary_sphereInclusion
        cobordismFixedBoundary_sphereInclusion))
    (cobordismFixedBoundary_sphereProductInclusion D)

/-- The literal native compactified strip determines one compact,
physically smooth ambient frame on the full planar-times-round target. -/
theorem exists_cobordismFixedBoundary_fullAmbientFrame (u : C(Square, Target))
    (hu : ContMDiffOn 𝓘(ℝ, Point) Iₘ ∞ (stripMap u) closedStrip) :
    Nonempty (CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) u) := by
  let c : C(Square, ℂ) := ⟨fun q ↦ (u q).1.1, u.continuous.fst.fst⟩
  let u₀ : C(Square, S²) := ⟨fun q ↦ (u q).1.2.1, u.continuous.fst.snd.fst⟩
  let u₁ : C(Square, S²) := ⟨fun q ↦ (u q).1.2.2, u.continuous.fst.snd.snd⟩
  let v : C(Square, Rest) := ⟨fun q ↦ (u q).2, u.continuous.snd⟩
  have h₀ : ContMDiffOn 𝓘(ℝ, Point) (𝓡 2) ∞ (stripMap u₀) closedStrip :=
    fun z hz ↦ (hu z hz).fst.snd.fst
  have h₁ : ContMDiffOn 𝓘(ℝ, Point) (𝓡 2) ∞ (stripMap u₁) closedStrip :=
    fun z hz ↦ (hu z hz).fst.snd.snd
  have hv : ContMDiffOn 𝓘(ℝ, Point) Iᵣ ∞ (stripMap v) closedStrip :=
    fun z hz ↦ (hu z hz).snd
  obtain ⟨f₀⟩ := exists_cobordismFixedBoundary_sphereFrame u₀ h₀
  obtain ⟨f₁⟩ := exists_cobordismFixedBoundary_sphereFrame u₁ h₁
  obtain ⟨g⟩ := exists_cobordismFixedBoundary_sphereProductFrame D v hv
  let f := ((cobordismFixedBoundary_complexFrame c).prodMap (f₀.prodMap f₁)).prodMap g
  have h : (c.prodMk (u₀.prodMk u₁)).prodMk v = u := by
    apply ContinuousMap.ext
    intro q
    rfl
  rw [← h]
  exact ⟨f⟩

section Actual

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance : IsManifold Iᵥ ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
  (P' : SmoothEmbedding I₀ (ModelWithCorners.prod Iₚ (sphereProductModel D)) ∞
    N₀ ((UnitSphere × UnitSphere) × (D → UnitSphere)))
  (Q : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere))
  {form : SmoothTwoForm (ModelWithCorners.prod Iₜ (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))} (A : StripData form)
  {input output : HamiltonianChord A
    (cobordismFixedBoundaryLower σ (range P')) (cobordismFixedBoundaryUpper hR (range Q))}

/-- For one actual zero-H cross-fibre strip, construct the native weighted
value chart with the literal boundaries, fixed constant ends, and exact
centre frame. The trace planes are the actual pulled-back tangent images.
There is no assumed chart, Fredholm, index, or surjectivity premise. -/
theorem exists_cobordismFixedBoundary_literalWeightedChart
    (hA : ∀ t x, A.hamiltonian (t, x) = 0)
    (u : Strip A input output)
    (hCross : (input.val chordStart).1.1 ≠ (output.val chordStart).1.1)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    let j₀ := cobordismFixedBoundaryLowerEmbedding hσ P'
    let j₁ := cobordismFixedBoundaryUpperEmbedding hR Q
    let h₀ : ∀ s, u.map (s, chordStart) ∈ range j₀ :=
      fun s ↦ (cobordismFixedBoundaryLowerEmbedding_range hσ P').symm ▸ u.atLower s
    let h₁ : ∀ s, u.map (s, chordFinish) ∈ range j₁ :=
      fun s ↦ (cobordismFixedBoundaryUpperEmbedding_range hR Q).symm ▸ u.atUpper s
    u.Nonstationary ∧
    ∃ (e : ∀ q : Square, Fibre ≃L[ℝ] TangentSpace Iₘ (u.map q))
      (S : SpatialStripTube Iₘ (M := Target) δ (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map e h₀ h₁)),
      S.map 0 = u.map ∧
      (∀ w a (h0 : (0 : Fibre) ∈ ball 0 S.radius),
        ((S.tube_frame w 0 h0).symm a : Fibre) = (e (stripParameter w.1, chordParameter w.2) a : Fibre)) ∧
      (∀ b t, S.map b (chordStart, t) = output.val chordStart ∧
        S.map b (chordFinish, t) = input.val chordStart) ∧
      (∀ b ∈ S.region, ∀ s, S.map b (stripParameter s, chordStart) ∈ cobordismFixedBoundaryLower σ (range P') ∧
        S.map b (stripParameter s, chordFinish) ∈ cobordismFixedBoundaryUpper hR (range Q)) := by
  dsimp only
  refine ⟨cobordismFixedBoundary_crossFibre_nonstationary hR σ (range P') (range Q) A hA u hCross, ?_⟩
  obtain ⟨F⟩ := exists_cobordismFixedBoundary_fullAmbientFrame D u.map u.smooth
  let j₀ := cobordismFixedBoundaryLowerEmbedding hσ P'
  let j₁ := cobordismFixedBoundaryUpperEmbedding hR Q
  have h₀ (s : ChordInterval) : u.map (s, chordStart) ∈ range j₀ :=
    (cobordismFixedBoundaryLowerEmbedding_range hσ P').symm ▸ u.atLower s
  have h₁ (s : ChordInterval) : u.map (s, chordFinish) ∈ range j₁ :=
    (cobordismFixedBoundaryUpperEmbedding_range hR Q).symm ▸ u.atUpper s
  obtain ⟨S, hMap, hFrame, hEnds, hSide⟩ := exists_cobordismFixedBoundary_nativeWeightedTube
    (cobordismFixedBoundary_fullAmbientInclusion D) j₀ j₁ u.map F.matrix F.frame F.matrix_eq
    h₀ h₁ u.smooth F.matrix_smooth δ hδ
  have hLiteralEnds := cobordismFixedBoundary_actual_end_faces hR σ (range P') (range Q) A hA u
  refine ⟨F.frame, S, hMap, hFrame, fun b t ↦
    ⟨(hEnds b t).1.trans (hLiteralEnds.1 t), (hEnds b t).2.trans (hLiteralEnds.2 t)⟩, ?_⟩
  intro b hb s
  exact ⟨(cobordismFixedBoundaryLowerEmbedding_range hσ P').subset (hSide b hb s).1,
    (cobordismFixedBoundaryUpperEmbedding_range hR Q).subset (hSide b hb s).2⟩

end Actual
end JainFirst.Pairwise
