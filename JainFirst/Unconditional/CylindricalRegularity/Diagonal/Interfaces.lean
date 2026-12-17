module

public import JainFirst.Unconditional.CylindricalRegularity.Interfaces
public import JainFirst.Unconditional.CylindricalEndData.Interfaces
public import JainFirst.Pairwise.CobordismFixedBoundaryRetainedProductFrame
public import JainFirst.Pairwise.CobordismFixedBoundaryIncomingPlanarAngleCaps
public import JainFirst.Pairwise.NativeCylindricalDiagonalFibreMaps
public import JainFirst.Pairwise.CylindricalGraphFredholmTangents

/-!
# Statements for `cylindrical-test-curves--diagonal-split-transfer` (survey `dst`, 5 Dec 2026)

**Statements only; nothing here is proved and nothing is assumed.** Plan:
`research/agents/cyl_end_data/diagonal/survey/PLAN.md`. Decisions: consults 021–023
(`blueprint/evidence/cylindrical-{regularity,end-regularity,retyping}-decision.md`).

The action: "For every nonstationary equal-end strip of a member (its planar projection is constant at a crossing on
the lower test graph), identify its realized weighted derivative with the direct sum of the planar scalar operator at
the two transverse boundary lines and the derivative of the corresponding strip of the selected end equation; for
weights below the planar gap, regularity of the end strip gives regularity of the cylindrical strip in a realized
chart."

## The general, reference-independent form (`SplitDiagonalTransfer`)

One zero-Hamiltonian datum `A` on the edge-first target `CobordismFixedBoundaryAmbient (D → S²)` and one zero-Hamiltonian
compact datum `Q` on `Compact = (S² × S²) × (D → S²)`, with exactly the hypotheses that the readback, end-geometry and
end-count actions conclude for a member:

* product structure near the end fibre (`hSplit`, the shape of `ActualFamily.at_end_neighborhood`): on `Z × Compact`,
  `Z ⊆ ℂ` open with `c ∈ Z`, the structure of `A` is `i ⊕ J_Q`;
* zero Hamiltonians (`hA`, `hQ`: `ActualFamily.hamiltonian_zero`, `compactEnd_hamiltonian`);
* the lower brane is the literal graph brane `cobordismFixedBoundaryLowerEmbedding hσ k₀` (`lowerEmbedding`), the
  crossing `c = σ-graph point at y₀` with slope `m = σ'(y₀) < 0` (`crossing_derivatives_neg`);
* the upper brane `j₁` is Lagrangian, contains the horizontal segment through `c` times `range k₁` and meets the fibre
  over `c` exactly in `range k₁` (`horizontalEndEmbedding_mem_upper`, `selected_fibre_eq_compactEnd_range`);
* the strip `u` is the literal fibre insertion of the compact strip `v` (`u.map = insertMap c v.map`: constant
  projection, `…_constant_projection`, and the carrier homeomorphisms `…StripHomeomorph` of the end counts);
* the Fredholm property of `u` in every certified frame at the weight `δ` (`ProductFrameFredholmAt`, the per-strip
  shape of `exists_cobordismFixedBoundary_family_uniform_actualWeightedFredholm`, i.e. of `all-strip-fredholm`).

Conclusion: for `0 < δ < -arctan m` (the planar gap), realized-chart regularity of `v` (compact branes `k₀`, `k₁`)
gives realized-chart regularity of `u` (branes `j₀`, `j₁`) at the same `δ`.

## The packages

* `SameFibreSplit` (new analysis, the long pole): in the certified product frame `F = id ⊕ K` of `u`, every weighted
  section `C` of `A` at `u` has a compact companion `Dc` of `Q` on the compact centre in the frame `K`, at the same
  weight, with `C` Fredholm ⇒ `Dc` Fredholm and `Dc` onto ⇒ `C` onto (planar block invertible below the gap).
* `EndFrameTransport` (new, generic chart transport): a realized regular physical end strip `w` of a datum `P` on
  `Dart E → S²` (vertex brane, end stage brane) has a realized regular compact final-frame image `v`
  (`v = coordinates ∘ φ_{t→1} ∘ w`), with the compact branes `movedLowerEmbedding P` and `compactEndEmbedding`.

## The action over end data, the members and the seed

`EndsDiagonalTransfer a ends Fam` is the action for any parameterized end data `ends p` with cylinder families
`Fam p s` over the generic constructor `endsSharedData a (ends p) s` (the literal compact final frames of
`ends p (endIndex edge s k)`, decision 023): one cap; below it, for every `p` whose end equations are regular
(`EndsRegular (ends p) δ`, the shape of `EndDataRegular`), every diagonal strip of every member is regular in a
realized chart, both profiles, every `b`. Instances:

* `MemberDiagonalTransfer` — `ends = Q.data` for the end family (the action re-typed to the end family);
* the seed — `ends = fun _ : Unit ↦ P a`; `endsSharedData a (P a) s` is definitionally `actualSharedData`, so the
  compiled `CylindricalRegularity.DiagonalTransfer` is this instance (`Assembly.diagonalTransfer_of_packages`).

Packages of the family form: `EndsJointFredholm` (FJ, the joint weighted Fredholm window over `(p, b)`) and
`EndsCorrespondence` (MC, plumbing of proved generic lemmas), with member and seed forms.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CylindricalRegularity.Diagonal

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.NativeCylindricalAdmissible
  JainFirst.Unconditional.CylindricalEndData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

/-! ## The general form -/

local instance diagonalFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Generic

local instance diagonalVec3Fact : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance diagonalSphereManifold : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable (D : Type) [Fintype D]

local instance diagonalRestManifold : IsManifold (sphereProductModel D) ∞ (D → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

local notation "Tgt" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Cpt" => ((UnitSphere × UnitSphere) × (D → UnitSphere))
local notation "IM" => NativeCylindricalAdmissible.Model D
local notation "IK" => (ModelWithCorners.prod (ModelWithCorners.prod (𝓡 2) (𝓡 2)) (sphereProductModel D))
local notation "iM" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "iK" => cobordismFixedBoundary_compactProductInclusion D
local notation "σM" => NativeCylindricalAdmissible.form D
local notation "σK" => NativeCylindricalEdgeFirst.compactForm D
local notation "hσK" => (SmoothTwoForm.IsNondegenerate.prod
    (SmoothTwoForm.IsNondegenerate.prod isSymplectic_sphereAreaForm.isNondegenerate
      isSymplectic_sphereAreaForm.isNondegenerate)
    (SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)))
local notation "side" b:max => (ite (b = true) chordFinish chordStart)
local notation "mid" => stripTransportMidpoint

variable {B₀ H₀ N₀ B₁ H₁ N₁ B₂ H₂ N₂ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] [FiniteDimensional ℝ B₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ B₂ H₂} [I₂.Boundaryless]
  [TopologicalSpace N₂] [ChartedSpace H₂ N₂] [IsManifold I₂ ∞ N₂]

/-- **Product structure near the end fibre** (the shape of `ActualFamily.at_end_neighborhood`): on `Z × Compact` the
structure of `A` is the planar `i` times the compact structure of `Q`, at every real time. -/
def ProductNearFibre (A : StripData σM) (Q : StripData σK) (Z : Set ℂ) : Prop :=
  ∀ (t : ℝ) (z : ℂ), z ∈ Z → ∀ (x : Cpt) (v : TangentSpace IM (((z, x.1), x.2) : Tgt)),
    A.complexStructure.tangentEndomorphism (t, ((z, x.1), x.2)) v =
      ((Complex.I * v.1.1,
        (Q.complexStructure.tangentEndomorphism (t, x) (v.1.2, v.2)).1),
        (Q.complexStructure.tangentEndomorphism (t, x) (v.1.2, v.2)).2)

/-- **The upper brane over the crossing** (the shapes of `horizontalEndEmbedding_mem_upper` and
`selected_fibre_eq_compactEnd_range`): `j₁` contains a horizontal segment through `c` times the compact brane `k₁`, and
its fibre over `c` is exactly `range k₁`. -/
def UpperOverCrossing (j₁ : SmoothEmbedding I₁ IM ∞ N₁ Tgt) (k₁ : SmoothEmbedding I₂ IK ∞ N₂ Cpt) (c : ℂ) :
    Prop :=
  (∃ ε > (0 : ℝ), ∀ x ∈ Ioo (c.re - ε) (c.re + ε), ∀ n : N₂,
    ((((⟨x, c.im⟩ : ℂ), (k₁ n).1), (k₁ n).2) : Tgt) ∈ range j₁) ∧
  ∀ y : Cpt, (((c, y.1), y.2) : Tgt) ∈ range j₁ → y ∈ range k₁

/-- **Weighted Fredholm property of `u` in every certified frame at the weight `δ`** — the per-strip conclusion of
`exists_cobordismFixedBoundary_family_uniform_actualWeightedFredholm` (`all-strip-fredholm`) at one weight of its
window: end readout jets at a rate `r`, and for every frame with the common-form and matrix-profile certificates a
compact tube and a weighted spatial section on the trace planes of that frame, centred at `u`, with zero centre value,
derivative `C.linearization` at the centre, and Fredholm linearization. -/
def ProductFrameFredholmAt (A : StripData σM) (j₀ : SmoothEmbedding (𝓘(ℝ).prod I₀) IM ∞ (ℝ × N₀) Tgt)
    (j₁ : SmoothEmbedding I₁ IM ∞ N₁ Tgt) {L₀ L₁ : Set Tgt} (hRange₀ : range j₀ = L₀)
    (hRange₁ : range j₁ = L₁) {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
    (δ : ℝ) : Prop :=
  ∃ r > (0 : ℝ),
    (∀ d : Bool, CobordismFixedBoundaryEndReadoutJets IM (stripMap u.map) (u.map (side d, mid)) (!d) r) ∧
    ∀ (F : CobordismFixedBoundaryAmbientFrame iM u.map),
      (∀ q v w, (NativeCylindricalAdmissible.form D).eval₂ (u.map q) (F.frame q v) (F.frame q w) =
        (NativeCylindricalAdmissible.form D).eval₂ (u.map (mid, mid)) v w) →
      (∀ d : Bool, CobordismFixedBoundaryMatrixProfile F.matrix d (fun s ↦ Real.exp (-r * |s|))) →
      ∃ (T : CobordismFixedBoundaryCompactTube iM j₀ j₁ u.map F.matrix)
        (C : CobordismFixedBoundarySpatialSectionData A T δ
          (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame
            (fun s ↦ mixedStageCobordismRelative_mem_range_of_eq (⇑j₀) hRange₀ (u.atLower s))
            (fun s ↦ mixedStageCobordismRelative_mem_range_of_eq (⇑j₁) hRange₁ (u.atUpper s)))),
        C.S.map 0 = u.map ∧ C.sectionMap 0 = 0 ∧ HasFDerivAt C.sectionMap C.linearization 0 ∧
          C.linearization.IsFredholm

/-- **The action, general reference-independent form (one strip).** For a zero-H datum `A` that is the product
`i ⊕ J_Q` near the fibre over the crossing `c` (`ProductNearFibre`), the literal lower graph brane with slope
`m = σ'(y₀) < 0` at `c`, a Lagrangian upper brane over the crossing (`UpperOverCrossing`), a strip `u` of `A` that is the
fibre insertion of a strip `v` of the zero-H compact datum `Q`, the weighted Fredholm property of `u` at `δ`, and a weight
`0 < δ < -arctan m` (the planar gap): if `v` is regular in a realized chart with the compact branes `k₀`, `k₁`, then
`u` is regular in a realized chart with the branes `j₀`, `j₁`, at the same weight. -/
def SplitDiagonalTransfer : Prop :=
  ∀ (A : StripData σM) (_hA : ∀ t x, A.hamiltonian (t, x) = 0)
    (Q : StripData σK) (_hQ : ∀ t x, Q.hamiltonian (t, x) = 0)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (y₀ m : ℝ) (_hm : HasDerivAt σ m y₀) (_hneg : m < 0)
    (Z : Set ℂ) (_hZ : IsOpen Z) (_hcZ : cobordismFixedPlanarParam σ y₀ ∈ Z)
    (_hSplit : ProductNearFibre D A Q Z)
    (k₀ : SmoothEmbedding I₀ IK ∞ N₀ Cpt)
    (j₁ : SmoothEmbedding I₁ IM ∞ N₁ Tgt) (k₁ : SmoothEmbedding I₂ IK ∞ N₂ Cpt)
    (_hL₁ : (form_isSymplectic D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (_hK₁ : (hσK).IsLagrangianEmbedding I₂ k₁)
    (_hUpper : UpperOverCrossing D j₁ k₁ (cobordismFixedPlanarParam σ y₀))
    {L₀ L₁ : Set Tgt} (hRange₀ : range (cobordismFixedBoundaryLowerEmbedding hσ k₀) = L₀)
    (hRange₁ : range j₁ = L₁) {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
    {x y : HamiltonianChord Q (range k₀) (range k₁)} (v : Strip Q x y)
    (_huv : u.map = NativeCylindricalDiagonal.Fibre.insertMap (cobordismFixedPlanarParam σ y₀) v.map)
    (δ : ℝ), 0 < δ → δ < -Real.arctan m →
    ProductFrameFredholmAt D A (cobordismFixedBoundaryLowerEmbedding hσ k₀) j₁ hRange₀ hRange₁ u δ →
    ActualStripStateRegular (cobordismFixedBoundary_embeddingBrane k₀)
      (cobordismFixedBoundary_embeddingBrane k₁) δ v →
    ActualStripStateRegular (cobordismFixedBoundary_embeddingBrane (cobordismFixedBoundaryLowerEmbedding hσ k₀))
      (cobordismFixedBoundary_embeddingBrane j₁) δ u

/-- **Package S (the same-fibre split; new analysis, the long pole).** Hypotheses of `SplitDiagonalTransfer` up to
the regularity of `v`, and in addition a certified product frame `F = id ⊕ K` of `u` (`K` a frame of the compact centre,
the certificate of `exists_mixedStageCobordismRelativeCertifiedRoundProductFrame`), a compact tube `T` of `u` in `F` and a
weighted section `C` of `A` at `u` on the trace planes of `F` at a weight `0 ≤ δ < -arctan m`, centred at `u` with zero
value and derivative `C.linearization`: there are a compact tube `Tc` of the compact centre in `K` and a weighted section
`Dc` of `Q` on the trace planes of `K` at the same weight, centred at the compact centre with zero value and derivative
`Dc.linearization`, such that `C` Fredholm ⇒ `Dc` Fredholm and `Dc` onto ⇒ `C` onto. Mathematically: in `F` the centre
symbol of `C` is the planar `∂ₛ + i∂ₜ` on the two constant lines `ℝ(1 + i m)`, `ℝ` direct sum the centre symbol of `Dc`, and
the trace planes are the products (`stripBinaryPlanes`); the planar block is invertible below the gap. -/
def SameFibreSplit : Prop :=
  ∀ (A : StripData σM) (_hA : ∀ t x, A.hamiltonian (t, x) = 0)
    (Q : StripData σK) (_hQ : ∀ t x, Q.hamiltonian (t, x) = 0)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (y₀ m : ℝ) (_hm : HasDerivAt σ m y₀) (_hneg : m < 0)
    (Z : Set ℂ) (_hZ : IsOpen Z) (_hcZ : cobordismFixedPlanarParam σ y₀ ∈ Z)
    (_hSplit : ProductNearFibre D A Q Z)
    (k₀ : SmoothEmbedding I₀ IK ∞ N₀ Cpt)
    (j₁ : SmoothEmbedding I₁ IM ∞ N₁ Tgt) (k₁ : SmoothEmbedding I₂ IK ∞ N₂ Cpt)
    (_hL₁ : (form_isSymplectic D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (_hK₁ : (hσK).IsLagrangianEmbedding I₂ k₁)
    (_hUpper : UpperOverCrossing D j₁ k₁ (cobordismFixedPlanarParam σ y₀))
    {L₀ L₁ : Set Tgt} (hRange₀ : range (cobordismFixedBoundaryLowerEmbedding hσ k₀) = L₀)
    (hRange₁ : range j₁ = L₁) {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
    {x y : HamiltonianChord Q (range k₀) (range k₁)} (v : Strip Q x y)
    (_huv : u.map = NativeCylindricalDiagonal.Fibre.insertMap (cobordismFixedPlanarParam σ y₀) v.map)
    (F : CobordismFixedBoundaryAmbientFrame iM u.map)
    (K : CobordismFixedBoundaryAmbientFrame iK (cobordismFixedBoundary_compactCentre D u.map))
    (_hFK : ∀ q x, F.frame q x = ((x.1.1, (K.frame q (x.1.2, x.2)).1), (K.frame q (x.1.2, x.2)).2))
    (_hMK : ∀ q x, F.matrix q x = ((x.1.1, (K.matrix q (x.1.2, x.2)).1), (K.matrix q (x.1.2, x.2)).2))
    (T : CobordismFixedBoundaryCompactTube iM (cobordismFixedBoundaryLowerEmbedding hσ k₀) j₁ u.map F.matrix)
    (δ : ℝ), 0 ≤ δ → δ < -Real.arctan m →
    ∀ (C : CobordismFixedBoundarySpatialSectionData A T δ
      (cobordismFixedBoundaryTracePlanes (cobordismFixedBoundaryLowerEmbedding hσ k₀) j₁ u.map F.frame
        (fun s ↦ mixedStageCobordismRelative_mem_range_of_eq (⇑(cobordismFixedBoundaryLowerEmbedding hσ k₀))
          hRange₀ (u.atLower s))
        (fun s ↦ mixedStageCobordismRelative_mem_range_of_eq (⇑j₁) hRange₁ (u.atUpper s)))),
      C.S.map 0 = u.map → C.sectionMap 0 = 0 → HasFDerivAt C.sectionMap C.linearization 0 →
      ∃ (h₀ : ∀ s, cobordismFixedBoundary_compactCentre D u.map (s, chordStart) ∈ range k₀)
        (h₁ : ∀ s, cobordismFixedBoundary_compactCentre D u.map (s, chordFinish) ∈ range k₁)
        (Tc : CobordismFixedBoundaryCompactTube iK k₀ k₁ (cobordismFixedBoundary_compactCentre D u.map) K.matrix)
        (Dc : CobordismFixedBoundarySpatialSectionData Q Tc δ
          (cobordismFixedBoundaryTracePlanes k₀ k₁ (cobordismFixedBoundary_compactCentre D u.map) K.frame h₀ h₁)),
        Dc.S.map 0 = cobordismFixedBoundary_compactCentre D u.map ∧ Dc.sectionMap 0 = 0 ∧
          HasFDerivAt Dc.sectionMap Dc.linearization 0 ∧
          (C.linearization.IsFredholm → Dc.linearization.IsFredholm) ∧
          (Surjective Dc.linearization → Surjective C.linearization)

end Generic

/-! ## The end side: physical frame → compact final frame -/

section EndSide

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]

local notation "hσF" => sphereProductForm_isSymplectic (Dart E)

/-- **Package T (the end frame transport; new, generic chart transport).** For any datum `P` on `Dart E → S²` (the end
equation `Q.data p i`, with its height Hamiltonian), an end index `i`, a strip `w` of `P` between the vertex brane and
the end stage brane of `i`, any smooth embedding `k₀` of the vertex carrier into the compact factor that parametrizes the
compact moved vertex brane, `k₀ = coordinates ∘ φ₀¹ ∘ vertex` (e.g. `movedLowerEmbedding G φ edge P`, or the same map for
any datum with the same Hamiltonian), and a strip `v` of the compact final-frame datum
`compactData edge (chordFinalFrameData P)` between `range k₀` and the compact end brane (`compactEndEmbedding … i`) with
`v = coordinates ∘ φ_{t→1} ∘ w` pointwise: realized-chart regularity of `w` gives realized-chart regularity of `v` at the
same weight. (The two frames are related by the time-dependent symplectic gauge `Ψ_t = coordinates ∘ chordFlow P t 1`,
which intertwines the residuals, `chordFromFinalMap_residual_eq_zero_iff`, and maps the branes at `t = 0, 1`.) -/
def EndFrameTransport : Prop :=
  ∀ (P : StripData (sphereProductForm (Dart E))) (i : Finset E × Bool)
    {x y : HamiltonianChord P G.vertexConstraint
      (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))}
    (w : Strip P x y)
    (k₀ : SmoothEmbedding (nativeVertexModel V) (compactModel edge) ∞ (V → TrineLevel) (Compact edge))
    (_hk₀ : ∀ n, k₀ n = coordinates edge (chordFlow P 0 1 (vertexBraneParam G φ n)))
    {x' y' : HamiltonianChord (compactData edge (chordFinalFrameData P hσF)) (range k₀)
      (range (compactEndEmbedding edge hR (Fact.out (p := R < 1 / 8)) i))}
    (v : Strip (compactData edge (chordFinalFrameData P hσF)) x' y'),
    (∀ q, v.map q = coordinates edge (chordFlow P q.2.val 1 (w.map q))) →
    ∀ δ : ℝ,
      ActualStripStateRegular (graphBranes G φ JainFirst.Floer.V2.Label.vertex)
        (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i) δ w →
      ActualStripStateRegular (cobordismFixedBoundary_embeddingBrane k₀)
        (cobordismFixedBoundary_embeddingBrane
          (compactEndEmbedding edge hR (Fact.out (p := R < 1 / 8)) i)) δ v

end EndSide

/-! ## The action re-typed to the end family -/

section Members

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)

local notation "RD" => RemainingDart edge
local notation "IV" => nativeVertexModel V
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "P" => originalHeightData hRef upper hUpper
local notation "L₀" a:max profile:max => cobordismFixedBoundaryLower profile
  (compactSupport edge (originalMovedLower G hRef upper hUpper a))
local notation "L₁" s:max => cobordismFixedBoundaryUpper hR (remainingStage edge s)
local notation "W'" => bufferedWindow W

local instance diagonalTraceCharted : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance diagonalTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local notation "hσF" => sphereProductForm_isSymplectic (Dart E)
local notation "Pt" => (Dart E → UnitSphere)
local notation "σF" => sphereProductForm (Dart E)

/-! ### End data of one parameter (generic: the seed `P a` and every member `Q.data p` are instances) -/

/-- The literal compact final frames of an end-data function at the three end indices of the stage `s` (decision 023:
the compact ends are literally the final frames of the end equations, transported through the coordinate
diffeomorphism). For `ends = P a` this is `actualCompactEnds` (definitionally). -/
def endsCompactData (ends : Finset E × Bool → StripData σF) (s : Finset E) (k : Fin 3) :
    StripData (NativeCylindricalEdgeFirst.compactForm RD) :=
  compactData edge (chordFinalFrameData (ends (endIndex edge s k)) hσF)

/-- The cylindrical baseline over an end-data function: the generic edge-first constructor over its compact final
frames with the one retained lower structure (independent of the end data, `finalFrame_freezeSmooth_zero_eq`). For
`ends = P a` and the scale `R * Im(rot)` this is the seed `actualSharedData` (definitionally); for `ends = Q.data p` it is
the member baseline that the constructor of `aligned-reference-cylinder` must produce (or prove equal). -/
def endsSharedData (a : Dart E → Vec3) (ends : Finset E × Bool → StripData σF) (s : Finset E) (scale : ℝ) :
    StripData (form RD) :=
  NativeCylindricalEdgeFirst.data RD (actualCompactLower_compatible edge hRef upper hUpper a)
    (endsCompactData edge ends s) scale

/-- **Regularity of the end equations** at the weight `δ` (the shape of `EndDataRegular`, decision 022): every
nonstationary strip of `ends i` at every used index `i = endIndex edge s k`, between the vertex brane and the end stage
brane of `i`, is regular in a realized chart. -/
def EndsRegular (ends : Finset E × Bool → StripData σF) (δ : ℝ) : Prop :=
  ∀ (s : Finset E) (k : Fin 3)
    {x y : EndChord G edge hR (ends (endIndex edge s k)) (endIndex edge s k)}
    (w : Strip (ends (endIndex edge s k)) x y), w.Nonstationary →
    ActualStripStateRegular (graphBranes G φ JainFirst.Floer.V2.Label.vertex)
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s k)) δ w

variable {Λ : Type}

/-- Every diagonal strip (equal planar ends, nonstationary) of every member of the families over `ends p`, for one
profile and the stages `stages`, is regular in a realized chart with the two literal embedding branes, for every `b`. -/
def EndsDiagonalRegular (a : Dart E → Vec3) (ends : Λ → Finset E × Bool → StripData σF)
    (Fam : ∀ (p : Λ) (s : Finset E),
      Family RD W' (endsSharedData edge hRef upper hUpper a (ends p) s (R * horizontalTraceRotation.im)))
    (δ : ℝ) (p : Λ) {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile) (stages : Finset E → Prop) : Prop :=
  ∀ s : Finset E, stages s → ∀ (b : HilbertParameters)
    {input output : HamiltonianChord ((Fam p s).data b) (L₀ a profile) (L₁ s)}
    (u : Strip ((Fam p s).data b) input output), StripClass.diagonal.mem u →
    ActualStripStateRegular
      (cobordismFixedBoundary_embeddingBrane (lowerEmbedding G φ edge (P a (∅,false)) hprofile))
      (cobordismFixedBoundary_embeddingBrane (upperEmbedding edge hR s)) δ u

/-- **The transfer for one family of end data and its cylinder families** (cap form): one cap, and below it every
parameter whose end equations are regular has every diagonal strip of every member regular, both profiles. -/
def EndsDiagonalTransfer (a : Dart E → Vec3) (ends : Λ → Finset E × Bool → StripData σF)
    (Fam : ∀ (p : Λ) (s : Finset E),
      Family RD W' (endsSharedData edge hRef upper hUpper a (ends p) s (R * horizontalTraceRotation.im))) :
    Prop :=
  Capped fun δ ↦ ∀ p : Λ, EndsRegular G φ edge hR (ends p) δ →
    EndsDiagonalRegular G φ edge hRef upper hUpper hR W a ends Fam δ p
        (contDiff_cylindricalTestProfile (W').H ((W').C + 1)) (fun _ ↦ True) ∧
      EndsDiagonalRegular G φ edge hRef upper hUpper hR W a ends Fam δ p
        (contDiff_cylindricalTestProfile (W').H (-(W').C - 2)) (fun s ↦ edge ∉ s)

/-- **Package FJ (the joint Fredholm window over `(p, b)`).** For the families there is one window `η > 0`, chosen
after the families and before `(p, b)` and the strip, such that every strip of every member, for the outgoing profile at every stage and the incoming profile at
the proper stages (the window depends on the lower brane, so not for an arbitrary profile), has the
weighted Fredholm property in every certified frame at every `0 < δ < η`. For the members this is the re-typed
`all-strip-fredholm` (joint over `(p, b)`, Open); for the seed it is the proved
`exists_cobordismFixedBoundary_family_uniform_actualWeightedFredholm` applied to `ActualFamily`. -/
def EndsJointFredholm (a : Dart E → Vec3) (ends : Λ → Finset E × Bool → StripData σF)
    (Fam : ∀ (p : Λ) (s : Finset E),
      Family RD W' (endsSharedData edge hRef upper hUpper a (ends p) s (R * horizontalTraceRotation.im))) :
    Prop :=
  ∃ η > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < η → ∀ (p : Λ) (s : Finset E) (b : HilbertParameters)
    {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (_hprof : profile = (W').outgoingProfile ∨ (profile = (W').incomingProfile ∧ edge ∉ s))
    {input output : HamiltonianChord ((Fam p s).data b) (L₀ a profile) (L₁ s)}
    (u : Strip ((Fam p s).data b) input output),
    ProductFrameFredholmAt RD ((Fam p s).data b) (lowerEmbedding G φ edge (P a (∅,false)) hprofile)
      (upperEmbedding edge hR s) (lowerEmbedding_range G φ edge (P a (∅,false)) hprofile)
      (upperEmbedding_range edge hR s) u δ

/-- **Package MC (the correspondence; plumbing of proved generic lemmas).** Every diagonal strip `u` of a member
`(Fam p s).data b` (outgoing profile at every stage, incoming profile at the proper stages) lies over one of the three
crossings `k` of the window (constant projection: `NativeCylindricalDiagonal.*_constant_projection` with the exterior
structure of the family), whose planar slope `m` is one of the three crossing slopes; near that fibre the member is the
product `i ⊕` (the compact final frame of `ends p (endIndex edge s k)`) (`exterior_readback`,
`NativeCylindricalEdgeFirst.data_at_end`); the upper brane lies over the crossing as in `UpperOverCrossing`
(`horizontalEndEmbedding_mem_upper`, `selected_fibre_eq_compactEnd_range`); `u` is the fibre insertion of a compact strip
`v` (the end-count homeomorphisms), and `v` is the compact final-frame image of a nonstationary strip `w` of the end
equation `ends p (endIndex edge s k)` (`NativeCylindricalGraph.stripHomeomorph`, `chordFinalFrameStripHomeomorph`); the
compact moved vertex brane of the cylinder is the flow image for `ends p` (same Hamiltonian). -/
def EndsCorrespondence (a : Dart E → Vec3) (ends : Λ → Finset E × Bool → StripData σF)
    (Fam : ∀ (p : Λ) (s : Finset E),
      Family RD W' (endsSharedData edge hRef upper hUpper a (ends p) s (R * horizontalTraceRotation.im))) :
    Prop :=
  ∀ (p : Λ) (s : Finset E) (b : HilbertParameters) {profile : ℝ → ℝ} (_hprofile : ContDiff ℝ ∞ profile)
    (_hprof : profile = (W').outgoingProfile ∨ (profile = (W').incomingProfile ∧ edge ∉ s))
    {input output : HamiltonianChord ((Fam p s).data b) (L₀ a profile) (L₁ s)}
    (u : Strip ((Fam p s).data b) input output), StripClass.diagonal.mem u →
    ∃ (k : Fin 3) (y₀ m : ℝ) (_ : HasDerivAt profile m y₀) (_ : m < 0)
      (_ : m = deriv (W').outgoingProfile (W').outgoingCrossing ∨
        m = deriv (W').incomingProfile (W').torusCrossing ∨
        m = deriv (W').incomingProfile (W').antidiagonalCrossing)
      (Z : Set ℂ) (_ : IsOpen Z) (_ : cobordismFixedPlanarParam profile y₀ ∈ Z)
      (_ : ProductNearFibre RD ((Fam p s).data b) (endsCompactData edge (ends p) s k) Z)
      (_ : UpperOverCrossing RD (upperEmbedding edge hR s)
        (compactEndEmbedding edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s k))
        (cobordismFixedPlanarParam profile y₀))
      (x y : HamiltonianChord (endsCompactData edge (ends p) s k)
        (range (movedLowerEmbedding G φ edge (P a (∅,false))))
        (range (compactEndEmbedding edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s k))))
      (v : Strip (endsCompactData edge (ends p) s k) x y)
      (_ : u.map = NativeCylindricalDiagonal.Fibre.insertMap (cobordismFixedPlanarParam profile y₀) v.map)
      (x₁ y₁ : EndChord G edge hR (ends p (endIndex edge s k)) (endIndex edge s k))
      (w : Strip (ends p (endIndex edge s k)) x₁ y₁),
      w.Nonstationary ∧
        (∀ n, movedLowerEmbedding G φ edge (P a (∅,false)) n =
          coordinates edge (chordFlow (ends p (endIndex edge s k)) 0 1 (vertexBraneParam G φ n))) ∧
        ∀ q, v.map q = coordinates edge (chordFlow (ends p (endIndex edge s k)) q.2.val 1 (w.map q))

/-! ### The members of the end family -/

/-- The member baseline over `Q(p)` (the instance `ends = Q.data p`). -/
abbrev memberSharedData (a : Dart E → Vec3) {U : Set Pt} (Q : EndFamily hRef upper hUpper a U)
    (p : HilbertParameters) (s : Finset E) : StripData (form RD) :=
  endsSharedData edge hRef upper hUpper a (Q.data p) s (R * horizontalTraceRotation.im)

/-- **The action `cylindrical-test-curves--diagonal-split-transfer`, re-typed to the end family.** At the retained
height (with its compact end hypotheses), for every collar `U` of the chord starts, every end family `Q` over `U` with
`EndMembers`, and admissible families `Fam p s` on the buffered window over the member baselines: one cap `β > 0`
(chosen after the families, before `p`; the minimum of the planar gap and the joint Fredholm window over `(p, b)`) such
that for every weight `0 < δ < β` and every parameter `p` whose end equations are regular at `δ` (`EndsRegular
(Q.data p) δ`, the member form of `EndDataRegular`), every diagonal strip of every member `(Fam p s).data b` is regular
in a realized chart — outgoing profile at every stage, incoming profile at the proper stages, every `b`. -/
def MemberDiagonalTransfer : Prop :=
  ∀ (a : Dart E → Vec3)
    (_hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
        (P a i) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (_hFinite : ∀ i : Finset E × Bool, Finite (EndChord G edge hR (P a i) i))
    (U : Set Pt) (_hU : EndCollar G edge hRef upper hUpper hR a U)
    (Q : EndFamily hRef upper hUpper a U) (_hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
    (Fam : ∀ (p : HilbertParameters) (s : Finset E),
      Family RD W' (memberSharedData edge hRef upper hUpper a Q p s)),
    EndsDiagonalTransfer G φ edge hRef upper hUpper hR W a Q.data Fam

/-- **Package FJ for the members** (the re-typed `all-strip-fredholm`, joint over `(p, b)`; Open). -/
def MemberJointFredholm : Prop :=
  ∀ (a : Dart E → Vec3)
    (_hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
        (P a i) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (_hFinite : ∀ i : Finset E × Bool, Finite (EndChord G edge hR (P a i) i))
    (U : Set Pt) (_hU : EndCollar G edge hRef upper hUpper hR a U)
    (Q : EndFamily hRef upper hUpper a U) (_hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
    (Fam : ∀ (p : HilbertParameters) (s : Finset E),
      Family RD W' (memberSharedData edge hRef upper hUpper a Q p s)),
    EndsJointFredholm G φ edge hRef upper hUpper hR W a Q.data Fam

/-- **Package MC for the members** (plumbing; uses `EndMembers` only for the common Hamiltonian). -/
def MemberCorrespondence : Prop :=
  ∀ (a : Dart E → Vec3) (U : Set Pt) (Q : EndFamily hRef upper hUpper a U)
    (_hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
    (Fam : ∀ (p : HilbertParameters) (s : Finset E),
      Family RD W' (memberSharedData edge hRef upper hUpper a Q p s)),
    EndsCorrespondence G φ edge hRef upper hUpper hR W a Q.data Fam

/-! ### The Cayley seed families -/

/-- **Package FJ at the seed** (the seed families over `P a`; provable now from
`exists_cobordismFixedBoundary_family_uniform_actualWeightedFredholm` with the hypotheses discharged as in
`Stationary.outgoing_stationary_cap`). -/
def SeedJointFredholm : Prop :=
  ∀ (a : Dart E → Vec3)
    (_hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
        (P a i) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (_hFinite : ∀ i : Finset E × Bool, Finite (EndChord G edge hR (P a i) i))
    (Fam : ∀ s : Finset E, ActualFamily W' edge hRef upper hUpper s a),
    EndsJointFredholm (Λ := Unit) G φ edge hRef upper hUpper hR W a (fun _ ↦ P a) (fun _ s ↦ Fam s)

/-- **Package MC at the seed** (plumbing of the seed end-count homeomorphisms; provable now). -/
def SeedCorrespondence : Prop :=
  ∀ (a : Dart E → Vec3) (Fam : ∀ s : Finset E, ActualFamily W' edge hRef upper hUpper s a),
    EndsCorrespondence (Λ := Unit) G φ edge hRef upper hUpper hR W a (fun _ ↦ P a) (fun _ s ↦ Fam s)

end Members

end JainFirst.Unconditional.CylindricalRegularity.Diagonal
