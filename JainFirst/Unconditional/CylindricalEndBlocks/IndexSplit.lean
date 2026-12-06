module

public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.SameFibreSplit
public import JainFirst.Native.StripAnalysis.StripConstantFibreIndex
public import TauCeti.Analysis.Fredholm.Prod
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Full Fredholm index equality under the diagonal same-fibre linearization split

Complements `CylindricalRegularity.Diagonal.Planes.reassoc_blockReduction` and
`sameFibre_planes_blockReduction` with the exact **Fredholm index identity** and
two-sided Fredholm / surjectivity equivalences below the planar slope gap
`0 ≤ δ < -arctan m` (`m < 0`):

* `index_stripJetOperator_of_fibreTransport`: conjugation by a constant fibre equivalence
  preserves `ContinuousLinearMap.index`.
* `binary_sameFibre_index_eq`: for a block-diagonal symbol `(∂ₛ + i∂ₜ) ⊕ D` on
  `stripBinaryPlanes (incomingPlanarSlopePlanes m) Q` with `m < 0` and
  `0 ≤ δ < -arctan m`, the planar scalar block is invertible (index `0`), so
  `IsFredholm ↔ IsFredholm`, `Surjective ↔ Surjective`, and
  `(stripJetOperator δ (stripBinaryPlanes ...) 4 A).index = (stripJetOperator δ Q 4 D).index`.
* `reassoc_blockIndex_eq`: same in the reassociated edge-first model fibre `(ℂ × X) × Y`.
* `sameFibre_section_index_eq`: for any actual same-fibre diagonal strip `u` (fibre
  insertion of `v`) in a certified product frame `F = id ⊕ K`, its weighted section
  `C` and compact-end companion `Dc` satisfy `C.linearization.IsFredholm ↔ Dc.linearization.IsFredholm`,
  `Surjective C.linearization ↔ Surjective Dc.linearization`, and
  `C.linearization.index = Dc.linearization.index` (in particular `= 1 ↔ = 1`).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CylindricalEndBlocks

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Native.StripAnalysis JainFirst.Pairwise
  JainFirst.Pairwise.NativeCylindricalAdmissible
  JainFirst.Unconditional.CylindricalRegularity.Diagonal
  JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes
open JainFirst.Native.Slice.Block
  (stripConstantPrincipal stripFibreTransport stripFibreTargetTransport)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

local instance endBlocksIndexFactFourInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance endBlocksIndexVec3FactInst : Fact (Module.finrank ℝ Vec3 = 2 + 1) :=
  ⟨by simp [Vec3]⟩
local instance endBlocksIndexSphereManifoldInst : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance endBlocksIndexProductManifoldInst {D : Type} [Fintype D] :
    IsManifold (sphereProductModel D) ∞ (D → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

local notation "μ" => (volume.restrict openStrip : Measure (ℝ × ℝ))

private theorem index_prodMap_of_real_fredholm
    {X Y E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : X →L[ℝ] E} {b : Y →L[ℝ] F} (ha : a.IsFredholm) (hb : b.IsFredholm) :
    (a.prodMap b).index = a.index + b.index := by
  have := ha.finite_ker
  have := hb.finite_ker
  have := ha.finite_coker
  have := hb.finite_coker
  exact ContinuousLinearMap.index_prodMap a b

/-- Conjugation by a constant fibre equivalence preserves the integer Fredholm index
of `stripJetOperator`. -/
theorem index_stripJetOperator_of_fibreTransport
    {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A : V ≃L[ℝ] W) (δ : ℝ)
    (P : Bool → ℝ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ W)
    (hA : ∀ side s, MapsTo A (P side s) (Q side s))
    (hB : ∀ side s, MapsTo A.symm (Q side s) (P side s))
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (M : Lp ((V × V × V) →L[ℝ] V) ∞ μ) (M' : Lp ((W × W × W) →L[ℝ] W) ∞ μ)
    (h : ∀ᵐ z ∂μ, ∀ v : V × V × V, M' z (A v.1, A v.2.1, A v.2.2) = A (M z v)) :
    (stripJetOperator δ P p M).index = (stripJetOperator δ Q p M').index := by
  let e := stripFibreTransport A δ P Q hA hB p
  let t := stripFibreTargetTransport A p
  let D := stripJetOperator δ P p M
  let D' := stripJetOperator δ Q p M'
  have hEq : D'.comp e.toContinuousLinearMap = t.toContinuousLinearMap.comp D :=
    stripJetOperator_fibreTransport A δ P Q hA hB p M M' h
  calc
    D.index = (t.toContinuousLinearMap.comp D).index := (D.index_equiv_comp t).symm
    _ = (D'.comp e.toContinuousLinearMap).index := congrArg ContinuousLinearMap.index hEq.symm
    _ = D'.index := D'.index_comp_equiv e

/-- The invertible planar scalar operator below its crossing gap has Fredholm index zero. -/
theorem incomingPlanarSlope_isFredholm_and_index_zero
    {m δ : ℝ} (hm : m < 0) (hδ : 0 ≤ δ) (hδm : δ < -Real.arctan m) :
    let P := stripJetOperator δ (incomingPlanarSlopePlanes m) 4 scalarStripPrincipalSymbol
    P.IsFredholm ∧ P.index = 0 ∧ P.IsInvertible := by
  have hInv : (stripJetOperator δ (incomingPlanarSlopePlanes m) 4
      scalarStripPrincipalSymbol).IsInvertible := by
    rw [← stripConstantPrincipal_scalar_eq_jetOperator]
    exact isInvertible_incomingPlanarSlope_of_weight_lt hm hδ hδm
  obtain ⟨e, he⟩ := hInv
  refine ⟨?_, ?_, ⟨e, he⟩⟩
  · rw [← he]; exact e.isFredholm
  · rw [← he]; exact e.index_eq_zero

/-- For a binary block-diagonal symbol `(∂ₛ + i∂ₜ) ⊕ D` on `ℂ × V` below the planar
slope gap `0 ≤ δ < -arctan m`, the total weighted operator and its compact block `D` are
simultaneously Fredholm, simultaneously surjective, and have the **exact same Fredholm index**. -/
theorem binary_sameFibre_index_eq
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {m δ : ℝ} (hm : m < 0) (hδ : 0 ≤ δ) (hδm : δ < -Real.arctan m)
    (Q : Bool → ℝ → Submodule ℝ V)
    (A : Lp (((ℂ × V) × (ℂ × V) × (ℂ × V)) →L[ℝ] (ℂ × V)) ∞ μ)
    (D : Lp ((V × V × V) →L[ℝ] V) ∞ μ)
    (hs : ∀ᵐ z ∂μ, ∀ q : (ℂ × V) × (ℂ × V) × (ℂ × V),
      A z q = (q.2.1.1 + scalarStripComplexStructure q.2.2.1, D z (q.1.2, q.2.1.2, q.2.2.2))) :
    let T := stripJetOperator δ (stripBinaryPlanes (incomingPlanarSlopePlanes m) Q) 4 A
    let S := stripJetOperator δ Q 4 D
    (T.IsFredholm ↔ S.IsFredholm) ∧ (Surjective T ↔ Surjective S) ∧
      (T.IsFredholm → T.index = S.index) := by
  have hs' : ∀ᵐ z ∂μ, ∀ q : (ℂ × V) × (ℂ × V) × (ℂ × V),
      A z q = (scalarStripPrincipalSymbol z (q.1.1, q.2.1.1, q.2.2.1),
        D z (q.1.2, q.2.1.2, q.2.2.2)) := by
    filter_upwards [hs, scalarStripPrincipalSymbol_ae] with z hA hB
    intro q
    rw [hA, hB]
  let Pp := incomingPlanarSlopePlanes m
  let P := stripJetOperator δ Pp 4 scalarStripPrincipalSymbol
  let S := stripJetOperator δ Q 4 D
  let T := stripJetOperator δ (stripBinaryPlanes Pp Q) 4 A
  let e := stripBinarySourceEquiv δ Pp Q 4
  let t := stripBinaryLpEquiv (E := ℂ) (F := V) (p := 4) μ
  have hc : t.toContinuousLinearMap.comp T =
      (ContinuousLinearMap.prodMap P S).comp e.toContinuousLinearMap :=
    stripBinaryJetOperator_components δ Pp Q 4 A scalarStripPrincipalSymbol D hs'
  obtain ⟨hPF, hPInd, hPInv⟩ := incomingPlanarSlope_isFredholm_and_index_zero hm hδ hδm
  have hProdF : T.IsFredholm ↔ (ContinuousLinearMap.prodMap P S).IsFredholm :=
    ContinuousLinearMap.isFredholm_iff_of_comp_eq (T := T) e t hc
  have hFredIff : T.IsFredholm ↔ S.IsFredholm := by
    rw [hProdF]
    exact ⟨fun h ↦ h.of_prodMap_right, fun h ↦ hPF.prodMap h⟩
  have hSurjIff : Surjective T ↔ Surjective S := by
    constructor
    · intro hT y
      obtain ⟨x, hx⟩ := hT (t.symm (0, y))
      have hx' := DFunLike.congr_fun hc x
      change t (T x) = (P (e x).1, S (e x).2) at hx'
      rw [hx, t.apply_symm_apply] at hx'
      exact ⟨(e x).2, (congrArg Prod.snd hx').symm⟩
    · exact sameFibreSymbol_surjective_of_compact hm hδ hδm Q A D hs
  refine ⟨hFredIff, hSurjIff, fun hTF ↦ ?_⟩
  have hSF : S.IsFredholm := hFredIff.mp hTF
  calc
    T.index = (t.toContinuousLinearMap.comp T).index := (T.index_equiv_comp t).symm
    _ = ((ContinuousLinearMap.prodMap P S).comp e.toContinuousLinearMap).index :=
        congrArg ContinuousLinearMap.index hc
    _ = (ContinuousLinearMap.prodMap P S).index :=
        (ContinuousLinearMap.prodMap P S).index_comp_equiv e
    _ = P.index + S.index := index_prodMap_of_real_fredholm hPF hSF
    _ = S.index := by rw [hPInd, zero_add]

/-- Reassociated edge-first version of `binary_sameFibre_index_eq` on `(ℂ × X) × Y`. -/
theorem reassoc_blockIndex_eq
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {m δ : ℝ} (hm : m < 0) (hδ : 0 ≤ δ) (hδm : δ < -Real.arctan m)
    (Pc : Bool → ℝ → Submodule ℝ ((ℂ × X) × Y)) (Q : Bool → ℝ → Submodule ℝ (X × Y))
    (hP : ∀ b s (x : (ℂ × X) × Y), x ∈ Pc b s ↔
      x.1.1 ∈ incomingPlanarSlopePlanes m b s ∧ ((x.1.2, x.2) : X × Y) ∈ Q b s)
    (M : Lp ((((ℂ × X) × Y) × ((ℂ × X) × Y) × ((ℂ × X) × Y)) →L[ℝ] ((ℂ × X) × Y)) ∞ μ)
    (D : Lp (((X × Y) × (X × Y) × (X × Y)) →L[ℝ] (X × Y)) ∞ μ)
    (hs : ∀ᵐ z ∂μ, ∀ q : ((ℂ × X) × Y) × ((ℂ × X) × Y) × ((ℂ × X) × Y),
      M z q =
        ((q.2.1.1.1 + scalarStripComplexStructure q.2.2.1.1,
          (D z ((q.1.1.2, q.1.2), (q.2.1.1.2, q.2.1.2), (q.2.2.1.2, q.2.2.2))).1),
          (D z ((q.1.1.2, q.1.2), (q.2.1.1.2, q.2.1.2), (q.2.2.1.2, q.2.2.2))).2)) :
    let T := stripJetOperator δ Pc 4 M
    let S := stripJetOperator δ Q 4 D
    (T.IsFredholm ↔ S.IsFredholm) ∧ (Surjective T ↔ Surjective S) ∧
      (T.IsFredholm → T.index = S.index) := by
  let B := stripBinaryPlanes (incomingPlanarSlopePlanes m) Q
  have hA : ∀ side s, MapsTo (fibreReassoc (X := X) (Y := Y)) (Pc side s) (B side s) :=
    fun side s x hx ↦ (hP side s x).mp hx
  have hB : ∀ side s, MapsTo (fibreReassoc (X := X) (Y := Y)).symm (B side s) (Pc side s) :=
    fun side s x hx ↦ (hP side s _).mpr hx
  have hconj := reassocSymbol_ae M
  have hbin : ∀ᵐ z ∂μ, ∀ q : (ℂ × (X × Y)) × (ℂ × (X × Y)) × (ℂ × (X × Y)),
      reassocSymbol M z q =
        (q.2.1.1 + scalarStripComplexStructure q.2.2.1, D z (q.1.2, q.2.1.2, q.2.2.2)) := by
    filter_upwards [hconj, hs] with z hz hsz
    rintro ⟨q₀, q₁, q₂⟩
    have h := hz ((fibreReassoc (X := X) (Y := Y)).symm q₀,
      (fibreReassoc (X := X) (Y := Y)).symm q₁, (fibreReassoc (X := X) (Y := Y)).symm q₂)
    simp only [ContinuousLinearEquiv.apply_symm_apply] at h
    rw [h, hsz]
    rfl
  have hF := isFredholm_stripJetOperator_iff_of_fibreTransport
    (fibreReassoc (X := X) (Y := Y)) δ Pc B hA hB 4 M (reassocSymbol M) hconj
  have hS := surjective_stripJetOperator_iff_of_fibreTransport
    (fibreReassoc (X := X) (Y := Y)) δ Pc B hA hB 4 M (reassocSymbol M) hconj
  have hI := index_stripJetOperator_of_fibreTransport
    (fibreReassoc (X := X) (Y := Y)) δ Pc B hA hB 4 M (reassocSymbol M) hconj
  obtain ⟨hBF, hBS, hBI⟩ := binary_sameFibre_index_eq hm hδ hδm Q (reassocSymbol M) D hbin
  exact ⟨hF.trans hBF, hS.trans hBS, fun hTF ↦ hI.trans (hBI (hF.mp hTF))⟩

section SectionIndex

variable (D : Type) [Fintype D]
  {B₀ H₀ N₀ B₁ H₁ N₁ B₂ H₂ N₂ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] [FiniteDimensional ℝ B₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ B₂ H₂} [I₂.Boundaryless]
  [TopologicalSpace N₂] [ChartedSpace H₂ N₂] [IsManifold I₂ ∞ N₂]

local notation "Tgt" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Cpt" => ((UnitSphere × UnitSphere) × (D → UnitSphere))
local notation "IM" => NativeCylindricalAdmissible.Model D
local notation "IK" => (ModelWithCorners.prod (ModelWithCorners.prod (𝓡 2) (𝓡 2))
  (sphereProductModel D))
local notation "iM" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "iK" => cobordismFixedBoundary_compactProductInclusion D
local notation "σM" => NativeCylindricalAdmissible.form D
local notation "σK" => NativeCylindricalEdgeFirst.compactForm D
local notation "hσK" => (SmoothTwoForm.IsNondegenerate.prod
    (SmoothTwoForm.IsNondegenerate.prod isSymplectic_sphereAreaForm.isNondegenerate
      isSymplectic_sphereAreaForm.isNondegenerate)
    (SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)))
local notation "projC" => cobordismFixedBoundary_compactCentre D

/-- **Full Fredholm index equality on actual same-fibre diagonal strip sections.**
For any zero-H cylindrical datum `A` splitting as `i ⊕ Q` on an open neighbourhood `Z`
of the crossing `c = (y₀, σ(y₀))` with slope `m < 0`, any same-fibre strip `u = insertMap c v`,
certified product frame `F = id ⊕ K`, weight `0 ≤ δ < -arctan m`, weighted cylindrical section
`C`, and compact-end companion section `Dc`: `C.linearization` and `Dc.linearization` are
simultaneously Fredholm, simultaneously surjective, and have the **exact same integer Fredholm
index** (in particular, full index `1` iff full index `1`). -/
theorem sameFibre_section_index_eq
    {A : StripData σM} (hA : ∀ t x, A.hamiltonian (t, x) = 0)
    {Q : StripData σK} (hQ : ∀ t x, Q.hamiltonian (t, x) = 0)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (y₀ m : ℝ) (hm : HasDerivAt σ m y₀) (hneg : m < 0)
    {Z : Set ℂ} (hZ : IsOpen Z) (hcZ : cobordismFixedPlanarParam σ y₀ ∈ Z)
    (hSplit : ∀ (t : ℝ) {z : ℂ}, z ∈ Z → ∀ (x : Cpt) (w : TangentSpace IM ((z, x.1), x.2)),
      A.complexStructure.tangentEndomorphism (t, ((z, x.1), x.2)) w =
        ((Complex.I * w.1.1, (Q.complexStructure.tangentEndomorphism (t, x) (w.1.2, w.2)).1),
          (Q.complexStructure.tangentEndomorphism (t, x) (w.1.2, w.2)).2))
    (k₀ : SmoothEmbedding I₀ IK ∞ N₀ Cpt)
    (j₁ : SmoothEmbedding I₁ IM ∞ N₁ Tgt) (k₁ : SmoothEmbedding I₂ IK ∞ N₂ Cpt)
    (hL₁ : (form_isSymplectic D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hK₁ : (hσK).IsLagrangianEmbedding I₂ k₁)
    (hUpper : UpperOverCrossing D j₁ k₁ (cobordismFixedPlanarParam σ y₀))
    {L₀ L₁ : Set Tgt} (_hRange₀ : range (cobordismFixedBoundaryLowerEmbedding hσ k₀) = L₀)
    (_hRange₁ : range j₁ = L₁)
    {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
    {x y : HamiltonianChord Q (range k₀) (range k₁)} (v : Strip Q x y)
    (huv : u.map = NativeCylindricalDiagonal.Fibre.insertMap (cobordismFixedPlanarParam σ y₀) v.map)
    (F : CobordismFixedBoundaryAmbientFrame iM u.map)
    (K : CobordismFixedBoundaryAmbientFrame iK (projC u.map))
    (hFK : ∀ q w, F.frame q w = ((w.1.1, (K.frame q (w.1.2, w.2)).1), (K.frame q (w.1.2, w.2)).2))
    (hMK : ∀ q w, F.matrix q w =
      ((w.1.1, (K.matrix q (w.1.2, w.2)).1), (K.matrix q (w.1.2, w.2)).2))
    (T : CobordismFixedBoundaryCompactTube iM (cobordismFixedBoundaryLowerEmbedding hσ k₀) j₁
      u.map F.matrix)
    (Tc : CobordismFixedBoundaryCompactTube iK k₀ k₁ (projC u.map) K.matrix)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδm : δ < -Real.arctan m)
    (h₀ : ∀ s, u.map (s, chordStart) ∈ range (cobordismFixedBoundaryLowerEmbedding hσ k₀))
    (h₁ : ∀ s, u.map (s, chordFinish) ∈ range j₁)
    (hc₀ : ∀ s, projC u.map (s, chordStart) ∈ range k₀)
    (hc₁ : ∀ s, projC u.map (s, chordFinish) ∈ range k₁)
    (C : CobordismFixedBoundarySpatialSectionData A T δ
      (cobordismFixedBoundaryTracePlanes (cobordismFixedBoundaryLowerEmbedding hσ k₀) j₁
        u.map F.frame h₀ h₁))
    (Dc : CobordismFixedBoundarySpatialSectionData Q Tc δ
      (cobordismFixedBoundaryTracePlanes k₀ k₁ (projC u.map) K.frame hc₀ hc₁)) :
    (C.linearization.IsFredholm ↔ Dc.linearization.IsFredholm) ∧
      (Surjective C.linearization ↔ Surjective Dc.linearization) ∧
      (C.linearization.IsFredholm → C.linearization.index = Dc.linearization.index) := by
  have huc : ∀ q, (u.map q).1.1 = cobordismFixedPlanarParam σ y₀ := fun q ↦ by rw [huv]; rfl
  have hP := fun b s w ↦ productFrame_tracePlanes_mem_iff D hσ y₀ m hm k₀ j₁ k₁ hL₁ hK₁ hUpper
    u.map huc F K hFK h₀ h₁ hc₀ hc₁ b s w
  have hsym := Compact.centreSymbol_sameFibre_ae D hA hQ hZ hcZ hSplit u v huv F K hFK hMK T C Tc Dc
  rw [C.linearization_eq_centreSymbol, Dc.linearization_eq_centreSymbol]
  exact reassoc_blockIndex_eq hneg hδ hδm _ _ hP C.centreSymbol Dc.centreSymbol hsym

end SectionIndex

end JainFirst.Unconditional.CylindricalEndBlocks
