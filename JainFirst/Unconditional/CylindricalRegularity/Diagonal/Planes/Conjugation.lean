module

public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Packages
import all JainFirst.Native.BlockF2FibreTransport

/-!
# Package S3 (block reduction): conjugation of `stripJetOperator` by a constant fibre equivalence

Agent `ds3`, 5 Dec 2026. Brief: `research/agents/cyl_end_data/BRIEF_DIAGONAL_PROOF.md`; plan:
`research/agents/cyl_end_data/diagonal/survey/PLAN.md` §3 step 6.

* `stripJetOperator_fibreTransport` — **the missing conjugation lemma**: a constant fibre equivalence `A` that maps the
  boundary planes onto each other conjugates the completed weighted jet operator of a bounded coefficient `M` into that
  of any coefficient `M'` with `M' (A·, A·, A·) = A ∘ M` almost everywhere (the general-coefficient analogue of
  `stripConstantPrincipal_fibreTransport`, `BlockF2FibreTransport.lean:167`). Consequences: the two operators are
  simultaneously Fredholm and simultaneously onto.
* `fibreReassoc`, `reassocSymbol`: the reassociation `((z, a), b) ↦ (z, (a, b))` of the edge-first model fibre and the
  conjugated coefficient (an honest element of `L^∞`, obtained by composing with `arrowCongr`).
* `reassoc_blockReduction` — **the block reduction**: if the planes of the edge-first fibre are the planar slope lines
  times compact planes and the coefficient is `(∂ₛ + i∂ₜ) ⊕ D` in the reassociated grouping, then Fredholm of the
  operator gives Fredholm of the compact block (`isFredholm_compact_of_binary`) and, below the planar gap, surjectivity
  of the compact block gives surjectivity of the operator (`sameFibreSymbol_surjective_of_compact`).
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal

namespace JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis JainFirst.Pairwise
open JainFirst.Native.Slice.Block (stripFibreTransport stripFibreTransport_ae stripFibreTargetTransport)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local instance planesConjugationFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "μ" => (volume.restrict openStrip : Measure (ℝ × ℝ))

/-! ## The conjugation lemma -/

section Transport

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The conjugation of `stripJetOperator` by a constant fibre equivalence.** If `A` maps the planes `P` onto the
planes `Q` (both directions) and the coefficients satisfy `M' z (A v₀, A v₁, A v₂) = A (M z (v₀, v₁, v₂))` almost
everywhere, then the completed weighted operators are conjugate through the source transport
`stripFibreTransport` and the target transport `stripFibreTargetTransport`. -/
theorem stripJetOperator_fibreTransport (A : V ≃L[ℝ] W) (δ : ℝ)
    (P : Bool → ℝ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ W)
    (hA : ∀ side s, MapsTo A (P side s) (Q side s))
    (hB : ∀ side s, MapsTo A.symm (Q side s) (P side s))
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (M : Lp ((V × V × V) →L[ℝ] V) ∞ μ) (M' : Lp ((W × W × W) →L[ℝ] W) ∞ μ)
    (h : ∀ᵐ z ∂μ, ∀ v : V × V × V, M' z (A v.1, A v.2.1, A v.2.2) = A (M z v)) :
    (stripJetOperator δ Q p M').comp (stripFibreTransport A δ P Q hA hB p).toContinuousLinearMap =
      (stripFibreTargetTransport A p).toContinuousLinearMap.comp (stripJetOperator δ P p M) := by
  ext1 x
  let y := stripFibreTransport A δ P Q hA hB p x
  apply Lp.ext
  filter_upwards [stripJetOperator_ae δ Q p M' y, stripJetOperator_ae δ P p M x,
    stripFibreTransport_ae A δ P Q hA hB p x,
    A.toContinuousLinearMap.coeFn_compLpL (stripJetOperator δ P p M x), h] with z h₁ h₂ hy hA' hz
  change stripJetOperator δ Q p M' y z =
    (A.toContinuousLinearMap.compLpL p μ (stripJetOperator δ P p M x)) z
  change y.val z = _ at hy
  rw [h₁, hA', h₂, hy]
  exact hz _

/-- Conjugate weighted jet operators are simultaneously Fredholm. -/
theorem isFredholm_stripJetOperator_iff_of_fibreTransport (A : V ≃L[ℝ] W) (δ : ℝ)
    (P : Bool → ℝ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ W)
    (hA : ∀ side s, MapsTo A (P side s) (Q side s))
    (hB : ∀ side s, MapsTo A.symm (Q side s) (P side s))
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (M : Lp ((V × V × V) →L[ℝ] V) ∞ μ) (M' : Lp ((W × W × W) →L[ℝ] W) ∞ μ)
    (h : ∀ᵐ z ∂μ, ∀ v : V × V × V, M' z (A v.1, A v.2.1, A v.2.2) = A (M z v)) :
    (stripJetOperator δ P p M).IsFredholm ↔ (stripJetOperator δ Q p M').IsFredholm :=
  ContinuousLinearMap.isFredholm_iff_of_comp_eq (stripFibreTransport A δ P Q hA hB p)
    (stripFibreTargetTransport A p) (stripJetOperator_fibreTransport A δ P Q hA hB p M M' h).symm

/-- Conjugate weighted jet operators are simultaneously onto. -/
theorem surjective_stripJetOperator_iff_of_fibreTransport (A : V ≃L[ℝ] W) (δ : ℝ)
    (P : Bool → ℝ → Submodule ℝ V) (Q : Bool → ℝ → Submodule ℝ W)
    (hA : ∀ side s, MapsTo A (P side s) (Q side s))
    (hB : ∀ side s, MapsTo A.symm (Q side s) (P side s))
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (M : Lp ((V × V × V) →L[ℝ] V) ∞ μ) (M' : Lp ((W × W × W) →L[ℝ] W) ∞ μ)
    (h : ∀ᵐ z ∂μ, ∀ v : V × V × V, M' z (A v.1, A v.2.1, A v.2.2) = A (M z v)) :
    Surjective (stripJetOperator δ P p M) ↔ Surjective (stripJetOperator δ Q p M') := by
  let e := stripFibreTransport A δ P Q hA hB p
  let t := stripFibreTargetTransport A p
  have heq (x : StripW1p δ P p) : stripJetOperator δ Q p M' (e x) = t (stripJetOperator δ P p M x) :=
    DFunLike.congr_fun (stripJetOperator_fibreTransport A δ P Q hA hB p M M' h) x
  constructor
  · intro hD y
    obtain ⟨z, rfl⟩ := t.surjective y
    obtain ⟨x, hx⟩ := hD z
    exact ⟨e x, (heq x).trans (congrArg t hx)⟩
  · intro hD' y
    obtain ⟨x, hx⟩ := hD' (t y)
    obtain ⟨v, rfl⟩ := e.surjective x
    exact ⟨v, t.injective ((heq v).symm.trans hx)⟩

end Transport

/-! ## The reassociation of the edge-first fibre -/

section Reassoc

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The reassociation `((z, a), b) ↦ (z, (a, b))` of the edge-first model fibre `(ℂ × X) × Y` (with
`X = R² × R²`, `Y = D → R²`: the planar factor split off the compact model fibre). -/
abbrev fibreReassoc : ((ℂ × X) × Y) ≃L[ℝ] ℂ × (X × Y) :=
  ContinuousLinearEquiv.prodAssoc ℝ ℂ X Y

/-- The reassociation acting on the three raw jet slots. -/
abbrev fibreReassocJet :
    (((ℂ × X) × Y) × ((ℂ × X) × Y) × ((ℂ × X) × Y)) ≃L[ℝ]
      ((ℂ × (X × Y)) × (ℂ × (X × Y)) × (ℂ × (X × Y))) :=
  (fibreReassoc (X := X) (Y := Y)).prodCongr
    ((fibreReassoc (X := X) (Y := Y)).prodCongr (fibreReassoc (X := X) (Y := Y)))

/-- A bounded jet coefficient on the edge-first fibre, conjugated by the reassociation (an element of `L^∞`). -/
def reassocSymbol
    (M : Lp ((((ℂ × X) × Y) × ((ℂ × X) × Y) × ((ℂ × X) × Y)) →L[ℝ] ((ℂ × X) × Y)) ∞ μ) :
    Lp (((ℂ × (X × Y)) × (ℂ × (X × Y)) × (ℂ × (X × Y))) →L[ℝ] (ℂ × (X × Y))) ∞ μ :=
  ((fibreReassocJet (X := X) (Y := Y)).arrowCongr (fibreReassoc (X := X) (Y := Y))).toContinuousLinearMap.compLpL
    ∞ μ M

theorem reassocSymbol_ae
    (M : Lp ((((ℂ × X) × Y) × ((ℂ × X) × Y) × ((ℂ × X) × Y)) →L[ℝ] ((ℂ × X) × Y)) ∞ μ) :
    ∀ᵐ z ∂μ, ∀ v : ((ℂ × X) × Y) × ((ℂ × X) × Y) × ((ℂ × X) × Y),
      reassocSymbol M z (fibreReassoc v.1, fibreReassoc v.2.1, fibreReassoc v.2.2) = fibreReassoc (M z v) := by
  filter_upwards [((fibreReassocJet (X := X) (Y := Y)).arrowCongr
    (fibreReassoc (X := X) (Y := Y))).toContinuousLinearMap.coeFn_compLpL M] with z hz
  intro v
  rw [reassocSymbol, hz]
  change fibreReassoc (M z ((fibreReassocJet (X := X) (Y := Y)).symm
    (fibreReassocJet (X := X) (Y := Y) v))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- **The block reduction.** Let the planes `Pc` of the edge-first fibre `(ℂ × X) × Y` be the planar slope lines
`incomingPlanarSlopePlanes m` times compact planes `Q` on `X × Y`, and let the coefficient `M` be the planar
`∂ₛ + i∂ₜ` direct sum a compact coefficient `D` (almost everywhere). Then:

* Fredholm of the operator of `M` on `Pc` gives Fredholm of the operator of `D` on `Q`;
* for `m < 0` and `0 ≤ δ < -arctan m` (below the planar gap), surjectivity of the operator of `D` gives surjectivity of
  the operator of `M`. -/
theorem reassoc_blockReduction {m δ : ℝ} (hm : m < 0) (hδ : 0 ≤ δ) (hδm : δ < -Real.arctan m)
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
    ((stripJetOperator δ Pc 4 M).IsFredholm → (stripJetOperator δ Q 4 D).IsFredholm) ∧
      (Surjective (stripJetOperator δ Q 4 D) → Surjective (stripJetOperator δ Pc 4 M)) := by
  let B := stripBinaryPlanes (incomingPlanarSlopePlanes m) Q
  have hA : ∀ side s, MapsTo (fibreReassoc (X := X) (Y := Y)) (Pc side s) (B side s) := by
    intro side s x hx
    exact (hP side s x).mp hx
  have hB : ∀ side s, MapsTo (fibreReassoc (X := X) (Y := Y)).symm (B side s) (Pc side s) := by
    intro side s x hx
    exact (hP side s _).mpr hx
  have hconj := reassocSymbol_ae M
  have hbin : ∀ᵐ z ∂μ, ∀ q : (ℂ × (X × Y)) × (ℂ × (X × Y)) × (ℂ × (X × Y)),
      reassocSymbol M z q = (q.2.1.1 + scalarStripComplexStructure q.2.2.1, D z (q.1.2, q.2.1.2, q.2.2.2)) := by
    filter_upwards [hconj, hs] with z hz hsz
    rintro ⟨q₀, q₁, q₂⟩
    have h := hz ((fibreReassoc (X := X) (Y := Y)).symm q₀,
      (fibreReassoc (X := X) (Y := Y)).symm q₁, (fibreReassoc (X := X) (Y := Y)).symm q₂)
    simp only [ContinuousLinearEquiv.apply_symm_apply] at h
    rw [h, hsz]
    rfl
  have hF := isFredholm_stripJetOperator_iff_of_fibreTransport (fibreReassoc (X := X) (Y := Y)) δ Pc B hA hB 4
    M (reassocSymbol M) hconj
  have hS := surjective_stripJetOperator_iff_of_fibreTransport (fibreReassoc (X := X) (Y := Y)) δ Pc B hA hB 4
    M (reassocSymbol M) hconj
  refine ⟨fun hM ↦ ?_, fun hD ↦ ?_⟩
  · exact isFredholm_compact_of_binary (incomingPlanarSlopePlanes m) Q (reassocSymbol M) D hbin (hF.mp hM)
  · exact hS.mpr (sameFibreSymbol_surjective_of_compact hm hδ hδm Q (reassocSymbol M) D hbin hD)

end Reassoc

end JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes
