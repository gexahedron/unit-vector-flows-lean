module

public import JainFirst.Pairwise.GraphBaseStripAssembly
public import JainFirst.Pairwise.NativeCoefficientModuli

/-! Native one-vertex insertion preserves vanishing finite counts. The common
graph coefficient and the local native coefficient have a fixed nonzero ratio
at each pair of chord ends; no endpoint normalization is required. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Classical TauCeti Set
open scoped BigOperators Manifold

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.SplitProduct NativeTorusWeights NativeTrineWeights

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 300000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The actual stationary native strip between two equal chord labels. -/
def nativeStationaryBetween {D : StripData trineProductForm}
    {x y : HamiltonianChord D (nativeLabels false) (nativeLabels true)}
    (h : x = y) : Strip D x y := by
  subst y
  exact chordStationaryStrip D x

/-- A stationary inactive chord contributes exactly one, even when it is a
nonconstant Hamiltonian path. -/
theorem nativeStationaryBetween_weight {K : Type} [Field K] (lambda : Fin 3 → Kˣ)
    {D : StripData trineProductForm}
    {x y : HamiltonianChord D (nativeLabels false) (nativeLabels true)} (h : x = y) :
    nativeStripWeight lambda (nativeStationaryBetween h) = 1 := by
  subst y
  exact nativeStripWeight_chordStationary lambda D x

variable {D : V → StripData trineProductForm}
    {x y : ∀ v, HamiltonianChord (D v) (nativeLabels false) (nativeLabels true)}
    (v : V) (h : ∀ w, w ≠ v → x w = y w)

/-- The given actual strip in one vertex and the actual stationary native
strips in every other vertex. -/
def nativeInsertedFamily (u : Strip (D v) (x v) (y v)) :
    ∀ w, Strip (D w) (x w) (y w) :=
  fun w ↦ if hw : w = v then hw ▸ u else nativeStationaryBetween (h w hw)

@[simp] theorem nativeInsertedFamily_self (u : Strip (D v) (x v) (y v)) :
    nativeInsertedFamily v h u v = u := by
  unfold nativeInsertedFamily
  split_ifs with hw
  · rfl
  · exact absurd rfl hw

/-- Each inactive factor is the constructed stationary strip on its common chord. -/
theorem nativeInsertedFamily_ne (u : Strip (D v) (x v) (y v))
    {w : V} (hw : w ≠ v) :
    nativeInsertedFamily v h u w = nativeStationaryBetween (h w hw) := by
  unfold nativeInsertedFamily
  split_ifs with hw'
  · exact absurd hw' hw
  · rfl

variable {K : Type} [Field K]

/-- The product character on the inserted family is the literal active factor weight. -/
theorem nativeInsertedFamily_weight_product (f : E → Kˣ)
    (u : Strip (D v) (x v) (y v)) :
    (∏ w, nativeStripWeight (fun i ↦ (f (φ w i).val.1)⁻¹) (nativeInsertedFamily v h u w)) =
      nativeStripWeight (fun i ↦ (f (φ v i).val.1)⁻¹) u := by
  classical
  calc
    _ = nativeStripWeight (fun i ↦ (f (φ v i).val.1)⁻¹) (nativeInsertedFamily v h u v) := by
      apply Finset.prod_eq_single v
      · intro w _ hw
        rw [nativeInsertedFamily_ne v h u hw, nativeStationaryBetween_weight]
      · intro hv
        exact False.elim (hv (Finset.mem_univ v))
    _ = _ := by rw [nativeInsertedFamily_self]

/-- The common graph weight of the actual one-vertex square insertion. -/
def insertedStripWeight (f : E → Kˣ) (u : Strip (D v) (x v) (y v)) : Kˣ :=
  assembledStripWeight G φ f (nativeInsertedFamily v h u)

/-- Every pair of literal inserted strips with fixed ends has the same
nonzero graph-to-local coefficient ratio. -/
theorem insertedStripWeight_ratio (f : E → Kˣ)
    (u w : Strip (D v) (x v) (y v)) :
    insertedStripWeight G φ v h f u / nativeStripWeight (fun i ↦ (f (φ v i).val.1)⁻¹) u =
      insertedStripWeight G φ v h f w / nativeStripWeight (fun i ↦ (f (φ v i).val.1)⁻¹) w := by
  have hr := assembledStripWeight_ratio G φ f
    (nativeInsertedFamily v h u) (nativeInsertedFamily v h w)
  simpa only [nativeInsertedFamily_weight_product, insertedStripWeight] using hr

/-- Equal native coefficients give equal common graph coefficients after
literal insertion. No reference-path or endpoint-gauge choice is an input. -/
theorem insertedStripWeight_eq_of_local (f : E → Kˣ)
    (u w : Strip (D v) (x v) (y v))
    (hw : nativeStripWeight (fun i ↦ (f (φ v i).val.1)⁻¹) u =
      nativeStripWeight (fun i ↦ (f (φ v i).val.1)⁻¹) w) :
    insertedStripWeight G φ v h f u = insertedStripWeight G φ v h f w := by
  have hr := insertedStripWeight_ratio G φ v h f u w
  rw [hw] at hr
  exact div_left_inj.mp hr

/-- A whole finite family of actual local strips differs from its literal
insertions by one common unit, chosen from any member of that family. -/
theorem insertedStripWeight_common_ratio {ι : Type} [Nonempty ι]
    (f : E → Kˣ) (u : ι → Strip (D v) (x v) (y v)) :
    ∃ c : Kˣ, ∀ i, insertedStripWeight G φ v h f (u i) =
      c * nativeStripWeight (fun j ↦ (f (φ v j).val.1)⁻¹) (u i) := by
  let i₀ : ι := Classical.choice inferInstance
  refine ⟨insertedStripWeight G φ v h f (u i₀) /
    nativeStripWeight (fun j ↦ (f (φ v j).val.1)⁻¹) (u i₀), ?_⟩
  intro i
  exact (div_eq_iff_eq_mul).mp (insertedStripWeight_ratio G φ v h f (u i) (u i₀))

/-- Vanishing of a finite count of actual local strips survives insertion
into the common graph coefficient system. Only the finite sum is used. -/
theorem insertedStripWeight_sum_zero {ι : Type} [Fintype ι]
    (f : E → Kˣ) (u : ι → Strip (D v) (x v) (y v))
    (hz : ∑ i, (nativeStripWeight (fun j ↦ (f (φ v j).val.1)⁻¹) (u i) : K) = 0) :
    ∑ i, (insertedStripWeight G φ v h f (u i) : K) = 0 := by
  cases isEmpty_or_nonempty ι with
  | inl he => let := he; exact Finset.sum_eq_zero fun i _ ↦ isEmptyElim i
  | inr hn =>
    let := hn
    obtain ⟨c,hc⟩ := insertedStripWeight_common_ratio G φ v h f u
    simp_rw [hc, Units.val_mul]
    rw [← Finset.mul_sum, hz, mul_zero]

/-- In characteristic two the inserted equal-weight pair cancels in the
literal common graph coefficient system. -/
theorem insertedStripWeight_pair_sum_zero [CharP K 2] (f : E → Kˣ)
    (u w : Strip (D v) (x v) (y v))
    (hw : nativeStripWeight (fun i ↦ (f (φ v i).val.1)⁻¹) u =
      nativeStripWeight (fun i ↦ (f (φ v i).val.1)⁻¹) w) :
    (insertedStripWeight G φ v h f u : K) + insertedStripWeight G φ v h f w = 0 := by
  rw [insertedStripWeight_eq_of_local G φ v h f u w hw]
  exact CharTwo.add_self_eq_zero _

/-- The common graph weight of a literal insertion is unchanged by the
actual translation relation on the native factor. -/
theorem insertedStripWeight_translation (f : E → Kˣ)
    (u w : Strip (D v) (x v) (y v)) (a : ℝ)
    (ha : ∀ (s : ℝ) (t : ChordInterval),
      u.map (stripParameter s,t) = w.map (stripParameter (s+a),t)) :
    insertedStripWeight G φ v h f u = insertedStripWeight G φ v h f w :=
  insertedStripWeight_eq_of_local G φ v h f u w
    (nativeStripWeight_translation _ u w a ha)

/-- The literal inserted-square coefficient on the native translation quotient. -/
def insertedModuliWeight (f : E → Kˣ) (q : StripModuli (x v) (y v)) : Kˣ :=
  Quotient.lift (fun u ↦ insertedStripWeight G φ v h f u.val)
    (fun u w hw ↦ by
      obtain ⟨a,ha⟩ := hw
      exact insertedStripWeight_translation G φ v h f u.val w.val a ha) q

@[simp] theorem insertedModuliWeight_mk (f : E → Kˣ)
    (u : {u : Strip (D v) (x v) (y v) // u.Nonstationary}) :
    insertedModuliWeight G φ v h f (Quotient.mk (stripTranslation (x v) (y v)) u) =
      insertedStripWeight G φ v h f u.val := rfl

/-- The common nonzero ratio is defined on the literal native moduli quotient. -/
theorem insertedModuliWeight_ratio (f : E → Kˣ) (q r : StripModuli (x v) (y v)) :
    insertedModuliWeight G φ v h f q /
        nativeModuliWeight (fun i ↦ (f (φ v i).val.1)⁻¹) q =
      insertedModuliWeight G φ v h f r /
        nativeModuliWeight (fun i ↦ (f (φ v i).val.1)⁻¹) r := by
  induction q using Quotient.inductionOn with
  | h u =>
    induction r using Quotient.inductionOn with
    | h w => exact insertedStripWeight_ratio G φ v h f u.val w.val

/-- A zero finite count on the actual isolated native carrier remains zero
with the common graph insertion coefficients. Isolation and finiteness are
those of the existing native carrier. -/
theorem insertedIsolatedWeight_sum_zero [Fintype (IsolatedStrip (x v) (y v))]
    (f : E → Kˣ)
    (hz : ∑ q : IsolatedStrip (x v) (y v),
      (nativeModuliWeight (fun i ↦ (f (φ v i).val.1)⁻¹) q.val : K) = 0) :
    ∑ q : IsolatedStrip (x v) (y v), (insertedModuliWeight G φ v h f q.val : K) = 0 := by
  cases isEmpty_or_nonempty (IsolatedStrip (x v) (y v)) with
  | inl he => let := he; exact Finset.sum_eq_zero fun q _ ↦ isEmptyElim q
  | inr hn =>
    let q₀ : IsolatedStrip (x v) (y v) := Classical.choice hn
    let c := insertedModuliWeight G φ v h f q₀.val /
      nativeModuliWeight (fun i ↦ (f (φ v i).val.1)⁻¹) q₀.val
    have hc (q : IsolatedStrip (x v) (y v)) :
        insertedModuliWeight G φ v h f q.val =
          c * nativeModuliWeight (fun i ↦ (f (φ v i).val.1)⁻¹) q.val :=
      (div_eq_iff_eq_mul).mp (insertedModuliWeight_ratio G φ v h f q.val q₀.val)
    simp_rw [hc, Units.val_mul]
    rw [← Finset.mul_sum, hz, mul_zero]

/-- The existing canonical graph count receives exactly the constructed
insertion coefficient whenever its literal representative map is that insertion. -/
theorem canonicalStageCounts_weight_inserted
    {P : StripData (sphereProductForm (Dart E))}
    (chords : Fintype (HamiltonianChord P G.vertexConstraint (edgeStage (∅ : Finset E))))
    (rigid : ∀ a b : HamiltonianChord P G.vertexConstraint (edgeStage (∅ : Finset E)),
      Fintype (IsolatedStrip a b))
    {a b : HamiltonianChord P G.vertexConstraint (edgeStage (∅ : Finset E))}
    (f : E → Kˣ) (u : {u : Strip P a b // u.Nonstationary})
    (hu : IsOpen ({Quotient.mk (stripTranslation a b) u} : Set (StripModuli a b)))
    (w : Strip (D v) (x v) (y v))
    (hmap : u.val.map = assembledVertexSquare G φ
      (fun z ↦ (nativeInsertedFamily v h w z).map)) :
    stripWeight f ((canonicalStageCounts G φ ∅ P chords rigid).exponent
      ⟨Quotient.mk (stripTranslation a b) u,hu⟩) =
      insertedStripWeight G φ v h f w :=
  canonicalStageCounts_weight_assembled G φ chords rigid f u hu
    (nativeInsertedFamily v h w) hmap

/-- Vanishing of a native factor count transfers to a literal finite family
of isolated graph representatives with their canonical graph exponents. -/
theorem canonicalStageCounts_inserted_sum_zero {ι : Type} [Fintype ι]
    {P : StripData (sphereProductForm (Dart E))}
    (chords : Fintype (HamiltonianChord P G.vertexConstraint (edgeStage (∅ : Finset E))))
    (rigid : ∀ a b : HamiltonianChord P G.vertexConstraint (edgeStage (∅ : Finset E)),
      Fintype (IsolatedStrip a b))
    {a b : HamiltonianChord P G.vertexConstraint (edgeStage (∅ : Finset E))}
    (f : E → Kˣ) (u : ι → {u : Strip P a b // u.Nonstationary})
    (hu : ∀ i, IsOpen ({Quotient.mk (stripTranslation a b) (u i)} : Set (StripModuli a b)))
    (w : ι → Strip (D v) (x v) (y v))
    (hmap : ∀ i, (u i).val.map = assembledVertexSquare G φ
      (fun z ↦ (nativeInsertedFamily v h (w i) z).map))
    (hz : ∑ i, (nativeStripWeight (fun j ↦ (f (φ v j).val.1)⁻¹) (w i) : K) = 0) :
    ∑ i, (stripWeight f ((canonicalStageCounts G φ ∅ P chords rigid).exponent
      ⟨Quotient.mk (stripTranslation a b) (u i),hu i⟩) : K) = 0 := by
  simp_rw [canonicalStageCounts_weight_inserted G φ v h chords rigid f _ _ _ (hmap _)]
  exact insertedStripWeight_sum_zero G φ v h f w hz

end JainFirst.Pairwise.GraphCoefficients
