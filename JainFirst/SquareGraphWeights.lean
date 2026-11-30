module

public import JainFirst.FiniteFieldFlow
public import Mathlib.FieldTheory.Finite.GaloisField
public import JainFirst.PaperFaithful.Coefficients
public import JainFirst.SquareTrineBackground

/-! # The finite circulation and its chosen square roots (§5) -/

public noncomputable section

open scoped BigOperators
open JainFirst.Floer

namespace JainFirst.Graph

variable {V E : Type} [Fintype E]

/-- An extension with more elements than there are edges, including the empty graph. -/
abbrev WeightField (E : Type) [Fintype E] := GaloisField 2 (Fintype.card E + 1)

/-- The graph construction works over this one finite field. -/
theorem exists_finite_weightFlow (G : Graph V E) (hb : G.Bridgeless) :
    ∃ f : E → (WeightField E)ˣ, ∀ v, G.divergence (fun e => (f e : WeightField E)) v = 0 := by
  let := Fintype.ofFinite (WeightField E)
  have hc : Fintype.card E < Fintype.card (WeightField E) := by
    calc
      Fintype.card E < 2 ^ (Fintype.card E + 1) := (Nat.lt_succ_self _).trans Nat.lt_two_pow_self
      _ = Nat.card (WeightField E) := (GaloisField.card 2 _ (Nat.succ_ne_zero _)).symm
      _ = _ := Nat.card_eq_fintype_card
  obtain ⟨f, hf, hv⟩ := G.exists_nowhereZero_flow_of_card_lt _ hb hc
  exact ⟨fun e => Units.mk0 (f e) (hf e), hv⟩

/-- Both dart labels use the reciprocal of this edge's circulation. -/
@[expose] def finiteRoot (f : E → (WeightField E)ˣ) (d : Dart E) := (f d.1)⁻¹

/-- Scalar extension used by the existing ambient Floer category. -/
def weightEmbedding (E : Type) [Fintype E] : WeightField E →+* K :=
  (IsAlgClosed.lift : WeightField E →ₐ[ZMod 2] K).toRingHom

/-- Extend the already chosen root to the coefficient field of the native Floer category. -/
@[expose] def graphRoot (f : E → (WeightField E)ˣ) (d : Dart E) : Kˣ :=
  Units.map (weightEmbedding E).toMonoidHom (finiteRoot f d)

/-- Only these square weights enter the geometric construction in v2. -/
@[expose] def graphSquare (f : E → (WeightField E)ˣ) (d : Dart E) : Kˣ := graphRoot f d ^ 2

theorem finiteRoot_vertex (G : Graph V E) (f : E → (WeightField E)ˣ)
    (hf : ∀ v, G.divergence (fun e => (f e : WeightField E)) v = 0) (v : V) [Fintype (G.Incident v)] :
    ∑ d : G.Incident v, ((finiteRoot f d.val : WeightField E)⁻¹) = 0 := by
  simpa only [divergence_eq_sum_incident, CharTwo.neg_eq, ite_self, finiteRoot, Units.val_inv_eq_inv_val,
    inv_inv] using hf v

/-- In any ordering of a cubic vertex's darts the actual finite roots satisfy
the hypothesis of the local UCT lift and disc-weight formulas. -/
theorem finiteRoot_triple (G : Graph V E) (f : E → (WeightField E)ˣ)
    (hf : ∀ v, G.divergence (fun e => (f e : WeightField E)) v = 0)
    (v : V) (order : Fin 3 ≃ G.Incident v) :
    ∑ i, ((finiteRoot f (order i).val : WeightField E)⁻¹) = 0 := by
  let := Fintype.ofFinite (G.Incident v)
  exact (order.sum_comp (fun d => (finiteRoot f d.val : WeightField E)⁻¹)).trans (G.finiteRoot_vertex f hf v)

/-- The inverse square weights sum to zero at each vertex after scalar extension. -/
theorem graphSquare_vertex (G : Graph V E) (f : E → (WeightField E)ˣ)
    (hf : ∀ v, G.divergence (fun e => (f e : WeightField E)) v = 0) (v : V) [Fintype (G.Incident v)] :
    ∑ d : G.Incident v, ((graphSquare f d.val : K)⁻¹) = 0 := by
  let φ := weightEmbedding E
  have hv := congrArg ((frobenius K 2).comp φ) (G.finiteRoot_vertex f hf v)
  change ∑ d : G.Incident v, (φ (finiteRoot f d.val : WeightField E) ^ 2)⁻¹ = 0
  simpa only [RingHom.comp_apply, map_sum, map_zero, map_inv₀, frobenius_def, inv_pow] using hv

/-- Uniqueness of square roots in characteristic two identifies the native completion point. -/
theorem criticalRoots_graphSquare (f : E → (WeightField E)ˣ) :
    PaperFaithful.criticalRoots (graphSquare f) = graphRoot f := by
  funext d
  apply Units.ext
  apply (frobenius K 2).injective
  exact PaperFaithful.criticalRoots_sq _ d

end JainFirst.Graph

namespace JainFirst

/-- Relabelling vertices and edges by finite ordinals lifts the small graph result to
arbitrary universes, before choosing any Floer data or coefficients. -/
theorem jainFirst_of_small (h : JainFirstConjecture.{0,0}) : JainFirstConjecture.{u,v} := by
  classical
  intro V E _ _ G hb
  let ev := Fintype.equivFin V
  let ee := Fintype.equivFin E
  let H : Graph (Fin (Fintype.card V)) (Fin (Fintype.card E)) :=
    ⟨ev ∘ G.tail ∘ ee.symm, ev ∘ G.head ∘ ee.symm⟩
  have hH : H.Bridgeless := by
    intro cut e he
    obtain ⟨f, hne, hf⟩ := hb (cut ∘ ev) (ee.symm e) he
    exact ⟨ee f, fun heq => hne (ee.eq_symm_apply.mpr heq), by simpa [H] using hf⟩
  obtain ⟨x, hx, hxv⟩ := h H hH
  refine ⟨x ∘ ee, fun e => hx (ee e), fun v => ?_⟩
  have hd := hxv (ev v)
  simp only [Graph.divergence] at hd ⊢
  simpa [H, ← ee.sum_comp] using hd

end JainFirst
