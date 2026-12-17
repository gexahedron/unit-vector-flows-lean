module

public import JainFirst.Floer.UnaryStripTransport
public import JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.NativeInterface.V2.StableNormalization
import JainFirst.Floer.V4.RelativeRescaling
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Rigidity of the marked normalization

Keeping two of the fixed punctures identifies the automorphism with a full
strip translation. The third fixed point lies on that strip and forces the
translation parameter to be zero. The normalized domains and normalizing
maps therefore agree under a marked change of coordinates.
-/

public noncomputable section

open Function Metric Set

namespace JainFirst.Floer.DiscAutomorphism

open UnaryStrip

private def triangleFirstTwo (d : PolygonDomain 2) : PolygonDomain 1 where
  angle i := d.angle i.castSucc
  angle_nonneg i := d.angle_nonneg i.castSucc
  angle_lt i := d.angle_lt i.castSucc
  ordered := fun i j h ↦ d.ordered (show i.castSucc < j.castSucc from h)

/-- A disc automorphism fixing three labelled boundary punctures is the identity on the closed disc. -/
theorem eqOn_id_of_fixed_triangle (f : DiscAutomorphism) (d : PolygonDomain 2)
    (hf : ∀ i, f.toFun (d.puncture i) = d.puncture i) : EqOn f.toFun id closedDisc := by
  let e := triangleFirstTwo d
  have hmarks (i : Fin 2) : f.toFun (e.puncture i) = e.puncture i := hf i.castSucc
  have hthird : d.puncture 2 ∈ e.surface := by
    refine ⟨sphere_subset_closedBall (d.puncture_mem_discBoundary 2), ?_⟩
    rintro ⟨i, hi⟩
    have hi' : d.puncture i.castSucc = d.puncture 2 := hi
    have he := V4.polygonDomain_puncture_injective d hi'
    have hv : i.val = 2 := congrArg Fin.val he
    omega
  obtain ⟨shift, hshift⟩ := unaryFullStripChart_equivariant e e f hmarks
  obtain ⟨p, hp, hpz⟩ := (unaryFullStripChart_bijOn e).surjOn hthird
  have hchart : unaryFullStripChart e p = unaryFullStripChart e (p.1 + shift, p.2) := by
    calc
      unaryFullStripChart e p = d.puncture 2 := hpz
      _ = f.toFun (d.puncture 2) := (hf 2).symm
      _ = f.toFun (unaryFullStripChart e p) := congrArg f.toFun hpz.symm
      _ = _ := hshift p hp
  have he := (unaryFullStripChart_bijOn e).injOn hp
    (show (p.1 + shift, p.2) ∈ closedStrip from hp) hchart
  have hlength : p.1 = p.1 + shift := congrArg Prod.fst he
  have hzero : shift = 0 := by linarith
  intro z hz
  by_cases hpuncture : z ∈ range e.puncture
  · obtain ⟨i, rfl⟩ := hpuncture
    exact hmarks i
  · obtain ⟨q, hq, rfl⟩ := (unaryFullStripChart_bijOn e).surjOn ⟨hz, hpuncture⟩
    simpa only [hzero, add_zero, Prod.mk.eta, id_eq] using hshift q hq

end JainFirst.Floer.DiscAutomorphism

namespace JainFirst.NativeInterface.V2

open Floer

private theorem normalized_frame_puncture {n : ℕ} (hn : 2 ≤ n) (d : Domain n) (i : Fin 3) :
    (stableNormalizedDomain hn d).val.puncture (frameIndex hn i) = normalizedTriangle.puncture i := by
  have hangle : (stableNormalizedDomain hn d).val.angle (frameIndex hn i) =
      normalizedTriangle.angle i := by
    by_cases hi : i = 0
    · subst i
      change normalizedAngle hn d 0 = normalizedTriangle.angle 0
      rw [normalizedTriangle_mem.1]
      simp [normalizedAngle]
    · exact normalizedAngle_frame hn d i hi
  exact congrArg (fun a : ℝ ↦ Complex.exp ((a : ℂ) * Complex.I)) hangle

private theorem domain_eq_of_punctures {n : ℕ} (d e : Domain n)
    (h : ∀ i, d.puncture i = e.puncture i) : d = e := by
  have ha : d.angle = e.angle := by
    funext i
    exact Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp)
      ⟨d.angle_nonneg i, d.angle_lt i⟩ ⟨e.angle_nonneg i, e.angle_lt i⟩ (Subtype.ext (h i))
  cases d
  cases e
  cases ha
  rfl

/-- Marked reparametrization preserves the stable normalized domain and intertwines the two
normalizing maps on the full closed disc. -/
theorem stableNormalization_equivariant {n : ℕ} (hn : 2 ≤ n) (d e : Domain n)
    (f : DiscAutomorphism) (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i) :
    stableNormalizedDomain hn d = stableNormalizedDomain hn e ∧
      EqOn ((stableNormalizer hn e).toFun ∘ f.toFun) (stableNormalizer hn d).toFun closedDisc := by
  let D := (stableNormalizedDomain hn d).val
  let E := (stableNormalizedDomain hn e).val
  let a := stableNormalizer hn d
  let b := stableNormalizer hn e
  let g := a.symm.trans (f.trans b)
  have hg (i : Fin (n + 1)) : g.toFun (D.puncture i) = E.puncture i := by
    change b.toFun (f.toFun (a.invFun (D.puncture i))) = E.puncture i
    rw [show a.invFun (D.puncture i) = d.puncture i from stableNormalizer_inv_puncture hn d i,
      hf, show b.toFun (e.puncture i) = E.puncture i from stableNormalizer_puncture hn e i]
  have hfixed (i : Fin 3) : g.toFun (normalizedTriangle.puncture i) =
      normalizedTriangle.puncture i := by
    calc
      g.toFun (normalizedTriangle.puncture i) = g.toFun (D.puncture (frameIndex hn i)) :=
        congrArg g.toFun (normalized_frame_puncture hn d i).symm
      _ = E.puncture (frameIndex hn i) := hg _
      _ = _ := normalized_frame_puncture hn e i
  have hid := g.eqOn_id_of_fixed_triangle normalizedTriangle hfixed
  refine ⟨Subtype.ext (domain_eq_of_punctures D E fun i ↦ ?_), fun z hz ↦ ?_⟩
  · exact (hid (sphere_subset_closedBall (D.puncture_mem_discBoundary i))).symm.trans (hg i)
  · have h := hid (a.mapsTo_closed hz)
    change b.toFun (f.toFun (a.invFun (a.toFun z))) = a.toFun z at h
    rw [a.inverse.1 hz] at h
    exact h

end JainFirst.NativeInterface.V2
