module

public import JainFirst.NativeInterface.V2.HarmonicNormalizedSourceTransport
public import JainFirst.NativeInterface.V2.TrianglePlumbing
public import JainFirst.Floer.StableMarkedRigidity
import all JainFirst.NativeInterface.V2.TrianglePlumbing

/-!
# The normalized native source is a slice for reparametrization

The selected polygon chart (`JainFirst.Floer.V4.exists_graphPolygonSeed_localModel`) moves the
domain only through the normalized native source `harmonicNormalizedSource hn d₀`, whose
domains are normalized: output puncture at angle `0`, first input at `2π/3`, last input at
`4π/3`. Its domain parameter is therefore a slice for conformal reparametrization:

* `normalized_rigid`: a disc automorphism carrying the punctures of one normalized domain to
  those of another is the identity on the closed disc, and the two domains are equal.
* `harmonicNormalizedSource_slice`: for the literal source, such an automorphism between the
  domains at parameters `p` and `q` forces `p = q` and is the identity.
* `slice_of_conjugate`: the slice property survives moving every domain by one fixed disc
  automorphism (the transported chart is moved by a stable normalizer).

This is the domain half of "chart zeros are injective modulo reparametrization near the
centre" (see `Lift/ZeroInjective.lean`).
-/

public noncomputable section

open Function Set

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Lift

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2

/-- Two polygon domains with the same punctures are equal. -/
theorem polygonDomain_eq_of_puncture_eq {n : ℕ} {d e : PolygonDomain n}
    (h : ∀ i, d.puncture i = e.puncture i) : d = e := by
  have ha : d.angle = e.angle := by
    funext i
    exact Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp)
      ⟨d.angle_nonneg i, d.angle_lt i⟩ ⟨e.angle_nonneg i, e.angle_lt i⟩ (Subtype.ext (h i))
  cases d
  cases e
  cases ha
  rfl

/-- The three frame punctures of a normalized domain, as indices. -/
def frameIndex {n : ℕ} (hn : 2 ≤ n) : Fin 3 → Fin (n + 1) :=
  ![0, ⟨1, by omega⟩, Fin.last n]

/-- The three frame punctures of a normalized domain are those of the normalized triangle. -/
theorem puncture_frameIndex {n : ℕ} (hn : 2 ≤ n) {d : PolygonDomain n}
    (hd : d ∈ NormalizedDomain n) (j : Fin 3) :
    d.puncture (frameIndex hn j) = normalizedTriangle.puncture j := by
  obtain ⟨h0, hlast, h1⟩ := hd
  have hT : normalizedTriangle.angle = ![0, 2 * Real.pi / 3, 4 * Real.pi / 3] := rfl
  unfold PolygonDomain.puncture
  congr 3
  fin_cases j
  · simp only [frameIndex, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, hT]
    exact h0
  · simp only [frameIndex, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, hT]
    exact h1 _ rfl
  · simp only [frameIndex, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, hT]
    exact hlast

/-- **Rigidity of normalized domains.** A disc automorphism carrying the punctures of one
normalized domain to those of another is the identity on the closed disc, and the two
domains coincide. -/
theorem normalized_rigid {n : ℕ} (hn : 2 ≤ n) {d e : PolygonDomain n}
    (hd : d ∈ NormalizedDomain n) (he : e ∈ NormalizedDomain n) (f : DiscAutomorphism)
    (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i) :
    EqOn f.toFun id closedDisc ∧ d = e := by
  have hfix : ∀ j, f.toFun (normalizedTriangle.puncture j) = normalizedTriangle.puncture j := by
    intro j
    calc f.toFun (normalizedTriangle.puncture j) = f.toFun (d.puncture (frameIndex hn j)) := by
          rw [puncture_frameIndex hn hd j]
      _ = e.puncture (frameIndex hn j) := hf _
      _ = normalizedTriangle.puncture j := puncture_frameIndex hn he j
  have hid := DiscAutomorphism.eqOn_id_of_fixed_triangle f normalizedTriangle hfix
  refine ⟨hid, polygonDomain_eq_of_puncture_eq fun i ↦ ?_⟩
  rw [← hf i, hid (Metric.sphere_subset_closedBall (d.puncture_mem_discBoundary i)), id]

/-- **The literal normalized native source is a slice.** An automorphism between the domains
of `harmonicNormalizedSource hn d₀` at parameters `p` and `q` forces `p = q` and is the
identity on the closed disc. -/
theorem harmonicNormalizedSource_slice {n : ℕ} (hn : 2 ≤ n) (d₀ : NormalizedDomain n)
    {p q : Fin (n - 2) → ℝ} (f : DiscAutomorphism)
    (hf : ∀ i, f.toFun (((harmonicNormalizedSource hn d₀).domain p).puncture i) =
      ((harmonicNormalizedSource hn d₀).domain q).puncture i) :
    p = q ∧ EqOn f.toFun id closedDisc := by
  have hdom (r : Fin (n - 2) → ℝ) :
      (harmonicNormalizedSource hn d₀).domain r = (normalizedDomainArityHomeomorph n hn r).val := by
    rw [harmonicNormalizedSource_domain, harmonicNormalizedDomainChart_apply]
  have hmem (r : Fin (n - 2) → ℝ) : (harmonicNormalizedSource hn d₀).domain r ∈ NormalizedDomain n := by
    rw [hdom r]
    exact (normalizedDomainArityHomeomorph n hn r).2
  obtain ⟨hid, hpq⟩ := normalized_rigid hn (hmem p) (hmem q) f hf
  refine ⟨(normalizedDomainArityHomeomorph n hn).injective (Subtype.ext ?_), hid⟩
  rw [← hdom p, ← hdom q, hpq]

/-- **Slice property after a fixed conjugation.** If every domain `dom' p` is carried to
`dom p` by one fixed automorphism `g`, and `dom` is a slice, then so is `dom'`. -/
theorem slice_of_conjugate {P : Type*} {n : ℕ} {Q : Set P}
    (dom dom' : P → PolygonDomain n) (g : DiscAutomorphism)
    (hg : ∀ p i, g.toFun ((dom' p).puncture i) = (dom p).puncture i)
    (hslice : ∀ p ∈ Q, ∀ q ∈ Q, ∀ f : DiscAutomorphism,
      (∀ i, f.toFun ((dom p).puncture i) = (dom q).puncture i) →
        p = q ∧ EqOn f.toFun id closedDisc)
    {p q : P} (hp : p ∈ Q) (hq : q ∈ Q) (f : DiscAutomorphism)
    (hf : ∀ i, f.toFun ((dom' p).puncture i) = (dom' q).puncture i) :
    p = q ∧ EqOn f.toFun id closedDisc := by
  have hmem (r : P) (i : Fin (n + 1)) : (dom' r).puncture i ∈ closedDisc :=
    Metric.sphere_subset_closedBall ((dom' r).puncture_mem_discBoundary i)
  have hinv (r : P) (i : Fin (n + 1)) : g.invFun ((dom r).puncture i) = (dom' r).puncture i := by
    rw [← hg r i, g.inverse.1 (hmem r i)]
  let h := (g.symm.trans f).trans g
  have hh : ∀ i, h.toFun ((dom p).puncture i) = (dom q).puncture i := by
    intro i
    change g.toFun (f.toFun (g.invFun ((dom p).puncture i))) = _
    rw [hinv p i, hf i, hg q i]
  obtain ⟨hpq, hid⟩ := hslice p hp q hq h hh
  refine ⟨hpq, fun z hz ↦ ?_⟩
  have hgz : g.toFun z ∈ closedDisc := g.mapsTo_closed hz
  have := hid hgz
  change g.toFun (f.toFun (g.invFun (g.toFun z))) = g.toFun z at this
  rw [g.inverse.1 hz] at this
  have hfz : f.toFun z ∈ closedDisc := f.mapsTo_closed hz
  have h2 := congrArg g.invFun this
  rwa [g.inverse.1 hfz, g.inverse.1 hz] at h2

end JainFirst.Unconditional.Polygon.Lift
