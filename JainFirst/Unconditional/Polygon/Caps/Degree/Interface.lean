module

public import JainFirst.Unconditional.Polygon.Caps.CapOperator
public import JainFirst.Unconditional.Polygon.Caps.OutputCapPlanes
public import JainFirst.Native.BlockF2FibreTransport
public import JainFirst.DiscGaugedRiemannRoch
public import JainFirst.Floer.V4.PolygonCharts.AffineEndInverse

/-!
# The contract of node `cap-degree` (FROZEN interface)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c (linear gluing (11.9)), §11g (Lemma 11.11 and its
proof, (11.20), (11.21)), §11l (11.39). The index of a one-ended cap (Seidel's half-plane operator `D_{H,λ}`) is
computed over ONE host, the input cap of the first input end `firstInput hn` of an `AffineEndRadii` polygon, together
with the output cap of the same polygon, whose end chart is a translate of that end's chart.

This module only fixes the shared definitions and the statements that the three packages of the node prove:

* the generic cap operators `inCap R γ i L δ` (input cap of end `i`, path `γ`, depth `L`, weight `δ`) and
  `outCap R γ L δ` (output cap), the cap operator `capOperator` with the constant structure `capJ J` of the cap path;
  at the selected centre, `selectedInputCapOperator M i L γ` and `selectedOutputCapOperator M L γ` are these operators
  for `R = Rh`, `δ = δ⋆` (by `rfl`);
* the strip body of the gluing: `zPlanes σ₀ σ₁` (side `b` moves along the cap path `σ_b` for `s ∈ [-1, 1]`, constant
  before and after), `zOperator σ₀ σ₁ δ = ∂_s + J ∂_t` on it, the constant pair models `pairOperator J Λlo Λup δ`;
* the circle family `gzPlanes` of the glued loop (input cap planes near `ζ₁` and where the reference coordinate `s ≥ 2`,
  output cap planes near `ζ₀` and where `s ≤ -2`, the planes of the strip body in between);
* package A (host transports, exact changes of variables under disc automorphisms and constant fibre maps):
  `TransportK`, `TransportOut`, `TransportFibre`;
* package B (Seidel (11.9) for a strip body capped at both ends, excision into the closed disc of the host):
  `GZIdentity`.

The statements are `Prop`-valued definitions so that package C can be developed with them as hypotheses; the packages
export `theorem … : TransportK R V` etc. Do not change this file: changes go through the coordinator and are recorded
in `research/agents/cap_degree/STATE.md` §8.
-/

public noncomputable section

open Complex Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.Polygon.Caps JainFirst.DiscSobolev
open AffineEndRadiiCaps
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### The cap operators -/

/-- The constant complex structure of a cap path, as a continuous linear map (`= c.principal 0` for a transverse
model `c`). -/
abbrev capJ (J : AlmostComplexStructure V) : V →L[ℝ] V := J.toLinearMap.toContinuousLinearMap

/-- **The input cap operator** of end `i` with cap path `γ` at depth `L` and weight `δ`. -/
abbrev inCap {Ω : SymplecticForm V} {J : AlmostComplexStructure V} {Λs Λe : Submodule ℝ V}
    (γ : CapPath Ω J Λs Λe) (i : Fin (n + 1)) (L δ : ℝ) :
    PolygonW1p (inputCapSobolevData R i L δ) (inputCapDomain d) (inputCapPlanes R γ i L) 4 →L[ℝ]
      PolygonLp (V := V) (inputCapSobolevData R i L δ) 4 :=
  capOperator (inputCapSobolevData R i L δ) (inputCapDomain d) (inputCapPlanes R γ i L) (capJ J)

/-- **The output cap operator** with cap path `γ` (from the plane of the cap side `t' = 0` to the plane of the side
`t' = 1`) at depth `L` and weight `δ`. -/
abbrev outCap {Ω : SymplecticForm V} {J : AlmostComplexStructure V} {Λs Λe : Submodule ℝ V}
    (γ : CapPath Ω J Λs Λe) (L δ : ℝ) :
    PolygonW1p (outputCapSobolevData R L δ) (outputCapDomain d hn) (outputCapPlanes R γ L) 4 →L[ℝ]
      PolygonLp (V := V) (outputCapSobolevData R L δ) 4 :=
  capOperator (outputCapSobolevData R L δ) (outputCapDomain d hn) (outputCapPlanes R γ L) (capJ J)

/-! ### The strip body and the constant pairs -/

/-- **The planes of the strip body**: side `b` follows the cap path `σ_b` in the strip coordinate `s`, so the pair is
`(Λ₀, Λ₁)` for `s ≤ -1` and `(Λ₀', Λ₁')` for `s ≥ 1`. -/
def zPlanes {Ω : SymplecticForm V} {J : AlmostComplexStructure V} {Λ₀ Λ₁ Λ₀' Λ₁' : Submodule ℝ V}
    (σ₀ : CapPath Ω J Λ₀ Λ₀') (σ₁ : CapPath Ω J Λ₁ Λ₁') : Bool → ℝ → Submodule ℝ V :=
  fun b s ↦ if b then σ₁.plane s else σ₀.plane s

/-- **The strip body operator** `∂_s + J ∂_t` on the weighted strip completion with the planes `zPlanes σ₀ σ₁`. -/
abbrev zOperator {Ω : SymplecticForm V} {J : AlmostComplexStructure V} {Λ₀ Λ₁ Λ₀' Λ₁' : Submodule ℝ V}
    (σ₀ : CapPath Ω J Λ₀ Λ₀') (σ₁ : CapPath Ω J Λ₁ Λ₁') (δ : ℝ) :=
  stripConstantPrincipal (capJ J) δ (zPlanes σ₀ σ₁) 4

/-- **The constant strip model of a pair** (lower plane on the side `t = 0`, upper plane on `t = 1`). -/
abbrev pairOperator (J : AlmostComplexStructure V) (Λlo Λup : Submodule ℝ V) (δ : ℝ) :=
  stripConstantPrincipal (capJ J) δ (fun b _ ↦ if b then Λup else Λlo) 4

/-! ### The glued loop -/

/-- **The circle family of the glued loop of GZ**, read in the coordinates `(s, t) = R.chartCoordinate (firstInput hn) z`
of the reference input end: the input cap planes at `ζ₁ = d.puncture (firstInput hn)` and where `2 ≤ s`, the output
cap planes at `ζ₀ = d.puncture 0` and where `s ≤ -2`, and the planes of the strip body (side `t = 1` or `t = 0`) in
between. On the overlaps all three are the constant pairs, so the cut points are immaterial. -/
def gzPlanes {Ω : SymplecticForm V} {J : AlmostComplexStructure V} {Λ₀ Λ₁ Λ₀' Λ₁' : Submodule ℝ V}
    (γi : CapPath Ω J Λ₀' Λ₁') (γo : CapPath Ω J Λ₁ Λ₀) (σ₀ : CapPath Ω J Λ₀ Λ₀')
    (σ₁ : CapPath Ω J Λ₁ Λ₁') (L L' : ℝ) (z : ℂ) : Submodule ℝ V :=
  if z = d.puncture (firstInput hn) then inputCapPlanes R γi (firstInput hn) L 0 z
  else if z = d.puncture 0 then outputCapPlanes R γo L' 0 z
  else if 2 ≤ (R.chartCoordinate (firstInput hn) z).1 then inputCapPlanes R γi (firstInput hn) L 0 z
  else if (R.chartCoordinate (firstInput hn) z).1 ≤ -2 then outputCapPlanes R γo L' 0 z
  else zPlanes σ₀ σ₁ (decide ((R.chartCoordinate (firstInput hn) z).2 = 1))
    (R.chartCoordinate (firstInput hn) z).1

/-! ### Package A: host transports -/

variable (V) in
/-- **Transport `k → 1`** (package A): an input cap of any input end has the Fredholm property and the index of the
input cap of the first input end with the same path, depth and weight (Möbius map of the half-plane coordinate fixing
`ζ₀` and sending `ζ_k` to `ζ₁`, plus a conformal change of the core frame). -/
def TransportK : Prop :=
  ∀ (i : Fin (n + 1)), i ≠ 0 → ∀ {Ω : SymplecticForm V} {J : AlmostComplexStructure V}
    {Λs Λe : Submodule ℝ V} (γ : CapPath Ω J Λs Λe) (L δ : ℝ), 0 ≤ L →
    ((inCap R γ i L δ).IsFredholm ↔ (inCap R γ (firstInput hn) L δ).IsFredholm) ∧
      (inCap R γ i L δ).index = (inCap R γ (firstInput hn) L δ).index

variable (V) in
/-- **Transport `output → 1`** (package A): the output cap with path `γ` has the Fredholm property and the index of the
input cap of the first input end with the SAME path (the involution of the disc swapping `ζ₀` and `ζ₁` that maps the
input cap end coordinates `(s, t)` to the output cap end coordinates `(s, t)`; Seidel's reflected copy `H̄`). -/
def TransportOut : Prop :=
  ∀ {Ω : SymplecticForm V} {J : AlmostComplexStructure V} {Λs Λe : Submodule ℝ V}
    (γ : CapPath Ω J Λs Λe) (L δ : ℝ), 0 ≤ L →
    ((outCap R γ L δ).IsFredholm ↔ (inCap R γ (firstInput hn) L δ).IsFredholm) ∧
      (outCap R γ L δ).index = (inCap R γ (firstInput hn) L δ).index

variable (V) in
/-- **Transport by a constant fibre map** (package A): a constant real-linear isomorphism intertwining the two
complex structures and mapping the planes of one cap path onto those of the other identifies the two input caps. -/
def TransportFibre : Prop :=
  ∀ {Ω Ω' : SymplecticForm V} {J J' : AlmostComplexStructure V} {Λs Λe Λs' Λe' : Submodule ℝ V}
    (γ : CapPath Ω J Λs Λe) (γ' : CapPath Ω' J' Λs' Λe') (A : V ≃L[ℝ] V),
    (∀ v, A (capJ J v) = capJ J' (A v)) →
    (∀ x, γ'.plane x = (γ.plane x).map (A : V →ₗ[ℝ] V)) →
    ∀ (i : Fin (n + 1)) (L δ : ℝ), 0 ≤ L →
      ((inCap R γ i L δ).IsFredholm ↔ (inCap R γ' i L δ).IsFredholm) ∧
        (inCap R γ i L δ).index = (inCap R γ' i L δ).index

/-! ### Package B: the gluing formula for a strip body capped at both ends -/

variable (V) in
/-- **GZ** (package B; Seidel (11.9), proved by excision into the closed disc of the host): the strip body `Z` from
the pair `(Λ₀, Λ₁)` at `-∞` to `(Λ₀', Λ₁')` at `+∞`, the input cap of the first input end on its `+∞` end (path
`γi : Λ₀' → Λ₁'`) and the output cap on its `-∞` end (path `γo : Λ₁ → Λ₀`, from the upper to the lower plane) glue to
the closed-disc operator of the loop `gzPlanes`, mapped to `Fin rk → ℂ` by any constant complex-linear gauge `A`:
`Z` is Fredholm and `ind Z + (ind C_in + ind C_out) = rk + μ`. -/
def GZIdentity : Prop :=
  ∀ (rk : ℕ), Module.finrank ℝ V = 2 * rk →
  ∀ (Ω : SymplecticForm V) (J : AlmostComplexStructure V), Ω.Compatible J →
  ∀ (A : V ≃L[ℝ] (Fin rk → ℂ)), (∀ v, A (capJ J v) = Complex.I • A v) →
  ∀ {Λ₀ Λ₁ Λ₀' Λ₁' : Submodule ℝ V}, Disjoint Λ₀ Λ₁ → Disjoint Λ₀' Λ₁' →
  ∀ (σ₀ : CapPath Ω J Λ₀ Λ₀') (σ₁ : CapPath Ω J Λ₁ Λ₁') (γi : CapPath Ω J Λ₀' Λ₁')
    (γo : CapPath Ω J Λ₁ Λ₀) (L L' δ : ℝ), 3 ≤ L → 3 ≤ L' → 0 ≤ δ →
    (pairOperator J Λ₀ Λ₁ δ).IsInvertible → (pairOperator J Λ₀' Λ₁' δ).IsInvertible →
    (zOperator σ₀ σ₁ δ).IsFredholm ∧
      ∃ Λ : TotallyRealLoop (Fin rk → ℂ),
        (∀ z : Circle, circlePlanes Λ z =
          (gzPlanes R γi γo σ₀ σ₁ L L' (z : ℂ)).map (A : V →ₗ[ℝ] (Fin rk → ℂ))) ∧
        (zOperator σ₀ σ₁ δ).index + ((inCap R γi (firstInput hn) L δ).index + (outCap R γo L' δ).index) =
          (rk : ℤ) + Λ.maslovIndex

end JainFirst.Unconditional.Polygon.Caps.Degree
