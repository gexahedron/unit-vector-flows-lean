module

public import JainFirst.Floer.SplitProductGeneratorsCore
import all JainFirst.Floer.StripCore

/-!
# Pairing actual Floer strips for globally split data

The equation and the geometric energy split on the entire strip. In particular,
pairing factor solutions gives a genuine solution for the product `StripData`.
This does not assert Fredholm regularity or identify isolated polygon moduli with
index-one strip translation classes; those are separate analytic obligations.
-/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.SplitProduct

variable {E H M F G N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {formA : SmoothTwoForm I M} {formB : SmoothTwoForm J N}
  (A : StripData formA) (B : StripData formB) (P : StripData (formA.prod formB))
  (hAform : formA.IsNondegenerate) (hBform : formB.IsNondegenerate)
  (hH : ∀ t p, P.hamiltonian (t, p) = A.hamiltonian (t, p.1) + B.hamiltonian (t, p.2))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem strip_differentiable {u : C(ChordInterval × ChordInterval, M)}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (stripMap u) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (stripMap u) z := by
  have ho : IsOpen (openStrip : Set (ℝ × ℝ)) := isOpen_Ioo.preimage continuous_snd
  have hd : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) I (stripMap u) openStrip :=
    (hu.mono fun _ h ↦ Ioo_subset_Icc_self h).mdifferentiableOn (by simp)
  exact hd.mdifferentiableAt (ho.mem_nhds hz)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold I ∞ M] [IsManifold J ∞ N] in
private theorem strip_derivative_pair
    {u : C(ChordInterval × ChordInterval, M)} {v : C(ChordInterval × ChordInterval, N)}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (stripMap u) closedStrip)
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (stripMap v) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) (w : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod J) (stripMap (u.prodMk v)) z w =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u) z w,
        mfderiv 𝓘(ℝ, ℝ × ℝ) J (stripMap v) z w) := by
  change mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod J)
    (fun z ↦ (stripMap u z, stripMap v z)) z w = _
  rw [mfderiv_prodMk (strip_differentiable hu hz) (strip_differentiable hv hz)]
  rfl

include hAform hBform hH

/-- The perturbed time derivative of paired maps is the pair of perturbed derivatives. -/
theorem stripTimeDerivative_pair
    {u : C(ChordInterval × ChordInterval, M)} {v : C(ChordInterval × ChordInterval, N)}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (stripMap u) closedStrip)
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (stripMap v) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    stripTimeDerivative P (u.prodMk v) z =
      (stripTimeDerivative A u z, stripTimeDerivative B v z) := by
  rw [stripTimeDerivative, strip_derivative_pair hu hv hz,
    hamiltonianVectorField_split A B P hAform hBform hH]
  rfl

/-- Additivity of the actual strip energy density for the product form and Hamiltonian. -/
theorem stripDensity_pair
    {u : C(ChordInterval × ChordInterval, M)} {v : C(ChordInterval × ChordInterval, N)}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (stripMap u) closedStrip)
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (stripMap v) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    stripDensity P (u.prodMk v) z = stripDensity A u z + stripDensity B v z := by
  rw [stripDensity, strip_derivative_pair hu hv hz,
    stripTimeDerivative_pair A B P hAform hBform hH hu hv hz,
    SmoothTwoForm.eval₂_prod]
  simp only [Manifold.tangentSpaceProdEquiv_apply]
  rfl

variable
  (hJ : ∀ (t : ℝ) (p : M × N) (w : TangentSpace (I.prod J) p),
    P.complexStructure.tangentEndomorphism (t, p) w =
      (A.complexStructure.tangentEndomorphism (t, p.1) w.1,
        B.complexStructure.tangentEndomorphism (t, p.2) w.2))

include hJ

/-- For globally split data the product Floer equation is precisely the two factor equations. -/
theorem stripEquation_pair_iff
    {u : C(ChordInterval × ChordInterval, M)} {v : C(ChordInterval × ChordInterval, N)}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (stripMap u) closedStrip)
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) J ∞ (stripMap v) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (I.prod J) (stripMap (u.prodMk v)) z (1, 0) +
      P.complexStructure.tangentEndomorphism (z.2, stripMap (u.prodMk v) z)
        (stripTimeDerivative P (u.prodMk v) z) = 0) ↔
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u) z (1, 0) +
      A.complexStructure.tangentEndomorphism (z.2, stripMap u z)
        (stripTimeDerivative A u z) = 0) ∧
    (mfderiv 𝓘(ℝ, ℝ × ℝ) J (stripMap v) z (1, 0) +
      B.complexStructure.tangentEndomorphism (z.2, stripMap v z)
        (stripTimeDerivative B v z) = 0) := by
  rw [strip_derivative_pair hu hv hz,
    stripTimeDerivative_pair A B P hAform hBform hH hu hv hz, hJ]
  exact Prod.ext_iff

variable {L₀ L₁ : Set M} {K₀ K₁ : Set N}
  {a a' : HamiltonianChord A L₀ L₁} {b b' : HamiltonianChord B K₀ K₁}

/-- Pairing actual factor strips gives an actual product strip for globally split data. -/
def stripPair (u : Strip A a a') (v : Strip B b b') :
    Strip P (chordPair A B P hAform hBform hH a b)
      (chordPair A B P hAform hBform hH a' b') where
  map := u.map.prodMk v.map
  atOutput t := Prod.ext (u.atOutput t) (v.atOutput t)
  atInput t := Prod.ext (u.atInput t) (v.atInput t)
  atLower s := ⟨u.atLower s, v.atLower s⟩
  atUpper s := ⟨u.atUpper s, v.atUpper s⟩
  smooth := by
    change ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod J) ∞
      (fun z ↦ (stripMap u.map z, stripMap v.map z)) closedStrip
    exact u.smooth.prodMk v.smooth
  equation z hz := (stripEquation_pair_iff A B P hAform hBform hH hJ
    u.smooth v.smooth hz).mpr ⟨u.equation z hz, v.equation z hz⟩
  finiteEnergy := (u.finiteEnergy.add v.finiteEnergy).congr_fun
    (fun z hz ↦ (stripDensity_pair A B P hAform hBform hH u.smooth v.smooth hz).symm)
    (isOpen_Ioo.preimage continuous_snd).measurableSet

/-- The energy of the paired strip is the sum of the actual factor energies. -/
theorem stripPair_energy (u : Strip A a a') (v : Strip B b b') :
    (stripPair A B P hAform hBform hH hJ u v).energy = u.energy + v.energy := by
  change (∫ z in openStrip, stripDensity P (u.map.prodMk v.map) z) = _
  calc
    _ = ∫ z in openStrip, (stripDensity A u.map z + stripDensity B v.map z) := by
      apply setIntegral_congr_fun
        (show MeasurableSet (openStrip : Set (ℝ × ℝ)) from
          (isOpen_Ioo.preimage continuous_snd).measurableSet)
      intro z hz
      exact stripDensity_pair A B P hAform hBform hH u.smooth v.smooth hz
    _ = _ := integral_add u.finiteEnergy v.finiteEnergy

omit hAform hBform hH hJ

omit [FiniteDimensional ℝ E] in
/-- A stationary strip is the chord itself at every translation coordinate, including
the compactified ends. It need not be constant as a function of strip time. -/
def StationaryStrip (u : Strip A a a') : Prop :=
  ∀ z, u.map z = a.val z.2

omit [FiniteDimensional ℝ E] in
/-- A stationary strip has the same input and output chord. -/
theorem stationaryStrip_endpoints (u : Strip A a a') (hu : StationaryStrip A u) : a' = a := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  exact (u.atOutput t).symm.trans (hu (chordStart, t))

omit [FiniteDimensional ℝ E] in
/-- With fixed ends there is at most one stationary strip. -/
theorem stationaryStrip_unique (u v : Strip A a a')
    (hu : StationaryStrip A u) (hv : StationaryStrip A v) : u = v := by
  have hm : u.map = v.map := ContinuousMap.ext fun z ↦ (hu z).trans (hv z).symm
  cases u
  cases v
  cases hm
  rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The actual strip types satisfy the single-active-factor conclusion as soon as the
stationary index-zero and regular nonstationary positive-index statements are supplied.
These are the precise remaining dimension inputs, separately from energy additivity. -/
theorem one_active_pair (ia : Strip A a a' → ℤ) (ib : Strip B b b' → ℤ)
    (hsa : ∀ u, StationaryStrip A u → ia u = 0)
    (hsb : ∀ v, StationaryStrip B v → ib v = 0)
    (hpa : ∀ u, ¬StationaryStrip A u → 0 < ia u)
    (hpb : ∀ v, ¬StationaryStrip B v → 0 < ib v)
    (u : Strip A a a') (v : Strip B b b') (hindex : ia u + ib v = 1) :
    (ia u = 1 ∧ ¬StationaryStrip A u ∧ StationaryStrip B v) ∨
      (StationaryStrip A u ∧ ib v = 1 ∧ ¬StationaryStrip B v) := by
  classical
  by_cases ha : StationaryStrip A u
  · have hz := hsa u ha
    have hnv : ¬StationaryStrip B v := fun hv ↦ by have := hsb v hv; omega
    exact Or.inr ⟨ha, by omega, hnv⟩
  · have hpos := hpa u ha
    by_cases hb : StationaryStrip B v
    · have hz := hsb v hb
      exact Or.inl ⟨by omega, ha, hb⟩
    · have := hpb v hb
      omega

end JainFirst.Floer.SplitProduct
