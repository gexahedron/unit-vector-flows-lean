module

public import JainFirst.Floer.Strip
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Floer polygons with strip-like ends

The codomain of the end evaluation is a chord path. At each marked point the
map approaches that path along the chosen conformal end coordinates. The
domain-dependent Hamiltonian perturbation is a one-form in the disc coordinates.
-/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

/-- A counterclockwise list of boundary punctures with the output at the initial angle. -/
structure PolygonDomain (n : ℕ) where
  /-- The angle of each puncture. -/
  angle : Fin (n + 1) → ℝ
  /-- Angles are in a single turn around the circle. -/
  angle_nonneg : ∀ i, 0 ≤ angle i
  /-- The upper bound for the angle. -/
  angle_lt : ∀ i, angle i < 2 * Real.pi
  /-- The punctures are distinct and in the specified order. -/
  ordered : StrictMono angle

namespace PolygonDomain

variable {n : ℕ}

/-- The points removed from the closed disc. -/
def puncture (d : PolygonDomain n) (i : Fin (n + 1)) : ℂ :=
  Complex.exp ((d.angle i : ℂ) * Complex.I)

/-- The disc minus the punctures, including its labelled open boundary arcs. -/
def surface (d : PolygonDomain n) : Set ℂ :=
  closedDisc \ range d.puncture

/-- The boundary arc preceding a puncture, with a wrapped interval before the output. -/
def side (d : PolygonDomain n) (i : Fin (n + 1)) : Set ℂ :=
  (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) ''
    Ioo (if i.val = 0 then d.angle (Fin.last n) - 2 * Real.pi
      else d.angle ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩) (d.angle i)


/-- A polygon puncture lies on the boundary circle. -/
theorem puncture_mem_discBoundary (d : PolygonDomain n) (i : Fin (n + 1)) :
    d.puncture i ∈ discBoundary := by
  rw [mem_sphere_zero_iff_norm, puncture, Complex.norm_exp, Complex.mul_re]
  simp

/-- A conformal change of marked domain maps the punctured surface to the punctured surface. -/
theorem mapsTo_surface_of_punctures {d e : PolygonDomain n} (f : DiscAutomorphism)
    (h : ∀ i, f.toFun (d.puncture i) = e.puncture i) :
    MapsTo f.toFun d.surface e.surface := by
  intro z hz
  refine ⟨f.mapsTo_closed hz.1, ?_⟩
  rintro ⟨i, hi⟩
  have hp := sphere_subset_closedBall (d.puncture_mem_discBoundary i)
  have H := congrArg f.invFun ((h i).trans hi)
  rw [f.inverse.1 hp, f.inverse.1 hz.1] at H
  exact hz.2 ⟨i, H⟩

end PolygonDomain

/-- The half-strip of the negative output end or a positive input end. -/
def endHalfStrip (out : Bool) : Set (ℝ × ℝ) :=
  {z | (if out then z.1 ≤ 0 else 0 ≤ z.1) ∧ z.2 ∈ Icc 0 1}

/-- The length-coordinate filter towards the removed end. -/
def endFilter (out : Bool) : Filter ℝ :=
  if out then atBot else atTop

/-- A strip-like end is a holomorphic chart onto a punctured neighborhood, including the
two sides mapping to the boundary. -/
structure StripLikeEnd {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) where
  /-- The chart in strip coordinates. -/
  toFun : ℝ × ℝ → ℂ
  /-- Smoothness up to the two straight edges. -/
  smooth : ContDiffOn ℝ ∞ toFun (endHalfStrip (decide (i = 0)))
  /-- The chart is injective on its half-strip. -/
  inj : InjOn toFun (endHalfStrip (decide (i = 0)))
  /-- Both side edges land in the circle. -/
  boundary : ∀ z ∈ endHalfStrip (decide (i = 0)),
    (z.2 = 0 ∨ z.2 = 1) → toFun z ∈ discBoundary
  /-- The chart takes values in the punctured disc. -/
  mapsTo_surface : MapsTo toFun (endHalfStrip (decide (i = 0))) d.surface
  /-- Its interior lands in the interior of the disc. -/
  mapsTo_interior : ∀ z ∈ interior (endHalfStrip (decide (i = 0))), toFun z ∈ openDisc
  /-- The differential intertwines the two complex structures. -/
  conformal : ∀ z ∈ interior (endHalfStrip (decide (i = 0))),
    fderiv ℝ toFun z (0, 1) = Complex.I * fderiv ℝ toFun z (1, 0)
  /-- The end approaches the puncture uniformly in the time coordinate. -/
  tendsTo_puncture : TendstoUniformlyOn (fun s t ↦ toFun (s, t))
    (fun _ ↦ d.puncture i) (endFilter (decide (i = 0))) (Icc 0 1)
  /-- The image contains a neighborhood of the puncture in the punctured source. -/
  neighborhood : toFun '' endHalfStrip (decide (i = 0)) ∈ 𝓝[d.surface] (d.puncture i)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} (d : PolygonDomain n) (form : SmoothTwoForm I M)

/-- A domain-dependent Hamiltonian one-form and compatible almost complex structure. -/
structure PolygonData where
  /-- The coefficient of the real-coordinate one-form. -/
  hamiltonianReal : ℂ → M → ℝ
  /-- The coefficient of the imaginary-coordinate one-form. -/
  hamiltonianImag : ℂ → M → ℝ
  /-- The real coefficient is jointly smooth away from the ends. -/
  smoothReal : ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞
    (fun p : ℂ × M ↦ hamiltonianReal p.1 p.2) (d.surface ×ˢ univ)
  /-- The imaginary coefficient is jointly smooth away from the ends. -/
  smoothImag : ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞
    (fun p : ℂ × M ↦ hamiltonianImag p.1 p.2) (d.surface ×ˢ univ)
  /-- The target structure at each source point. -/
  complexStructure : ℂ → SmoothAlmostComplexStructure I M
  /-- The endomorphism family is jointly smooth away from the punctures. -/
  smoothStructure : ContMDiffOn (𝓘(ℝ, ℂ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun p : ℂ × M ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E)
      (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2
      ((complexStructure p.1).toEndomorphism p.2)) (d.surface ×ˢ univ)
  /-- The structures are compatible with the same symplectic form. -/
  compatible : ∀ z ∈ d.surface, form.Compatible (complexStructure z)
  /-- The conformal end charts. -/
  endChart : ∀ i, StripLikeEnd d i
  /-- The half-strip images are disjoint. -/
  separatedEnds : Pairwise fun i j ↦
    Disjoint ((endChart i).toFun '' endHalfStrip (decide (i = 0)))
      ((endChart j).toFun '' endHalfStrip (decide (j = 0)))

variable {d form} (D : PolygonData d form)

namespace PolygonData

/-- The two perturbed derivatives in the complex coordinate directions. -/
def derivative (u : ℂ → M) (z : ℂ) (v : ℂ) : TangentSpace I (u z) :=
  mfderiv 𝓘(ℝ, ℂ) I u z v -
    v.re • form.hamiltonianVectorField (D.hamiltonianReal z) (u z) -
    v.im • form.hamiltonianVectorField (D.hamiltonianImag z) (u z)

/-- The geometric energy density in the standard complex coordinates on the disc. -/
def energyDensity (u : ℂ → M) (z : ℂ) : ℝ :=
  form.eval₂ (u z) (D.derivative u z 1) (D.derivative u z Complex.I)

end PolygonData

/-- A finite-energy perturbed polygon with fixed labelled arcs and limiting chords. -/
structure Polygon (L : Fin (n + 1) → Set M) (chord : Fin (n + 1) → C(ChordInterval, M)) where
  /-- The underlying map on the punctured disc. -/
  toFun : ℂ → M
  /-- The map is smooth up to the boundary off the punctures. -/
  smooth : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ toFun d.surface
  /-- The Lagrangian condition along each arc. -/
  onSide : ∀ i, MapsTo toFun (d.side i) (L i)
  /-- The perturbed holomorphic equation in the interior. -/
  equation : ∀ z ∈ openDisc,
    D.derivative toFun z Complex.I = D.complexStructure z (toFun z) (D.derivative toFun z 1)
  /-- The energy density is integrable. -/
  finiteEnergy : IntegrableOn (D.energyDensity toFun) openDisc
  /-- The ends converge to their chords, uniformly in time. -/
  asymptotic : ∀ i, TendstoUniformlyOn
    (fun s (t : ChordInterval) ↦ toFun ((D.endChart i).toFun (s, t)))
    (chord i) (endFilter (decide (i = 0))) univ

variable {D} {L : Fin (n + 1) → Set M} {chord : Fin (n + 1) → C(ChordInterval, M)}

/-- The energy of an individual polygon. -/
def Polygon.energy (u : Polygon D L chord) : ℝ :=
  ∫ z in openDisc, D.energyDensity u.toFun z


/-- The parametrized polygons for a fixed choice of perturbations per marked domain. -/
abbrev PolygonConfigurations (aux : ∀ d : PolygonDomain n, PolygonData d form)
    (L : Fin (n + 1) → Set M) (chord : Fin (n + 1) → C(ChordInterval, M)) :=
  Σ d : PolygonDomain n, Polygon (aux d) L chord

variable (aux : ∀ d : PolygonDomain n, PolygonData d form)

/-- Configurations are identified by a biholomorphism matching the labelled punctures and maps. -/
def polygonReparametrization (L : Fin (n + 1) → Set M)
    (chord : Fin (n + 1) → C(ChordInterval, M)) :
    Setoid (PolygonConfigurations aux L chord) where
  r u v := ∃ f : DiscAutomorphism,
    (∀ i, f.toFun (u.1.puncture i) = v.1.puncture i) ∧
      EqOn u.2.toFun (v.2.toFun ∘ f.toFun) u.1.surface
  iseqv := by
    refine ⟨fun u ↦ ⟨DiscAutomorphism.refl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩, ?_, ?_⟩
    · rintro u v ⟨f, hf, hu⟩
      have hg (i : Fin (n + 1)) : f.invFun (v.1.puncture i) = u.1.puncture i := by
        rw [← hf i]
        exact f.inverse.1 (sphere_subset_closedBall (u.1.puncture_mem_discBoundary i))
      refine ⟨f.symm, hg, fun z hz ↦ ?_⟩
      have hmem := v.1.mapsTo_surface_of_punctures f.symm hg hz
      exact ((hu hmem).trans (congrArg v.2.toFun (f.inverse.2 hz.1))).symm
    · rintro u v w ⟨f, hf, hu⟩ ⟨g, hg, hv⟩
      refine ⟨f.trans g, fun i ↦ (congrArg g.toFun (hf i)).trans (hg i), fun z hz ↦ ?_⟩
      exact (hu hz).trans (hv (u.1.mapsTo_surface_of_punctures f hf hz))

/-- The geometric polygon moduli with specified boundary labels and limiting chords. -/
def PolygonModuli (L : Fin (n + 1) → Set M) (chord : Fin (n + 1) → C(ChordInterval, M)) :=
  Quotient (polygonReparametrization aux L chord)

end JainFirst.Floer
