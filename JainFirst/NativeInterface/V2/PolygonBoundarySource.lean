module

public import JainFirst.NativeInterface.V2.AffineDomainTransportCoordinates
import all JainFirst.NativeInterface.V2.AffineDomainTransportCoordinates
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-! Local holomorphic coordinates at every nonpunctured labelled side of
an actual stable polygon. -/

public noncomputable section

open Complex Function Metric Set TauCeti TopologicalSpace
open scoped ContDiff Topology

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

open JainFirst.Floer DomainTree

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2250000

variable {n : ℕ} (d : Domain (n+1))

/-- The actual inverse half-plane coordinate maps the open upper half-plane
to the original physical interior. -/
theorem fromOutputHalfPlane_mem_openDisc {z : ℂ} (hz : 0 < z.im) :
    fromOutputHalfPlane d z ∈ openDisc := by
  have h := bijOn_sub_I_div_add_I_upperHalfPlaneSet.mapsTo hz
  have hnorm : ‖cayley z‖ < 1 := mem_ball_zero_iff.1 h
  have hunit : ‖d.puncture 0‖ = 1 := mem_sphere_zero_iff_norm.1 (d.puncture_mem_discBoundary 0)
  rw [fromOutputHalfPlane, outputFrame_invFun_eq, mem_ball_zero_iff, norm_mul, hunit, one_mul]
  exact hnorm

/-- Its complex derivative is the actual nonzero Cayley direction. -/
theorem hasDerivAt_fromOutputHalfPlane {z : ℂ} (hz : z + Complex.I ≠ 0) :
    HasDerivAt (fromOutputHalfPlane d) (d.puncture 0 * (2 * Complex.I / (z + Complex.I)^2)) z := by
  have hz' : HasDerivAt (fun q : ℂ ↦ (q - Complex.I) / (q + Complex.I))
      (2 * Complex.I / (z + Complex.I)^2) z := by
    have h := ((hasDerivAt_id z).sub_const Complex.I).div ((hasDerivAt_id z).add_const Complex.I) hz
    have hc : (1 * (id z + Complex.I) - (id z - Complex.I) * 1) / (id z + Complex.I)^2 =
        2 * Complex.I / (z + Complex.I)^2 := by
      simp only [id_eq, one_mul, mul_one]
      congr 1
      ring
    rwa [hc] at h
  have he : fromOutputHalfPlane d = fun z : ℂ ↦ d.puncture 0 * ((z - Complex.I) / (z + Complex.I)) :=
    funext fun z ↦ outputFrame_invFun_eq d (cayley z)
  rw [he]
  exact hz'.const_mul (d.puncture 0)

/-- As a real derivative, the actual source chart still acts by complex multiplication. -/
theorem fderiv_fromOutputHalfPlane_apply {z : ℂ} (hz : z + Complex.I ≠ 0) (v : ℂ) :
    fderiv ℝ (fromOutputHalfPlane d) z v = deriv (fromOutputHalfPlane d) z * v := by
  have hg := hasDerivAt_fromOutputHalfPlane d hz
  rw [(hg.hasFDerivAt.restrictScalars ℝ).fderiv, hg.deriv]
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, mul_comm]

theorem fromOutputHalfPlane_deriv_ne_zero {z : ℂ} (hz : z + Complex.I ≠ 0) :
    deriv (fromOutputHalfPlane d) z ≠ 0 := by
  rw [(hasDerivAt_fromOutputHalfPlane d hz).deriv]
  have hz₀ : d.puncture 0 ≠ 0 := by
    have hh := mem_sphere_zero_iff_norm.1 (d.puncture_mem_discBoundary 0)
    intro he
    simp [he] at hh
  exact mul_ne_zero hz₀ (div_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (pow_ne_zero 2 hz))

private theorem isOpen_realSideInterval (i : Fin (n+2)) :
    IsOpen ((realBoundaryMarks d).interval i) := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact isOpen_Ioi
  · change IsOpen (if j.val = 0 then Iio ((realBoundaryMarks d).coordinate j) else
      Ioo ((realBoundaryMarks d).coordinate (RealBoundaryMarks.previous j)) ((realBoundaryMarks d).coordinate j))
    split
    · exact isOpen_Iio
    · exact isOpen_Ioo

/-- At each labelled side the real axis maps into that same side, while the
closed upper half-plane maps into the actual punctured surface. -/
theorem exists_polygonBoundary_sourceHalfPlane {i : Fin (n+2)} {w : ℂ} (hw : w ∈ d.side i) :
    ∃ (r : ℝ) (Ω : Opens ℂ), (r : ℂ) ∈ Ω ∧ fromOutputHalfPlane d r = w ∧
      (∀ z ∈ (Ω : Set ℂ), z + Complex.I ≠ 0) ∧
      MapsTo (fromOutputHalfPlane d) ((Ω : Set ℂ) ∩ {z : ℂ | 0 ≤ z.im}) d.surface ∧
      (∀ s : ℝ, (s : ℂ) ∈ Ω → fromOutputHalfPlane d s ∈ d.side i) := by
  have hws := d.side_subset_surface i hw
  have h := mem_image_of_mem (outputHalfPlaneCoordinate d) hw
  rw [outputHalfPlane_image_side d i] at h
  obtain ⟨r, hr, hrw⟩ := h
  let Marks : Set ℂ := range fun j : Fin (n+1) ↦ (finiteCoordinate d j : ℂ)
  let Bad := insert (-Complex.I) Marks
  let U : Set ℂ := Complex.re ⁻¹' (realBoundaryMarks d).interval i ∩ Badᶜ
  have hBad : IsClosed Bad := ((finite_range _).insert _).isClosed
  have hU : IsOpen U := ((isOpen_realSideInterval d i).preimage Complex.continuous_re).inter hBad.isOpen_compl
  have hleft : fromOutputHalfPlane d r = w := by
    rw [hrw]
    exact fromOutputHalfPlane_left d hws
  have hmark : (r : ℂ) ∉ Marks := by
    rw [hrw]
    rintro ⟨j, hj⟩
    exact (outputHalfPlane_mapsTo d hws).2 j hj.symm
  have hne : (r : ℂ) ≠ -Complex.I := by
    intro h
    have hm := congrArg Complex.im h
    norm_num at hm
  refine ⟨r, ⟨U,hU⟩, ⟨by simpa using hr, by simpa [Bad] using And.intro hne hmark⟩, hleft, ?_, ?_, ?_⟩
  · intro z hz
    exact mt eq_neg_of_add_eq_zero_left fun h ↦ hz.2 (by simp [Bad, h])
  · intro z hz
    apply fromOutputHalfPlane_mapsTo d
    exact ⟨hz.2, fun j hj ↦ hz.1.2 (by exact Or.inr ⟨j,hj.symm⟩)⟩
  · intro s hs
    have hsR : s ∈ (realBoundaryMarks d).interval i := by
      have h := hs.1
      change (s : ℂ).re ∈ (realBoundaryMarks d).interval i at h
      simpa only [Complex.ofReal_re] using h
    have hsImage : (s : ℂ) ∈ Complex.ofReal '' (realBoundaryMarks d).interval i := ⟨s,hsR,rfl⟩
    rw [← outputHalfPlane_image_side d i] at hsImage
    obtain ⟨z, hz, hsz⟩ := hsImage
    rw [← hsz, fromOutputHalfPlane_left d (d.side_subset_surface i hz)]
    exact hz

end JainFirst.NativeInterface.V2.MarkedAffineSplice
