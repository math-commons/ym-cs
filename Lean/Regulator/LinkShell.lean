import QuaternionCoordinates
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Angular
open Colour
noncomputable section


def point (p : ℝ × SU) : Four := p.1 • coords p.2.val

def strip (S : Set SU) : Set Four := point '' (Set.Icc 1 2 ×ˢ S)
def shell := strip Set.univ

lemma point_cont : Continuous point :=
  continuous_fst.smul (coords.continuous_of_finiteDimensional.comp
    (continuous_subtype_val.comp continuous_snd))

lemma det_point (r : ℝ) (U : SU) :
    (pack (point (r,U))).det = ((r^2:ℝ):ℂ) := by
  change (pack (r • coords U.val)).det = _
  rw [map_smul,right]
  have h : r • U.val = (r:ℂ) • U.val := by ext; simp [Complex.real_smul]
  rw [h,Matrix.det_smul,(mem_specialUnitaryGroup_iff.mp U.property).2]
  simp [Color]

theorem point_inj (S : Set SU) : Set.InjOn point (Set.Icc 1 2 ×ˢ S) := by
  rintro ⟨r,U⟩ ⟨⟨a,_⟩,_⟩ ⟨s,V⟩ ⟨⟨b,_⟩,_⟩ e
  have d := det_point r U
  rw [e,det_point] at d
  have h : s^2 = r^2 := Complex.ofReal_injective d
  change (1:ℝ) ≤ r at a
  change (1:ℝ) ≤ s at b
  obtain rfl : s = r := (sq_eq_sq₀ (by linarith) (by linarith)).mp h
  have g := congrArg pack e
  simp only [point,map_smul,right] at g
  exact Prod.ext rfl (Subtype.ext (smul_right_injective _ (by linarith : s ≠ 0) g))

open scoped Matrix.Norms.L2Operator in
lemma measurable_strip {S : Set SU} (h : MeasurableSet S) : MeasurableSet (strip S) :=
  by
    letI : PolishSpace SU := su_compact.isClosed.isClosedEmbedding_subtypeVal.polishSpace
    exact (measurableSet_Icc.prod h).image_of_continuousOn_injOn point_cont.continuousOn (point_inj S)

theorem compact_shell : IsCompact shell :=
  (isCompact_Icc.prod isCompact_univ).image point_cont

lemma in_strip {S : Set SU} {r : ℝ} (a : r ∈ Set.Icc 1 2) (U : SU) :
    point (r,U) ∈ strip S ↔ U ∈ S := by
  constructor
  · rintro ⟨⟨s,V⟩,⟨b,v⟩,e⟩
    have y : (s,V) = (r,U) := point_inj Set.univ ⟨b,Set.mem_univ _⟩
      ⟨a,Set.mem_univ _⟩ e
    exact (show V = U from congrArg Prod.snd y) ▸ v
  · exact fun h => ⟨_,⟨a,h⟩,rfl⟩

theorem spin_cover (g : SU) : spin g '' shell = shell := by
  have f (g : SU) : Set.MapsTo (spin g) shell shell := by
    rintro _ ⟨⟨r,U⟩,⟨u,_⟩,rfl⟩
    exact ⟨(r,U*g),⟨u,Set.mem_univ _⟩,(spin_link U g r).symm⟩
  refine Set.Subset.antisymm (f g).image_subset ?_
  intro z hz
  exact ⟨_,f g⁻¹ hz,by rw [spin_comp,inv_mul_cancel,spin_one]⟩

theorem spin_cont : Continuous (fun p : Four × SU => spin p.2 p.1) :=
  coords.continuous_of_finiteDimensional.comp
    ((pack.continuous_of_finiteDimensional.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd))

end
end YMCS.Torus.Vacuum.Angular
