import WilsonSpaceTorusFamily
/-!
# Continuous translations of test functions and exact translation of their samples
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : Shape}


def shifted (v : Area) (f : Window) : Window := by
  refine ⟨⟨fun x => f.val (x+v),by fun_prop⟩,?_⟩
  rw [ContinuousMap.norm_le _ zero_le_one]
  exact fun x => (f.val.norm_coe_le_norm (x+v)).trans f.property

lemma sampled_shift (f : Window) (x v : Plane.Base N) :
    sample N (shifted (chart N v) f) x = sample N f (x+v) := by
  rw [sample,sample,map_add]
  rfl

theorem shifted_continuous : Continuous (fun z : Area × Window => shifted z.1 z.2) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous fun t : (Area × Window) × Area => t.1.2.val (t.2+t.1.1)
  fun_prop

@[simp]
lemma shifted_zero (f : Window) : shifted 0 f = f := by
  apply Subtype.ext
  ext x
  simp [shifted]

lemma shifted_add (v w : Area) (f : Window) :
    shifted (v+w) f = shifted v (shifted w f) := by
  apply Subtype.ext
  ext x
  simp [shifted,add_assoc]

#print axioms sampled_shift
#print axioms shifted_continuous
#print axioms shifted_add
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
