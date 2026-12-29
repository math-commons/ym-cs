import LoopStepSecant
/-!
# Eventual positivity of all even rectangles and adjacent convexity
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

variable {β : ℝ} {l m n r s : ℕ} {i j : Axis}

/-- The positivity domain used for logarithmic interpolation. -/
structure Guard (N : Shape) (β : ℝ) (l : ℕ) : Prop where
  even : EvenBox N
  weak : 1 ≤ β
  positive : ∀ {i j : Axis} {m n : ℕ}, i ≠ j → 2*m ≤ (N i).val → 2*n ≤ (N j).val →
    0 < R N β l i j (2*m) (2*n)

theorem guard_eventual (l : ℕ) :
    ∀ᶠ β : ℝ in atTop, ∀ N : Shape, EvenBox N →
      Real.log β ≤ LocalDet.BulkFree.volume N → Guard N β l := by
  obtain ⟨C,_,z⟩ := Reference.positive l
  filter_upwards [eventually_ge_atTop 4,eventually_gt_atTop C] with β p q N d v
  exact ⟨d,by linarith,fun a b c => (z d p v q a b c).1⟩

lemma log_convex {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (q : ∀ u : ℝ, 2*u*y ≤ u^2*x + z) : 2*Real.log y ≤ Real.log x + Real.log z := by
  have v := q (y/x)
  field_simp at v
  have r : y^2 ≤ x*z := by linarith
  have k := Real.log_le_log (by positivity) r
  rwa [Real.log_pow,Real.log_mul hx.ne' hz.ne',Nat.cast_ofNat] at k

end Step

#print axioms Step.guard_eventual
#print axioms Step.log_convex

end YMCS.Torus.WilsonLoop.Time
