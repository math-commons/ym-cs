import LoopTimeChargeFock
/-!
# Two copies of one negative colour mode bound the one-flavour charge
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

variable {S : Type} [DecidableEq S] [Fintype S]
lemma occupancy (x : S) (s : Space (Color × S)) :
    -(2:ℝ) ≤ modes (placed x) s := by
  let u : Color × S ⊕ Color × S := Sum.inl (0,x)
  let v : Color × S ⊕ Color × S := Sum.inr (0,x)
  let f (a : Color × S ⊕ Color × S) (i : Color × S ⊕ Color × S) : ℝ :=
    if i = a then -1 else 0
  have h (a : Color × S ⊕ Color × S) : -(1:ℝ) ≤ ∑ i ∈ s.2.val, f a i := by
    simp only [f,sum_ite_eq']
    split <;> norm_num
  have p : ∀ i, f u i + f v i ≤ both (placed x) i := by
    rintro (⟨i,y⟩|⟨i,y⟩) <;>
      by_cases e : y = x <;> by_cases j : i = 0 <;>
      norm_num [placed,tone,f,u,v,both,e,j] <;> split <;> norm_num
  refine le_trans ?_ (sum_le_sum (fun i _ => p i))
  rw [sum_add_distrib]
  linarith [h u,h v]

end Charge

#print axioms Charge.occupancy

end YMCS.Torus.WilsonLoop.Time
