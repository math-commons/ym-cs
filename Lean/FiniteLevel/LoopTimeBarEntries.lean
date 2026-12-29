import LoopTimeBarForm
/-!
# The rectangular Wilson trace as a sum of four boundary pairings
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Bar
variable {i j k : Axis} {c : Cut N} {m n l : ℕ} {β : ℝ}

variable (c : Cut N) (d : EvenBox N) (b : 1 ≤ β)
variable (p : j ≠ c.axis) (l : ℕ)

abbrev Ind := Fin 2 × Fin 2
def entry (c : Cut N) (j : Axis) (z : Ind) (n : ℕ) (U : Field N) :=
  (staple c.axis j U c.origin n).val z.1 z.2

lemma entry_cont (z : Ind) (n : ℕ) : Continuous (entry c j z n) :=
  (staple_cont c.axis j c.origin n).subtype_val.matrix_elem _ _

lemma fixed : c.image c.origin = c.origin := by
  funext i
  by_cases h : i = c.axis
  · subst i
    rw [c.image_same]
    simp [Cut.origin]
  exact c.image_ne _ h

def term (c : Cut N) (j : Axis) (z : Ind) (m n : ℕ) (U : Field N) :=
  conj (entry c j z m (c.mirror U)) * entry c j z n U

lemma term_cont (z : Ind) (m n : ℕ) : Continuous (term c j z m n) :=
  (Complex.continuous_conj.comp ((entry_cont c z m).comp c.mirror_cont)).mul (entry_cont c z n)

lemma trace_sum (m n : ℕ) (U : Field N) :
    ∑ z : Ind, term c j z m n U = 2 * both c j c.origin m n U := by
  rw [both,fixed,trace,mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)]
  change _ = Matrix.trace ((staple c.axis j U c.origin n).val *
    (staple c.axis j (c.mirror U) c.origin m).valᴴ)
  simp only [term,entry,Fintype.sum_prod_type,Matrix.trace,Matrix.diag_apply,
    Matrix.mul_apply,conjTranspose_apply]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _

lemma average (m n : ℕ) :
    ∑ z : Ind, expectation β l (term c j z m n) =
      2 * expectation β l (both c j c.origin m n) := by
  rw [LinkRP.sum_mean β l _ (fun z => term_cont c z m n),← Half.factor_out]
  simp_rw [trace_sum]

end Bar

#print axioms Bar.entry_cont
#print axioms Bar.fixed
#print axioms Bar.term_cont
#print axioms Bar.trace_sum
#print axioms Bar.average

end YMCS.Torus.WilsonLoop.Time
