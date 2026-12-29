import SlabPadSites

/-!
# Controlling every subset of a centered board under a common shift
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.Padding
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
variable {N : Shape} {o : Mesh 1} {k : ℤ} {a b j r s l n m t : ℕ} {u β H K : ℝ}
    {i : Axis} {T R : Finset Vertex}
variable {x : Site N} {z : ℂ}
open XJ.Match.Cross.Gram

def word (u β : ℝ) (l : ℕ) (i : Axis) (x : Site N) (z : ℂ) (T : Finset Vertex)
    (U : Field N) := ∏ v ∈ T, (localQ u β l (diag i) (site x v) U + z)

def value (u β : ℝ) (l : ℕ) (i : Axis) (x : Site N) (z : ℂ) (T : Finset Vertex) :=
  expectation β l (word u β l i x z T)

def Boxed (u β : ℝ) (l : ℕ) (i : Axis) (x : Site N) (H : ℝ) :=
  ∀ T, ‖value u β l i x 0 T‖ ≤ H^T.card

lemma word_cont (u β : ℝ) (l : ℕ) (i : Axis) (x : Site N) (z : ℂ) (T : Finset Vertex) :
    Continuous (word u β l i x z T) :=
  continuous_finsetProd _ (fun _ _ => (local_cont _ _ _ _ _).add continuous_const)

lemma expand (u β : ℝ) (l : ℕ) (i : Axis) (x : Site N) (z : ℂ) (T : Finset Vertex) :
    value u β l i x z T =
      ∑ R ∈ T.powerset, value u β l i x 0 R * z^(T \ R).card := by
  let f (R : Finset Vertex) (U : Field N) :=
    density β l U * word u β l i x 0 R U * z^(T \ R).card
  have f₁ (R) (_ : R ∈ T.powerset) : Integrable (f R) (prior N) :=
    (((density_continuous β (l:ℤ)).mul (word_cont u β l i x 0 R)).mul continuous_const
      ).integrable_of_hasCompactSupport (.of_compactSpace _)
  have e (U : Field N) : density β l U * word u β l i x z T U =
      ∑ R ∈ T.powerset, f R U := by
    unfold word
    rw [prod_add,mul_sum]
    exact sum_congr rfl fun R _ => by simp only [f,word,add_zero,mul_assoc,prod_const]
  simp only [value,expectation,e,integral_finsetSum _ f₁,sum_div]
  exact sum_congr rfl fun R _ => by simp only [f,integral_mul_const,div_mul_eq_mul_div]

lemma Boxed.shift (b : Boxed u β l i x H) (z : ℂ) (T : Finset Vertex) :
    ‖value u β l i x z T‖ ≤ (H+‖z‖)^T.card := by
  rw [expand,← prod_const,prod_add]
  refine (norm_sum_le _ _).trans (sum_le_sum fun R _ => ?_)
  rw [norm_mul,norm_pow,prod_const,prod_const]
  exact mul_le_mul_of_nonneg_right (b R) (by positivity)

#print axioms word_cont
#print axioms expand
#print axioms Boxed.shift

end YMCS.Marked.Padding
