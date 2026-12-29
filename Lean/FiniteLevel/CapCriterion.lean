import CapScale
/-!
# A finite criterion for replacing the signed partition function by its admissible part
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

open Near LocalDet Vacuum.Forest

def need (N : Shape) (β : ℝ) (k : ℤ) (D : ℝ) :=
  constantTax k D + 18*log β + 55*log (BulkFree.volume N)

def residue (q : ℝ) := exp (3 * exp (-q)) - 1

lemma budget_eq (N : Shape) (q : ℝ) :
    budget N (q + log (BulkFree.volume N)) = residue q := by
  have p := zero_lt_one.trans_le (volume_ge N)
  rw [budget,residue,neg_add,Real.exp_add,Real.exp_neg (Real.log _),Real.exp_log p]
  congr 2
  field_simp

theorem criterion {β r q D : ℝ} {k : ℤ} {a : ℝ → ℝ}
    (d : EvenBox N) (p : Prices 1 D) (b : 1 ≤ β)
    (w : 0 ≤ margin β k) (h : q + need N β k D ≤ margin β k * r) (f : Bad a r) :
    ‖capped N β k a / Z N β k - 1‖ ≤ residue q := by
  rw [← budget_eq N]
  refine relative_cap d p (radius N b k) (zero_le_one.trans b) w ?_ f
  rw [tax_eq N b]
  unfold need at h
  linarith only [h]

lemma residue_zero : Tendsto residue atTop (𝓝 0) := by
  have a := Real.tendsto_exp_neg_atTop_nhds_zero
  unfold residue
  simpa only [mul_zero,Real.exp_zero,sub_self,Function.comp_def] using
    ((Real.continuous_exp.tendsto _).comp (a.const_mul 3)).sub_const 1

def value (N : Shape) (β : ℝ) (k : ℤ) (a : ℝ → ℝ) :=
  capped N β k a / Z N β k

lemma approach {W : ℕ → Shape} {β r q : ℕ → ℝ} {k : ℤ} {D : ℝ} {a : ℕ → ℝ → ℝ}
    (p : Prices 1 D) (d : ∀ᶠ j in atTop, EvenBox (W j)) (b : Tendsto β atTop atTop)
    (l : Tendsto q atTop atTop)
    (h : ∀ᶠ j in atTop, q j + need (W j) (β j) k D ≤ margin (β j) k * r j)
    (f : ∀ᶠ j in atTop, Bad (a j) (r j)) :
    Tendsto (fun j => value (W j) (β j) k (a j)) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (residue_zero.comp l)
  filter_upwards [d,b.eventually (eventually_ge_atTop 1),
    b.eventually (eventually_ge_atTop ((k.natAbs:ℝ)*curvatureCost)),h,f] with i u v w y z
  exact criterion u p v (sub_nonneg.mpr w) y z

end SiteCut

#print axioms SiteCut.budget_eq
#print axioms SiteCut.criterion
#print axioms SiteCut.residue_zero
#print axioms SiteCut.approach

end FiveBox
end YMCS.Marked.FiniteLevel
