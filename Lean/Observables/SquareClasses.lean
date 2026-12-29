import SquareSeparator

/-!
# Weighted classification of the conditional means
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.SquareSequence
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open Matrix Strip.Cutoff Integrated
open scoped ComplexOrder MatrixOrder
variable {I ι ζ : Type} [Fintype I] [Fintype ι] [Fintype ζ] [DecidableEq I]
  {A B Q : Matrix I I ℂ} {F U : FieldM ι I} {M : FieldM ζ I}
  {p : ι → ℝ} {a v : ζ → ℝ} {q : ζ → ι → ℝ} {d : ℕ} {δ : ℝ}

/-- A different binary effect may be used for every pair. -/
def Readouts (M : FieldM ζ I) (e : ζ → ζ → ℝ) :=
  ∀ z w, z ≠ w → ∃ Q : Matrix I I ℂ, Q.PosSemidef ∧ (1-Q).PosSemidef ∧
    ((1-Q)*M z).trace.re + (Q*M w).trace.re ≤ e z w

def collisions (a : ζ → ℝ) (e : ζ → ζ → ℝ) :=
  (∑ z, a z ^ 2) + 2 * ∑ z, a z * ∑ w, a w * (if z=w then 0 else e z w)

theorem Readouts.purity {e : ζ → ζ → ℝ} (b : Readouts M e)
    (h : ∀ z, (M z).PosSemidef) (u : ∀ z, (M z).trace.re = 1)
    (p : Law a) : (avg a M * avg a M).trace.re ≤ collisions a e := by
  have t (z w : ζ) : (M z*M w).trace.re ≤
      (if z=w then 1 else 0) + 2 * (if z=w then 0 else e z w) := by
    by_cases c : z=w
    · subst w
      simpa only [if_true,u,one_pow,mul_zero,add_zero] using square_bound (h z)
    obtain ⟨Q,l,j,k⟩ := b z w c
    rw [if_neg c,if_neg c,zero_add]
    exact (binary (h z) (h w) (u z) (u w) l j).trans (by linarith only [k])
  rw [tr_avg_mul,collisions,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [tr_mul_avg,sq,← mul_assoc, mul_comm (2:ℝ) (a z),mul_assoc,← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (p.pos _)
  have f := sum_le_sum (s:=(univ : Finset ζ)) fun w _ =>
    mul_le_mul_of_nonneg_left (t z w) (p.pos w)
  simp only [mul_add,sum_add_distrib,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,
    if_true] at f
  refine f.trans_eq ?_
  rw [mul_sum]
  refine congrArg (a z + ·) (sum_congr rfl fun w _ => ?_)
  split <;> ring

#print axioms Readouts.purity

end YMCS.Five.Exterior.Slab.SquareSequence
