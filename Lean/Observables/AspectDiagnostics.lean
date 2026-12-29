import AspectSum

/-!
# A summable two-box test implies the fixed-rank diagnostics
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}

lemma bill_nn (p : 0 < g) (a : Candidate g k P) (u : 0 < R) (n : ℕ) :
    0 ≤ bill P R n := cost_nn (unpriced p a (long u n)) (by linarith only [tall n] : 1 ≤ ratio n)

theorem series.diagnostics (p : 0 < g) (a : Candidate g k P) (u : 0 < R) (h : series P R) :
    Summable (fun n => delta (box P (length R n))) ∧
    ∃ B, ∀ n, exp (logB (box P (length R n))) ≤ B := by
  let X := fun n => potential (box P (length R n)) (ratio n)
  let Y := fun n => delta (box P (length R n))
  let A := fun n => 432*bill P R n + 4*bill P R (n+1)
  have v (n) := unpriced p a (long u n)
  have w (n) : 0 ≤ Y n := (v n).curved.nonneg
  have m (n) : 0 ≤ X n := positive_weight (v n) (tall n)
  have b (n) : 0 ≤ A n := add_nonneg
    (mul_nonneg (by norm_num) (bill_nn p a u n)) (mul_nonneg (by norm_num) (bill_nn p a u _))
  have q : Summable A := (Summable.mul_left 432 h).add
    (((summable_nat_add_iff 1).mpr h).mul_left 4)
  have g (n) : X (n+1)+Y n ≤ X n+A n := by
    have t := v (n+1)
    unfold X Y A bill
    rw [twice,later]
    rw [later] at t
    exact step (v n) t (tall n) (w n)
  obtain ⟨f,B,e⟩ := bounded_sum m w b q g
  refine ⟨f,exp (3/2*B),fun n => exp_le_exp.mpr ?_⟩
  exact (intercept (v n) (tall n)).trans (mul_le_mul_of_nonneg_left (e n) (by norm_num))

theorem series.stable (p : 0 < g) (a : Candidate g k P) (u : 0 < R) (h : series P R) :
    ∃ r : ℕ, 0 < r ∧ ∀ᶠ n in atTop, 0 < length R n ∧
      ∀ b : ℝ, Stable (box (slide P b) (length R n)) r := by
  obtain ⟨t,B,y⟩ := h.diagnostics p a u
  exact sequence_stable p a (grows u) t.tendsto_atTop_zero (.of_forall y)

#print axioms bill_nn
#print axioms series.diagnostics
#print axioms series.stable

end YMCS.Five.Exterior.Slab.AlongTime
