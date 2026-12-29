import SlabPadWord

/-!
# Cost of changing the centering from one box to the next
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
variable {X : Site (rect a b r r)} {Y : Site (rect a b t t)}

lemma one_mean (v : 0 ≤ β) (u : ℝ) (l : ℕ) (i : Axis)
    (x : Site N) (z : ℂ) (j : Vertex) :
    value u β l i x z {j} = z := by
  have e := lin_sub β (l:ℤ) (local_cont u β l (diag i) (site x j))
    (continuous_const (y:=-z))
  rw [localQ_zero _ _ _ (LengthChange.nz v _ _), normalized v] at e
  unfold value word
  simpa using e.symm

lemma long_margin (e : t = r+1+s) (h : Together X Y) (g : margin r 2 X) :
    margin t 2 Y := by
  unfold margin at *
  rw [← h.2.2]
  omega

lemma drift_le (v : 0 ≤ β) (e : t = r+1+s) (h : Together X Y) (g : margin r 2 X)
    (b₀ : Boxed u β l i X H) (p : 0 ≤ H) (q : 0 ≤ K)
    (d : factor β l a b r s t ≤ K^2) : ‖drift u β l i a b r t‖ ≤ K*H := by
  let j : Vertex := fun _ => false
  have f : Front {j} := by simp [Front,j]
  have m := move_square v e h g f u l i (map_zero (starRingEnd ℂ))
  simp only [zero_add] at m
  have z := mean_sq v l (LengthChange.count a b t t) _
    (word_early _ (long_margin e h g) f u β l i (drift u β l i a b r t))
  rw [← value,one_mean v] at z
  apply le_of_sq_le_sq _ (by positivity)
  refine (z.trans m).trans ?_
  refine (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (b₀ _))
    (factor_pos v _ _ _ _ _ _).le).trans ?_
  rw [join_count f f,card_singleton,mul_pow]
  exact mul_le_mul_of_nonneg_right d (sq_nonneg H)


def loss (K : ℝ) := K*(1+K)

lemma loss_pos (q : 1 ≤ K) : 0 < loss K := by unfold loss;positivity

theorem extend (v : 0 ≤ β) (e : t = r+1+s) (h : Together X Y) (g : margin r 2 X)
    (b₀ : Boxed u β l i X H) (p : 0 ≤ H) (q : 1 ≤ K)
    (d : factor β l a b r s t ≤ K^2) : Boxed u β l i Y (loss K * H) := by
  have k : 0 ≤ K := by linarith
  refine boxed_of_front v (LengthChange.count a b t t) (long_margin e h g)
    (mul_nonneg (loss_pos q).le p) fun T f => ?_
  rcases T.eq_empty_or_nonempty with rfl|j
  · unfold innerRP word
    simp [normalized v]
  let z := -drift u β l i a b r t
  have m := move_square v e h g f u l i (show conj z = z by rw [map_neg,drift_real])
  simp only [z, neg_add_cancel] at m
  have r₀ : H+‖z‖ ≤ (1+K)*H := by
    rw [norm_neg,add_mul,one_mul]
    exact add_le_add_right (drift_le v e h g b₀ p k d) _
  refine m.trans ((mul_le_mul_of_nonneg_left
    ((Complex.re_le_norm _).trans (b₀.shift z _)) (factor_pos v _ _ _ _ _ _).le).trans ?_)
  rw [join_count f f,pow_add,← sq,loss,mul_assoc,mul_pow,mul_pow]
  exact mul_le_mul (d.trans (pow_le_pow_left₀ k (le_self_pow₀ q (card_pos.mpr j).ne') 2))
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) r₀ _) 2)
    (sq_nonneg _) (sq_nonneg _)

#print axioms one_mean
#print axioms long_margin
#print axioms drift_le
#print axioms loss_pos
#print axioms extend

end YMCS.Marked.Padding
