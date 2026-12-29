import RectangleSecant
/-!
# Two-state extremizers at arbitrary real orders above one
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Rectangle
open Torus Torus.ShortTrace Torus.ObservationGrid
open Five Five.Exterior Five.Exterior.LimitRank Five.Exterior.Slab InfiniteBox
open Stress.Time (share scale_list tail_power)
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
variable {l d : ℕ} {S : ℝ}
variable {a b c h p q r u v w : ℝ}
lemma bridge (w : HeatList f X) (z : f 1 = 0) (e : 1 < a) (j : a ≤ b) (m : Small p)
    (l : ∀ i, X i ≤ p ∨ 1-p ≤ X i) :
    rise a b p * exp (f a) + offset a b p ≤ exp (f b) := by
  have c := w.2.2 1 one_pos
  simp only [z,exp_zero,rpow_one] at c
  have q := ((w.2.2 a (one_pos.trans e)).mul_left (rise a b p)).add
    (c.mul_left (offset a b p))
  rw [mul_one] at q
  refine hasSum_le (fun i => ?_) q (w.2.2 b ((one_pos.trans e).trans_le j))
  rw [break_power (w.1 i) e.le,break_power (w.1 i) (e.le.trans j),rpow_one,
    ← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (upper_side m e j (w.1 i) (l i)) (w.1 i)

theorem higher (w : HeatList f X) (z : f 1 = 0) (e : 1 < a) (j : a ≤ b) (m : Small p)
    (h : pair a p ≤ exp (f a)) : pair b p ≤ exp (f b) := by
  rw [← line_sum m e (e.trans_le j)]
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left h
    (rise_pos m e (e.trans_le j)).le) le_rfl) (bridge w z e j m (outside w z e m h))

theorem lower (w : HeatList f X) (z : f 1 = 0) (e : 1 < a) (j : a ≤ b) (m : Small p)
    (h : pair b p = exp (f b)) : exp (f a) ≤ pair a p := by
  have t := bridge w z e j m (outside w z (e.trans_le j) m h.le)
  rw [← h,← line_sum m e (e.trans_le j)] at t
  exact le_of_mul_le_mul_left (le_of_add_le_add_right t) (rise_pos m e (e.trans_le j))

lemma matched (w : HeatList f X) (z : f 1 = 0) (e : 1 < a) (m : Small p)
    (h : pair a p ≤ exp (f a)) : ∃ q, Small q ∧ q ≤ p ∧ pair a q = exp (f a) := by
  have j := press_line w one_pos e.le
  rw [z,mul_one,zero_mul] at j
  have y : exp (f a) ≤ pair a 0 := by
    simpa only [pair,Real.zero_rpow (one_pos.trans e).ne',sub_zero,one_rpow,zero_add]
      using (exp_le_one_iff.mpr j)
  have o := Real.continuous_rpow_const (zero_le_one.trans e.le)
  have c : Continuous (pair a) := o.add (o.comp (continuous_const.sub continuous_id'))
  obtain ⟨q,u,v⟩ := intermediate_value_Icc' m.1 c.continuousOn ⟨h,y⟩
  exact ⟨q,⟨u.1,u.2.trans_lt m.2⟩,u.2,v⟩

#print axioms bridge
#print axioms higher
#print axioms lower
#print axioms matched
end YMCS.Marked.FiniteLevel.Rectangle
