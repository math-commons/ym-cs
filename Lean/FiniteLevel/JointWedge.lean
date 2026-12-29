import JointSelection
/-!
# Joint cooling works for a countable heat list in its original normalization
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk.Collective
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i j L l : ℕ} {x y t s h d D B R C b ε z : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X w : ℕ → ℝ}

variable {S : ℝ}
open Recenter Arc
lemma wedge_one (w : HeatList f X) (p : ℕ) :
    Tendsto (fun n => elem X p (range n)) atTop (𝓝 (wedge f p 1)) := by
  rw [normalized w one_pos]
  have v := (u_limit (thermal_list w one_pos) p).const_mul ((X 0 ^ (1:ℝ))^p)
  refine v.congr fun n => ?_
  rw [← elem_mul]
  have i : (fun j => X 0 ^ (1:ℝ)*Exterior.thermal X 1 j) = X := by
    funext j
    rw [Exterior.thermal,mul_div_cancel₀ _ (rpow_pos_of_pos w.top _).ne',rpow_one]
  rw [i]

theorem cool (w : HeatList f X) (u : 0 < t) (v : t ≤ 1)
    (e : exp (f t) ≤ C) (k : C ≤ p) :
    |wedge f p 1| ≤ factor (1/t) p C * (p:ℝ)^p := by
  have b : 1 ≤ 1/t := (le_div_iff₀ u).mpr (by linarith)
  have c := (exp_pos _).trans_le e
  rw [abs_of_nonneg (wedge_nn w one_pos p)]
  apply le_of_tendsto' (wedge_one w p)
  intro n
  have q := ((w.2.2 t u).summable.sum_le_tsum (range n)
    (fun i _ => rpow_nonneg (w.1 i) t)).trans_eq (w.2.2 t u).tsum_eq
  have h := selection (fun i => rpow_nonneg (w.1 i) t) b p (range n) (q.trans e)
  have j (i : ℕ) : (X i ^ t) ^ (1/t) = X i := by
    rw [← rpow_mul (w.1 i),mul_one_div_cancel u.ne',rpow_one]
  simp only [j] at h
  refine h.trans (mul_le_mul ?_ (pow_le_pow_left₀ c.le k _) (by positivity) (exp_pos _).le)
  unfold factor
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (sub_le_sub_left (q.trans e) _) (by linarith)

#print axioms wedge_one
#print axioms cool
end YMCS.Marked.FiniteLevel.ThinDisk.Collective
