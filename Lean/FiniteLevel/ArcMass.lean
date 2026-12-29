import ArcRoom
/-!
# Nearby squares inherit a strictly subinteger thermal mass
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

open Five
variable {F : Box}

namespace Arc
open Metric

variable {X : ℕ → ℝ}

lemma Short.adjusted_bound (a : Short F r t) (l : t ≤ span (radius r)/8)
    (i : near r x) (j : near r y) :
    OneSquare.adjusted F t x y ≤ log (degree r-1/4) := by
  have p := a.pos
  have g : (0:ℝ) < 1/2 := by norm_num
  have u := g.trans_le i.1
  have v := g.trans_le j.1
  have k := dens_anti (adjusted_trace a.trace) p g g le_rfl i.1 j.1
  unfold LimitRank.dens at k
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at k
  have z : OneSquare.adjusted F t x y ≤ 4*x*y*OneSquare.adjusted F t (1/2) (1/2) :=
    le_of_mul_le_mul_left (by linarith only [k]) p
  refine z.trans ((mul_le_mul_of_nonneg_left ?_ (show 0 ≤ 4*x*y by positivity)).trans
    (room p l i j))
  exact sub_le_iff_le_add.mp a.anchor

theorem Short.mass_bound (a : Short F r t) (l : t ≤ span (radius r)/8)
    (i : near r x) (j : near r y)
    (w : HeatList (fun s => OneSquare.adjusted F s x y) X) :
    mass (Exterior.thermal X t) ≤ degree r-1/4 := by
  have g : (0:ℝ) < 1/2 := by norm_num
  have b := (adjusted_mass a.trace w a.pos (g.trans_le i.1) (g.trans_le j.1)).trans
    (a.adjusted_bound l i j)
  exact (log_le_log_iff (one_pos.trans_le (mass_one (thermal_list w a.pos)))
    (by linarith [degree_one r])).mp b

lemma Short.wedge_bound (a : Short F r t) (i : 1/2 ≤ x) (j : 1/2 ≤ y) :
    |atSquare F r 1 x y| ≤ degree r^(r+1)*probExterior (OneSquare.adjusted F) r (x,y) := by
  have g : (0:ℝ) < 1/2 := by norm_num
  have e := (paid_trace a.trace r).lists (g.trans_le i) (g.trans_le j)
  let f := fun s => paid F r s x y
  have k : f 1 ≤ 0 := cap a.trace a.ceiling (by norm_num) i j
  have b : exp (f 1) / ((r+1:ℕ):ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact (exp_le_one_iff.mpr k).trans (by push_cast; linarith)
  have eq : degree r^(r+1)*probExterior (OneSquare.adjusted F) r (x,y) =
      score f (r+1) 1 := by
    rw [show score f (r+1) 1 = score (fun s => OneSquare.adjusted F s x y) (r+1) 1 by
      rw [score_adjusted]; exact paid_score F r 1 x y]
    unfold score probExterior probMoment logPower
    simp only [mul_one,degree_cast]
  rw [eq,atSquare,abs_of_nonneg (wedge_nn e.choose_spec one_pos _),
    score_recover (Nat.succ_pos r)]
  exact mul_le_of_le_one_right (score_nn e.choose_spec one_pos _) (pow_le_one₀ (by positivity) b)

#print axioms Short.adjusted_bound
#print axioms Short.mass_bound
#print axioms Short.wedge_bound
end Arc
end YMCS.Marked.FiniteLevel.ThinDisk
