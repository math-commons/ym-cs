import LevelTube
set_option autoImplicit false
open Finset Filter Real
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section

variable {p q u v t x y r : ℝ} {i j m n : ℕ} {f g : ℝ → ℝ} {X Y : ℕ → ℝ}

def slice (x y : ℝ) := {z : ℂ | x < z.re ∧ z.re < y}

lemma slab_open (x y : ℝ) : IsOpen (slice x y) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

lemma HeatList.strip (h : HeatList f X) (p : 0 < x) (q : 0 < y) :
    DifferentiableOn ℂ (continuation X) (slice x y) := by
  apply Complex.differentiableOn_tsum_of_summable_norm
    ((h.states p).summable.add (h.states q).summable) (F := heatPiece X) _ (slab_open x y)
  · intro i z b
    rw [piece_price]
    rcases le_total 0 (energy X i.val) with w | w
    · refine le_add_of_le_of_nonneg ?_ (exp_pos _).le
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg b.1.le) w)
    · refine le_add_of_nonneg_of_le (exp_pos _).le ?_
      exact exp_le_exp.mpr (mul_le_mul_of_nonpos_right (neg_le_neg b.2.le) w)
  intro j
  unfold heatPiece
  fun_prop

theorem HeatList.analytic (h : HeatList f X) :
    AnalyticOnNhd ℂ (continuation X) rightPlane := by
  intro z hz
  have d : 0 < z.re := hz
  exact (h.strip (half_pos d) (add_pos d zero_lt_one)).analyticOnNhd
    (slab_open _ _) z ⟨half_lt_self d,lt_add_one _⟩

end
end YMCS.Torus.ShortTrace
