import GeometricTest
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}
open Real
variable {N : Shape} {W : Laws N} {X Y : Laws M} {f : Test M}
    {A T θ : ℝ} {y : Field M → ℝ}

namespace Test

theorem monotone (w : W.positive) (z : (X.sub Y).good) (h : Y.good) (f : Test M) :
    f.product W Y ≤ f.product W X := by
  have e := div_le_div_of_nonneg_right
    (integral_mono (f.weight Y.ie) (f.weight X.ie) (fun V =>
      mul_le_mul_of_nonneg_right (sub_nonneg.mp (z V).left) (f.lo V))) w.1.le
  have u := div_le_div_of_nonneg_right
    (integral_mono (f.weight Y.ip) (f.weight X.ip) (fun V =>
      mul_le_mul_of_nonneg_right (sub_nonneg.mp (z V).right) (f.lo V))) w.2.le
  refine mul_le_mul e u (div_nonneg (integral_nonneg ?_) w.2.le)
    ((div_nonneg (integral_nonneg ?_) w.1.le).trans e)
  · exact fun V => mul_nonneg (h V).right (f.lo V)
  · exact fun V => mul_nonneg (h V).left (f.lo V)

theorem vanishes (w : W.positive) (h : Y.good) (f : Test M)
    (z : f.product W Y ≤ 0) : f.variation Y ≤ 0 := by
  rw [product,div_mul_div_comm,div_nonpos_iff] at z
  have u : f.pure Y * f.doubled Y ≤ 0 :=
    z.elim (fun a => False.elim ((mul_pos w.1 w.2).not_ge a.2)) (fun a => a.1)
  have b : (f.variation Y)^2 ≤ 0 := (Laws.total_test h f.w f.meas f.lo f.hi).trans u
  exact le_of_not_gt (fun k => (sq_pos_of_pos k).not_ge b)

end Test

namespace LocalTilt

theorem geom_point (h : LocalTilt Y f A θ y) (g : Y.good) (W : Laws N)
    (V : Field M) :
    W.normalized Y V * f.w V ≤ W.geom Y V * f.w V * exp (A + θ*y V) := by
  by_cases z : f.w V = 0
  · simp [z]
  by_cases k : Y.a V = 0
  · rw [Laws.normalized,k,norm_zero,zero_div,zero_mul]
    exact mul_nonneg (mul_nonneg (Laws.geom_nn _ _ _) (f.lo _)) (exp_pos _).le
  rw [Laws.normalized_eq (Laws.alive g k),mul_comm _ (exp _),mul_assoc]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (h V z k))
    (mul_nonneg (Laws.geom_nn _ _ _) (f.lo _))

theorem gain (h : LocalTilt Y f A θ y) (w : W.positive)
    (r : Run W X Y) (g : W.good) (t : Tilt W Y T y)
    (b : 0 ≤ θ) (u : θ ≤ 1) {D : ℝ}
    (a : √(f.product W X) ≤ exp (-D)) :
    f.variation Y / W.scale Y ≤ exp (A + θ*T - (1-θ)*D) := by
  have k := r.pairs g
  have j := (f.cauchy w k.1).trans (f.monotone w k.2 k.1)
  have e := (le_sqrt_of_sq_le j).trans a
  rw [← normalized]
  exact AbsoluteMass.event (μ := prior M) (h := W.mixture Y)
    (p := fun V => W.geom Y V * f.w V) b u
    (fun V => mul_nonneg (Laws.geom_nn _ _ _) (f.lo _))
    (fun V => (mul_le_of_le_one_right (Laws.geom_nn _ _ _) (f.hi V)).trans
      (Laws.geom_le w k.1 V))
    (h.geom_point k.1 W) (f.weight (Y.ia.norm.div_const _))
    (f.weight (Laws.geom_int w k.1)) t.integrable e t.bound

end LocalTilt

end
end YMCS.Torus.Vacuum.Comparison
