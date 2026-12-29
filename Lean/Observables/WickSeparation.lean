import WickCovariance

/-!
# Covariances between different vertical pairs vanish at large aspect
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight.Wick
variable {m : ℕ} {R X Y t : ℝ}

lemma recedes (e : 0 < X^2+Y^2) (t : ℝ) :
    Tendsto (fun R : ℝ => (R*X)^2+(R*Y)^2+t^2) atTop atTop := by
  refine tendsto_atTop_mono (fun r => ?_) ((tendsto_pow_atTop
    (by decide : 2 ≠ 0)).atTop_mul_const e)
  change r^2 * (X^2+Y^2) ≤ _
  rw [mul_add,← mul_pow,← mul_pow]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma vanishes (i j : Bool) (e : 0 < X^2+Y^2) (t : ℝ) :
    Tendsto (fun R : ℝ => cov i j (R*X) (R*Y) t) atTop (𝓝 0) := by
  have h := recedes e t
  have k := (tendsto_pow_atTop (by decide : 3 ≠ 0)).comp (Real.tendsto_sqrt_atTop.comp h)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  simp only [sub_zero,Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
    ((tendsto_const_nhds (x:=4*strength)).div_atTop k)
  exact (h.eventually (eventually_gt_atTop 0)).mono fun _ a => bound i j a

abbrev Leg (m : ℕ) := Fin m × Bool × Bool
abbrev Colors (m : ℕ) := Fin m → Bool → Fin 3
abbrev Layout (m : ℕ) := Fin m → ℝ × ℝ

def height (b : Bool) : ℝ := if b then -(1/2) else 1/2

def line (s : Layout m) (a b : Leg m) (R : ℝ) :=
  cov a.2.2 b.2.2 (R*((s a.1).1-(s b.1).1)) (R*((s a.1).2-(s b.1).2))
    (height a.2.1 - height b.2.1)

lemma remote (s : Layout m) (g : Function.Injective s) (a b : Leg m) (h : a.1 ≠ b.1) :
    Tendsto (line s a b) atTop (𝓝 0) := by
  apply vanishes
  by_contra! e
  apply h
  apply g
  apply Prod.ext <;> nlinarith [sq_nonneg ((s a.1).1 - (s b.1).1),
    sq_nonneg ((s a.1).2 - (s b.1).2)]

#print axioms recedes
#print axioms vanishes
#print axioms remote

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight.Wick
