import TorusStressMotion
/-! No rate of convergence of the scalar profile is assumed. Positivity of the replicated heat moments gives the discrete secant order. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

variable {F : ℕ → ℝ} {n m j : ℕ}

def rise (F : ℕ → ℝ) (n : ℕ) := F (n+1) - F n

lemma rises (e : AxisTrace F) (i : 0 < n) : rise F n ≤ rise F (n+1) := by
  have v := (e 0).middle (a:=n) (b:=n+1) (c:=n+1+1) i (by omega) (by omega)
  simp only [mul_zero,sub_zero,sq,← Real.exp_add,Real.exp_le_exp] at v
  unfold rise
  linarith

lemma rise_mono (e : AxisTrace F) (i : 0 < n) (l : n ≤ m) : rise F n ≤ rise F m := by
  induction m, l using Nat.le_induction with
  | base => exact le_rfl
  | succ m v ih => exact ih.trans (rises e (i.trans_le v))

lemma rise_sum (e : AxisTrace F) (i : 0 < n) (l : n ≤ m) :
    ((m:ℝ)-n) * rise F n ≤ F m - F n ∧ F m - F n ≤ ((m:ℝ)-n) * rise F m := by
  induction m, l using Nat.le_induction with
  | base => simp
  | succ m v ih =>
    have p := rise_mono e i v
    have b := rises e (i.trans_le v)
    have g := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr (show (n:ℝ) ≤ m by exact_mod_cast v))
    have t : F (m+1) - F m = rise F m := rfl
    rw [Nat.cast_succ]
    constructor
    · linarith only [p,ih.1,t]
    linarith only [g,b,ih.2,t]

lemma rise_lo (e : AxisTrace F) (i : 0 < n) (v : n < m) (u : 0 < a) :
    (F m - F n) / (a*m-a*n) ≤ rise F m / a := by
  have z : (n:ℝ) < m := by exact_mod_cast v
  rw [← mul_sub,div_le_div_iff₀ (mul_pos u (sub_pos.mpr z)) u]
  simpa only [mul_assoc,mul_comm,mul_left_comm] using
    mul_le_mul_of_nonneg_left (rise_sum e i v.le).2 u.le

lemma rise_hi (e : AxisTrace F) (i : 0 < n) (v : n < m) (u : 0 < a) :
    rise F n / a ≤ (F m - F n) / (a*m-a*n) := by
  have z : (n:ℝ) < m := by exact_mod_cast v
  rw [← mul_sub,div_le_div_iff₀ u (mul_pos u (sub_pos.mpr z))]
  simpa only [mul_assoc,mul_comm,mul_left_comm] using
    mul_le_mul_of_nonneg_left (rise_sum e i v.le).1 u.le

end YMCS.Marked.Stress
end
