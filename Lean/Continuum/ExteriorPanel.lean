import ExteriorThermal
import ExteriorGrid
/-! Horizontal and vertical spectra of a two-dimensional family of traces. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

variable {m : ℕ} {s : ℝ}

structure Panel where
  G : ℝ → ℝ → ℝ
  A : ℝ → ℕ → ℝ
  D : ℝ → ℕ → ℝ
  row : ∀ s, 0 < s → HeatList (fun l => G l s) (A s)
  col : ∀ l, 0 < l → HeatList (G l) (D l)

namespace Panel
variable (v : Panel)

def baseVal := v.D 1 0
def root (m : ℕ) (i : ℕ) := v.D m i / v.baseVal ^ m
def val (s : ℝ) (m : ℕ) := exp (v.G m s) / (v.baseVal ^ m) ^ s
def scale (s : ℝ) := v.A s 0 / v.baseVal ^ s

lemma pos : 0 < v.baseVal := (v.col 1 one_pos).top

lemma root_sum (hm : 0 < m) (hs : 0 < s) :
    HasSum (fun i => v.root m i ^ s) (v.val s m) := by
  have d := v.col m (by exact_mod_cast hm)
  simp only [root,Real.div_rpow (d.1 _) (pow_nonneg v.pos.le m)]
  exact (d.2.2 s hs).div_const _

lemma val_scale (hs : 0 < s) (hm : 0 < m) :
    v.val s m = v.scale s ^ m * moments (thermal (v.A s) 1) m := by
  have d := v.row s hs
  rw [moments_eq d one_pos hm,mul_one,rpow_one,val,scale,div_pow]
  rw [← Real.rpow_natCast_mul v.pos.le, mul_comm (m:ℝ),Real.rpow_mul_natCast v.pos.le]
  have h := pow_pos d.top m
  field_simp

lemma first_id (hs : 0 < s) :
    v.val s 1 = v.scale s * mass (thermal (v.A s) 1) := by
  rw [v.val_scale hs one_pos,pow_one]
  simp [mass,moments]

lemma coeff (hs : 0 < s) (p : ℕ) :
    coefficient (v.val s) p = v.scale s ^ p * u (thermal (v.A s) 1) p := by
  rw [u,← scale_input]
  exact coefficient_agree _ fun i a _ => v.val_scale hs a

lemma one_le (hs : 0 < s) : 1 ≤ v.val s 1 := by
  have d := v.root_sum one_pos hs
  have b (i) : 0 ≤ v.root 1 i ^ s := by
    simp only [root,Nat.cast_one,pow_one]
    exact rpow_nonneg (div_nonneg ((v.col 1 one_pos).1 _) v.pos.le) _
  have t := le_hasSum d 0 (fun i _ => b i)
  have u : v.root 1 0 = 1 := by
    rw [root,Nat.cast_one,pow_one]
    exact div_self v.pos.ne'
  simpa only [u,Real.one_rpow] using t

lemma first_upper (hs : 1 ≤ s) :
    v.val s 1 ≤ mass (thermal (v.D 1) 1) := by
  have w := thermal_list (v.col 1 one_pos) one_pos
  have d := v.root_sum one_pos (zero_lt_one.trans_le hs)
  refine hasSum_le (fun i => ?_) d w.sum.hasSum
  have u : v.root 1 i = thermal (v.D 1) 1 i := by simp [root,thermal,baseVal]
  rw [u]
  simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge' (w.nn i) (at_most w i) zero_le_one hs

lemma root_max (hm : 0 < m) : v.root m 0 ≤ 1 := by
  have d := v.col m (by exact_mod_cast hm)
  have q : 0 ≤ v.root m 0 := div_nonneg (d.1 _) (pow_nonneg v.pos.le _)
  by_contra! h
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (mass (thermal (v.D 1) 1)^m) h
  have b : 1 ≤ mass (thermal (v.D 1) 1)^m :=
    one_le_pow₀ (mass_one (thermal_list (v.col 1 one_pos) one_pos))
  have np : 1 ≤ n := by
    by_contra! p
    rw [show n = 0 by omega,pow_zero] at hn
    exact hn.not_ge b
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast np
  have hp := zero_lt_one.trans_le nn
  have a := le_hasSum (v.root_sum hm hp) 0 fun i _ =>
    rpow_nonneg (div_nonneg (d.1 i) (pow_nonneg v.pos.le m)) _
  rw [rpow_natCast] at a
  refine hn.not_ge (a.trans (le_trans ?_ (pow_le_pow_left₀
    (zero_le_one.trans (v.one_le hp)) (v.first_upper nn) m)))
  have e := power_bound (v.row n hp) one_pos hm
  simp only [mul_one] at e
  rw [val,val,Nat.cast_one,pow_one,div_pow]
  rw [rpow_natCast,rpow_natCast,← pow_mul,← pow_mul,mul_comm m n]
  exact div_le_div_of_nonneg_right e (pow_nonneg v.pos.le _)

end Panel

end Exterior
end YMCS.Five
end
