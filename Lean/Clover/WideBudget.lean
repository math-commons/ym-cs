import WideAxis
/-!
# Bounds for all the shapes used by the shifted trace proof
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.WindowTest
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox Torus.ShortTrace
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}


def price (m s : ℕ) : ℝ := if s ≤ m then 1 else 1536*((s:ℝ)/m)^2

lemma one_price (hm : 0 < m) (s : ℕ) : 1 ≤ price m s := by
  rw [price]
  split
  · exact le_rfl
  · next h =>
    have a : 1 ≤ (s:ℝ)/m := (one_le_div (by positivity)).mpr (by exact_mod_cast (by omega : m ≤ s))
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ a)

lemma short_side (hm : 0 < m) (b : m ≤ s) (k : x ≤ s) :
    factor m x ≤ 8*s/m := by
  rw [factor]
  have z : (x:ℝ) ≤ s := by exact_mod_cast k
  split
  · rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (by omega : m ≤ 8*s)
  · gcongr

lemma joint (hm : 0 < m) (b : m ≤ s) (u : 0 < t) (v : 0 < x) (z : t*x ≤ 3*s) :
    factor m t * factor m x ≤ 192*s/m := by
  have g : (t:ℝ)*x ≤ 3*s := by exact_mod_cast z
  have q : (1:ℝ) ≤ m := by exact_mod_cast hm
  have w := mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℝ) s)
  by_cases ht : t ≤ 3*m
  · rw [factor,if_pos ht,one_mul]
    have y := short_side hm (show m ≤ 3*s by omega) ((Nat.le_mul_of_pos_left x u).trans z)
    push_cast at y
    refine y.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    linarith only [Nat.cast_nonneg (α:=ℝ) s]
  by_cases hx : x ≤ 3*m
  · rw [show factor m x = 1 by simp [factor,hx],mul_one]
    have y := short_side hm (show m ≤ 3*s by omega) ((Nat.le_mul_of_pos_right t v).trans z)
    push_cast at y
    refine y.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    linarith only [Nat.cast_nonneg (α:=ℝ) s]
  rw [factor,factor,if_neg ht,if_neg hx]
  field_simp
  linarith only [w,g]

theorem afford (hm : 0 < m) (u : 0 < t) (v : 0 < x) (z : t*x ≤ 3*s) (a : y ≤ s) :
    factor m t * factor m x * factor m y ≤ price m s := by
  rw [price]
  split
  · next b =>
    have p := (Nat.le_mul_of_pos_right t v).trans z
    have q := (Nat.le_mul_of_pos_left x u).trans z
    simp [factor,show t ≤ 3*m by omega,show x ≤ 3*m by omega,show y ≤ 3*m by omega]
  · next b =>
    have j := Nat.le_of_not_ge b
    refine (mul_le_mul (joint hm j u v z) (short_side hm j a)
      (zero_le_one.trans (unit hm _)) (by positivity)).trans_eq ?_
    ring

#print axioms one_price
#print axioms afford

end YMCS.Marked.FiniteLevel.WindowTest
