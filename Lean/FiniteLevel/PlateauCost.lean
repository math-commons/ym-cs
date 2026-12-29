import PlateauGate
/-!
# The fixed-shape criterion costs only linearly many bits of absolute precision in the rank
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Plateau
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {r n m k K i j : ℕ} {x y t s h d D B R C b ε δ z u v : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X : ℕ → ℝ}

open ThinDisk.Pack

theorem linear_rounds : ∃ D : ℕ, ∀ r : ℕ, rounds r ≤ D*(r+2) := by
  obtain ⟨d,w⟩ := demand_growth
  refine ⟨d+4,fun r => ?_⟩
  have q : ThinDisk.Pack.pad r ≤ (2:ℝ)^(r+2) := by
    have u : r+2 ≤ 2^(r+2) := Nat.lt_two_pow_self.le
    unfold ThinDisk.Pack.pad
    exact_mod_cast u
  have u : doublings r ≤ (r+2)*d + 3*r := by
    apply Nat.clog_le_of_le_pow
    apply Nat.ceil_le.mpr
    push_cast
    rw [pow_add,pow_mul,pow_mul]
    refine le_trans (b:=need r) (by linarith only [(w r).1]) ((w r).2.trans ?_)
    have e : 0 ≤ ThinDisk.Pack.pad r := by unfold ThinDisk.Pack.pad; positivity
    exact mul_le_mul (pow_le_pow_left₀ e q _) (pow_le_pow_left₀ (by norm_num)
      (by norm_num : (6:ℝ) ≤ 2^3) _) (by positivity) (by positivity)
  have v : widths r ≤ r+1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  unfold rounds
  nlinarith only [u,v]

def bits (r : ℕ) := 14 + 43*rounds r

lemma dyadic (r : ℕ) : 1 / (2:ℝ)^bits r ≤ allowanceAt r := by
  rw [bits,pow_add,pow_mul,allowanceAt,margin,factor_eq]
  have p : 0 < ((2:ℝ)^43)^rounds r := by positivity
  field_simp
  norm_num

theorem precision : ∃ D : ℕ, ∀ r : ℕ, 1 / (2:ℝ)^(D*(r+2)) ≤ allowanceAt r := by
  obtain ⟨D,u⟩ := linear_rounds
  refine ⟨14+43*D,fun r => le_trans ?_ (dyadic r)⟩
  apply one_div_le_one_div_of_le (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  unfold bits
  nlinarith only [u r]

#print axioms linear_rounds
#print axioms dyadic
#print axioms precision
end YMCS.Marked.FiniteLevel.Plateau
