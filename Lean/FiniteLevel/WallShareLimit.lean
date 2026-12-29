import WallMoments
/-!
# A wall lower bound across refinements forces one continuum state of the same weight
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

open Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open CapSignal
variable {l n m j r M : ℕ} {C : ℝ} {P : Period → ℝ}
variable {b t : ℝ} {Y : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior (thermal)
lemma moment_magnitude (u : HeatList f Y) (q : 0 < t) (v : 0 < M) :
    exp (f (M*t) - M * f t) =
      moments (Five.Exterior.thermal Y t) M / (mass (Five.Exterior.thermal Y t))^M := by
  rw [Real.exp_sub,Real.exp_nat_mul,moments_eq u q v,thermal_mass u q,div_pow,
    div_div_div_cancel_right₀]
  exact (pow_pos (Real.rpow_pos_of_pos u.top t) _).ne'

lemma high_moment {w : ℕ → ℝ} (u : UnitList w) (v : 0 < M) :
    moments w M ≤ mass w :=
  hasSum_le (fun i => pow_le_of_le_one (u.nn i) (at_most u i) v.ne')
    (powers_sum u v).hasSum u.sum.hasSum

lemma dyadic_test {w : ℕ → ℝ} (u : UnitList w)
    (h : ∀ i : ℕ, b^(2^(i+1)) ≤ moments w (2^(i+1)) / (mass w)^(2^(i+1))) :
    b * mass w ≤ 1 := by
  by_contra! no
  have p := one_pos.trans_le (mass_one u)
  obtain ⟨d,r⟩ := pow_unbounded_of_one_lt (mass w) no
  have y : d ≤ 2^(d+1) := by have := Nat.lt_two_pow_self (n:=d+1); omega
  have g := (le_div_iff₀ (pow_pos p _)).mp (h d)
  rw [← mul_pow] at g
  exact (r.trans_le (pow_le_pow_right₀ no.le y)).not_ge
    (g.trans (high_moment u (by positivity)))

theorem win_moment (p : 0 < b) (u : wins l n m j b)
    (z : 0 < CapSignal.part (regularGrid m) l n 1 j) (d : ℕ) :
    b^(2^(d+1)) < traceMoment (regularGrid m) l n (2^(d+1)) j := by
  obtain ⟨I,f,e,o,H,y,_⟩ := unpaired (filled (Plane.Row (spatial n m j))) l
  obtain ⟨x,w⟩ := u
  rw [short_diag n m j y,long_diag n m j y,first_reading n m j y] at w
  rw [traceMoment,lt_div_iff₀ (pow_pos z _),← mul_pow,first_reading n m j y,layer_reading n m j y]
  exact Kernel.partition_floor _ (half_symm n m j y) (mul_nonneg p.le (Kernel.mass_nn _)) w d

theorem share_limit (p : Candidate 1 l P) (z : 0 < b)
    (u : ∃ᶠ j in atTop, wins l n m j b)
    (q : HeatList (fun s => Five.box P (scale (regularGrid m) n) s 2 2) Y) :
    b * mass (Five.Exterior.thermal Y (aspect n)) ≤ 1 := by
  apply dyadic_test (thermal_list q (aspect_pos n))
  intro d
  rw [← moment_magnitude q (aspect_pos n) (by positivity)]
  refine ge_of_tendsto_of_frequently
    (moment_limit _ (grid_even m) (by positivity) n p) ?_
  exact (u.and_eventually (part_positive _ (grid_even m) l n 1)).mono
    fun _ h => (win_moment z h.1 h.2 d).le

#print axioms moment_magnitude
#print axioms high_moment
#print axioms dyadic_test
#print axioms win_moment
#print axioms share_limit

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
