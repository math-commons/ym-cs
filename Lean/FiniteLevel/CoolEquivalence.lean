import CoolRank
/-!
# Thermal rank is equivalent to the improved strict wall criterion at each integer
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
variable {b : ℝ}

theorem bound_win_below (p : 0 < b) (q : b*C < 1)
    (u : pairBound l n m j C) (w : 0 < CapSignal.part (regularGrid m) l n 2 j) :
    wins l n m j b := by
  apply find_win
  apply (mul_le_mul_of_nonneg_left u p.le).trans_lt
  rw [← mul_assoc]
  exact mul_lt_of_lt_one_left w q

theorem below_rank (o : 0 < r) (h : ThermalBound.Scalar l r)
    (p : 0 < b) (v : b < 1/(r:ℝ)) : frequentWalls l b := by
  have w : (r:ℝ) < 1/b := by
    rw [lt_div_iff₀ p,mul_comm]
    exact (lt_div_iff₀ (Nat.cast_pos.mpr o)).mp v
  obtain ⟨C,a,c⟩ := exists_between w
  have e : b*C < 1 := by rw [mul_comm]; exact (lt_div_iff₀ p).mp c
  refine (aspect_zero.eventually Thin.short).frequently.mono ?_
  intro n y
  obtain ⟨m,z⟩ := (late_bound h a (n:=n) y.2).exists
  exact ⟨m,((z.and (part_positive _ (grid_even m) l n 2)).mono
    fun _ t => bound_win_below p e t.1 t.2).frequently⟩

theorem sharp_wall (o : 0 < r) :
    (∃ b : ℝ, 1/((r:ℝ)+1) < b ∧ frequentWalls l b) ↔ ThermalBound.Scalar l r := by
  constructor
  · rintro ⟨b,p,u⟩
    exact u.linear o p
  intro h
  have p : 0 < (r:ℝ) := Nat.cast_pos.mpr o
  obtain ⟨b,a,c⟩ := exists_between (one_div_lt_one_div_of_lt p (lt_add_one _))
  exact ⟨b,a,below_rank o h (lt_trans (by positivity) a) c⟩

theorem sharp_probe (o : 0 < r) :
    (∃ b : ℝ, 1/((r:ℝ)+1) < b ∧ ∃ᶠ n in atTop, ∃ m, ∃ᶠ j in atTop,
      passesProbe l n m j b) ↔ ThermalBound.Scalar l r := by
  simp only [passes_iff,← sharp_wall o,frequentWalls]

#print axioms bound_win_below
#print axioms below_rank
#print axioms sharp_wall
#print axioms sharp_probe

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
