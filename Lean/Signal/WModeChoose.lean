import WModeTiny
/-! Extract one date pair with positive spatial mean after removing the small-lag band. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open scoped InnerProductSpace
variable {N : Shape} {k : ℕ}

open Time.Separation
variable {S m : ℕ} {δ A B : ℝ} {X : Type} [Fintype X] {p : X → ℝ}

lemma length_pos (S : ℕ) (δ : ℝ) : 0 < length S δ := Nat.succ_pos _

lemma delay_upper (d : 0 < δ) (x y : Fin (length S δ)) :
    (delay x y:ℝ) ≤ δ * S := by
  have u : delay x y ≤ ⌊δ*S/4⌋₊ := by unfold delay;unfold length at *;omega
  exact (Nat.cast_le.mpr u).trans ((Nat.floor_le (by positivity : 0 ≤ δ*S/4)).trans
    (by linarith only [show 0 ≤ δ*S by positivity]))

theorem choose_pair (s : 0 < S) (d : 0 < δ) (v : 1 ≤ δ^2*S)
    (b : 0 ≤ B) (small : 128*B < A)
    (Q : Fin (length S δ) → Fin (length S δ) → ℝ)
    (total : A*(length S δ:ℝ)^2 ≤ ∑ i, ∑ j, Q i j)
    (log : ∀ i j, (delay i j:ℝ) < δ^2*S →
      Q i j ≤ B * (1 + Real.log (zoom S (delay i j)))) :
    ∃ i j, δ^2*S ≤ (delay i j:ℝ) ∧ A/2 ≤ Q i j := by
  by_contra! z
  have a : 0 < A := by linarith
  have p (i j : Fin (length S δ)) : Q i j ≤ A/2 + B * tiny S δ (delay i j) := by
    rcases lt_or_ge (delay i j:ℝ) (δ^2*S) with w|w
    · exact (log i j w).trans ((mul_le_mul_of_nonneg_left (tiny_log s w) b).trans
        (le_add_of_nonneg_left (by positivity)))
    exact (z i j w).le.trans (le_add_of_nonneg_right (mul_nonneg b (tiny_nonneg _ _ _)))
  have h (i : Fin (length S δ)) : ∑ j, Q i j ≤ (length S δ:ℝ)*(A/2+B*64) := by
    refine (sum_le_sum (fun j _ => p i j)).trans ?_
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
    have u := mul_le_mul_of_nonneg_left (tiny_row s d v i) b
    linarith only [u]
  have t := total.trans (sum_le_sum fun i _ => h i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  have y : (0:ℝ) < length S δ := by exact_mod_cast length_pos S δ
  have w := mul_lt_mul_of_pos_right small (sq_pos_of_pos y)
  linarith only [t,w]

#print axioms choose_pair

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
