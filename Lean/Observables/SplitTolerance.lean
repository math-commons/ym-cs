import SplitLate

/-!
# Thermal convergence eventually beats the geometric tolerance at every scale
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}
open YMCS.Five.Exterior.Slab YMCS.Five.Exterior.Slab.Reading
open Five.Exterior.LimitRank
variable {δ : ℝ}
variable {μ z : ℝ}

open YMCS.Five.Exterior.Slab.Band

lemma threshold_scale (j : 1 ≤ J) (u : 0 < μ) (d : ℕ) :
    ∀ᶠ n in atTop, ∀ k : ℕ, threshold d μ (2^k*n) ≤ toleranceAt J (threshold d μ n) k := by
  have g : 0 < J := zero_lt_one.trans_le j
  have a : 0 < (1/(4*J^3))*(32*pref d) := by have := pref_pos d; positivity
  filter_upwards [(threshold_limit d u).eventually (gt_mem_nhds a)] with n q
  intro k
  induction k with
  | zero => simp [toleranceAt]
  | succ k ih =>
    have z := threshold_pos d μ (2^k*n)
    have l : exp (-μ*unitSize n) ≤ 1/(4*J^3) := by
      apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ)<32) (pref_pos d))
      rw [mul_comm (32*pref d) (1/(4*J^3))]
      exact q.le
    have y : unitSize n ≤ unitSize (2^k*n) := by
      unfold unitSize
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.le_mul_of_pos_left n (pow_pos (by decide : (0:ℕ)<2) k))
        (by norm_num)
    have w : exp (-μ*unitSize (2^k*n)) ≤ 1/(4*J^3) :=
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left y (neg_nonpos.mpr u.le))).trans l
    rw [pow_succ',mul_assoc,show threshold d μ (2*(2^k*n)) =
      threshold d μ (2^k*n)*exp (-μ*unitSize (2^k*n)) by
        rw [threshold,threshold,size_double,mul_assoc (32*pref d),←exp_add]
        congr 2
        ring]
    exact (mul_le_mul ih w (exp_pos _).le (z.le.trans ih)).trans_eq (by
      unfold toleranceAt;rw [pow_succ _ k,mul_assoc])

#print axioms threshold_scale

end YMCS.Marked.InfiniteBox.FiniteRead
