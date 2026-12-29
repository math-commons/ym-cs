import CellLower
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

variable {m : ℕ}


lemma pays_next (hl : 2 ≤ (l.val:ℝ)) (b : 1 ≤ B)
    (a : 11*log l.val ≤ A) (p : A+11*log B ≤ γ*B) :
    A+11*log ((l.val:ℝ)*B) ≤ γ*((l.val:ℝ)*B) := by
  have h := log_nonneg (show 1 ≤ (l.val:ℝ) by linarith)
  have x := log_nonneg b
  have u : 0 ≤ γ*B := by linarith
  rw [Real.log_mul (by positivity) (by linarith)]
  linarith only [p,a,x,mul_le_mul_of_nonneg_right hl u]

def unitRate (t τ : ℝ) := min t (1/(2*τ)) / 32

lemma unit_pos (ht : 0 < t) (hτ : 0 < τ) : 0 < unitRate t τ := by
  unfold unitRate
  positivity

lemma price_lines (hr : 0 < r) :
    32*(unitRate t τ*r) ≤ t*r ∧ 32*(unitRate t τ*r) ≤ r/(2*τ) := by
  have h : 32*(unitRate t τ*r) = min t (1/(2*τ))*r := by unfold unitRate; ring
  rw [h]
  exact ⟨mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le,
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le).trans_eq (by ring)⟩

end
end YMCS.Torus.Vacuum.Forest
