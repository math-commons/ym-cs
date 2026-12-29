import ThreeAdditions
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexOrder ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison
noncomputable section
variable {M N : Shape} {l : ℕ+} {Y : Laws M} {W : Laws N}
    {s h β τ t r A B F c S : ℝ} {U V : Field M} {k : ℤ}
open Cells
variable {J : Laws (fine l M)} {D : Window l M}

variable {K H T C L δ q d : ℝ} {w : ℕ → ℝ} {R : ℕ}
    {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
variable {G : Field M → Triple} {I : Field (fine l M)}

def Ledger (Y : Laws M) (Q : Field M → ℝ) (B K H : ℝ) :=
  ∀ V, Y.live V → |B*(Y.loss V-Y.loss 1)| ≤ K*Q V + H

theorem Ledger.start (M : Shape) (β : ℝ) (k : ℤ) (a : 0 ≤ K) (b : 0 ≤ H) :
    Ledger (Laws.start M β k) energy β K H := by
  intro V h
  rw [Laws.zero_loss β k h,Laws.zero_loss β k (Laws.nonzero _ _ _),sub_self,mul_zero,abs_zero]
  exact add_nonneg (mul_nonneg a (energy_nonneg _)) b

theorem Ledger.centered (a : Ledger Y Q B K H) (k : 0 ≤ K)
    (u : ∀ V, Y.live V → Q V ≤ d*energy V) : Centered Y B (K*d) H := by
  intro V h
  rw [mul_assoc]
  exact (a V h).trans (add_le_add_left (mul_le_mul_of_nonneg_left (u V h) k) _)

theorem ledger_step {x y z : ℝ} (b : 0 < B) (s : 2*B ≤ F)
    (k : 0 ≤ K) (m : y ≤ z) (a : |F*x| ≤ K*y + H) :
    |B*x| ≤ (K*z+H)/2 := by
  have f := (by positivity : 0 < 2*B).trans_le s
  rw [abs_mul,abs_of_pos f] at a
  rw [abs_mul,abs_of_pos b]
  linarith only [a,mul_le_mul_of_nonneg_left m k,mul_le_mul_of_nonneg_right s (abs_nonneg x)]

end
end YMCS.Torus.Vacuum.Forest
