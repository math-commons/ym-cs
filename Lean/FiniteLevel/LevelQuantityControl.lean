import LevelQuantityCenter
import LevelQuantityPart
/-!
# Two-sided cost in terms of the incoming linear coefficient
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Quantity
open Source
open YMCS.Torus YMCS.Torus.Vacuum
open Station Schwarz
variable {ι α : Type} [Fintype ι] {r C η : ℝ}
variable (T : Input ι α r) {q p : Vec ι}
variable [Fintype α] {ε : ℝ}
open Slice Forest Comparison.Window
variable {l : ℕ+} {M : Shape} {P : Modes l M → ℂ} {z : ℂ}
  (ν : Measure Colour.Triple) [ν.IsAddHaarMeasure] {b : ℝ}
def Linear (ε r b : ℝ) (D : Modes l M → ℂ) :=
  ∃ (α : Type) (_ : Fintype α) (T : Input (Free l M) α r) (p : Vec (Free l M)) (c : ℂ),
    (∀ e, bill T e ≤ ε) ∧ ‖p‖ ≤ ε*r ∧ ‖p+grad T 0‖ ≤ b ∧
    ∀ x ∈ balls l M r, D x = c + field p (realIn x) + sumAt T (realIn x)

def loss (l : ℕ+) (M : Shape) (b : ℝ) := (Fintype.card (Free l M):ℝ) * (2+12*b^2)

theorem control (h : Source.Budget ε) (hr : 0 < r)
    (rep : Linear ε r b (fun x => YMCS.SignedCover.TiltDisk.rotate z (P x)))
    (n₀ : Complex.exp (YMCS.SignedCover.TiltDisk.rotate z (P 0)) = 1) :
    Within (loss l M b) (CubeTest.part ν r P z) := by
  obtain ⟨κ,_,U,p,c,y,n,f,e⟩ := rep
  obtain ⟨q,hq,C,η,t,small,cost⟩ := Source.resolve U h hr y n
  have val (x) (hx : x ∈ balls l M r) := (e x hx).trans (shifted U hq t c _)
  obtain ⟨Q,j,g⟩ := pivot (expand U hq) ν hr small cost val
  rw [Source.split] at g
  have first := val 0 (CubeTest.cube_zero l M hr)
  rw [Source.split,show realIn (0 : Modes l M) = 0 by funext i; exact map_zero Cut.inject] at first
  have a := Quantity.origin U y (by linarith [h.top]) hr hq first
  have u := Within.const a
  rw [Complex.exp_sub,n₀,div_one] at u
  rw [g]
  apply (u.multiply j).weaken
  have v := (shift_size U h y hr hq t).trans (mul_le_mul_of_nonneg_left f zero_le_two)
  unfold loss
  rw [mul_add,add_comm,mul_comm 2]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (by nlinarith [pow_le_pow_left₀ (norm_nonneg _) v 2])
    (Nat.cast_nonneg _))

#print axioms control

end Quantity

end YMCS.Level.PureGuard
