import LevelTariffResolve
import LevelTariffPart
/-!
# Proportional bound with the fine displacement charge
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Tariff
open Quantity
open Source
open YMCS.Torus YMCS.Torus.Vacuum
open Station Schwarz
variable {ι α : Type} [Fintype ι] {r C η : ℝ}
variable (T : Input ι α r) {q p : Vec ι}
variable [Fintype α] {ε : ℝ}
open Slice Forest Comparison.Window
variable {l : ℕ+} {M : Shape} {P : Modes l M → ℂ} {z : ℂ}
  (ν : Measure Colour.Triple) [ν.IsAddHaarMeasure] {b : ℝ}
variable {x : ℝ}
def allowance (x : ℝ) (l : ℕ+) (M : Shape) (b : ℝ) := (Fintype.card (Free l M):ℝ) * (2*x+12*b^2)

theorem proportional (h : Source.Budget ε) (pos : 0 < x) (low : x ≤ 1/2) (hr : 0 < r)
    (rep : Quantity.Linear (x*ε) r b (fun x => YMCS.SignedCover.TiltDisk.rotate z (P x)))
    (n₀ : Complex.exp (YMCS.SignedCover.TiltDisk.rotate z (P 0)) = 1) :
    Quantity.Within (Tariff.allowance x l M b) (CubeTest.part ν r P z) := by
  obtain ⟨κ,_,U,p,c,y,n,f,e⟩ := rep
  obtain ⟨q,hq,C,η,t,small,cost⟩ := solve U h pos low hr y n
  have val (x) (hx : x ∈ balls l M r) := (e x hx).trans (shifted U hq t c _)
  obtain ⟨Q,j,g⟩ := Tariff.factor (expand U hq) ν pos low hr small cost val
  rw [Source.split] at g
  have first := val 0 (CubeTest.cube_zero l M hr)
  rw [Source.split,show realIn (0 : Modes l M) = 0 by funext i; exact map_zero Cut.inject] at first
  have yy : ∀ e, bill U e ≤ ε := fun i => (y i).trans (mul_le_of_le_one_left h.pos.le (by linarith))
  have a := Quantity.origin U yy (by linarith [h.top]) hr hq first
  have u := Within.const a
  rw [Complex.exp_sub,n₀,div_one] at u
  rw [g]
  apply (u.multiply j).weaken
  have v := (shift_size U h yy hr hq t).trans (mul_le_mul_of_nonneg_left f zero_le_two)
  unfold Tariff.allowance
  rw [mul_add,add_comm,mul_comm (2*x)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (by nlinarith [pow_le_pow_left₀ (norm_nonneg _) v 2])
    (Nat.cast_nonneg _))

#print axioms proportional

end Tariff

end YMCS.Level.PureGuard
