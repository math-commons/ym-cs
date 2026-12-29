import CutLengthPair
/-!
# Real samples controlling the complex scale fixed by the time cut
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb
namespace Halving
variable {B t : ℝ} {z : ℂ} {d : ℕ}

theorem change_eq (k : ℤ) (n m j : ℕ) (h : 1 ≤ x)
    (q : 1 ≤ y) :
    Micro.change k n m j x (↑(base j * (x-y))) =
      ↑(logRatio k n m j y - logRatio k n m j x) := by
  have a := (mul_pos (base_pos j) (zero_lt_one.trans_le h)).le
  have b : 0 ≤ base j * x - base j * (x-y) := by
    linarith only [mul_pos (base_pos j) (zero_lt_one.trans_le q)]
  rw [Micro.change,Micro.jump,Micro.jump,real_change _ k a b,real_change _ k a b,
    show base j * x - base j * (x-y) = base j * y by ring]
  unfold logRatio board ratioLog unitBox
  push_cast
  ring


def window (B : ℝ) := (atTop : Filter ℕ) ×ˢ 𝓟 (Set.Icc (1:ℝ) B)

def gaugeAt (c : ℝ) (n m : ℕ) (a : ℕ × ℝ) := span c n m a.1 a.2

theorem widened (u : 1 ≤ B) (l n m : ℕ) (p : Prices 1 D) :
    Micro.Vanishing (window B) (Micro.field l n m) (gaugeAt (Mirror.fee l D) n m) := by
  constructor
  · refine eventually_prod_principal_iff.mpr ?_
    filter_upwards [preparation n m 1 u,preparation n m 2 u] with j q v x h
    exact pair_disk l (q x h) (v x h) p
  intro s a _ ε e
  refine eventually_prod_principal_iff.mpr ?_
  let c := Mirror.fee l D
  filter_upwards [wider l n m B (B * Micro.unit c * s) e] with j q x h
  have r := zero_lt_one.trans_le h.1
  have y := Micro.unit_pos c
  have t := size_pos n m j
  let d := x * Micro.unit c * s / size n m j
  have v : 1 ≤ x + d := h.1.trans (le_add_of_nonneg_right (by unfold d; positivity))
  have g : |x+d-x| ≤ B*Micro.unit c*s / size n m j := by
    rw [add_sub_cancel_left,abs_of_pos (by unfold d; positivity : 0 < d)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h.2 y.le) a.le) t.le
  refine ⟨↑(-s),?_ ,?_⟩
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos a]
  change ‖Micro.change l n m j x ((span c n m j x:ℂ) * ↑(-s))‖ < ε
  have f : span c n m j x * (-s) = base j * (x - (x+d)) := by rw [span_eq]; unfold d; ring
  rw [← Complex.ofReal_mul,f,change_eq l n m j h.1 v,Complex.norm_real,Real.norm_eq_abs]
  exact q _ h _ v g

#print axioms change_eq
#print axioms widened

end Halving

end YMCS.Marked.FiniteLevel.Flow
