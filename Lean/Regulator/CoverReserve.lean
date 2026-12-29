import UncutChain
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

/-- Keep half the decay and any desired fixed power. This lets
different proofs use the same summation without a minimum period. -/
def coverReserve (C μ : ℝ) (p : ℕ) := C*(p.factorial:ℝ)/(μ/2)^p

def coverBill (M : Shape) (C μ L : ℝ) (p : ℕ) :=
  coverReserve C μ p * count M * exp (-(μ/2)*L) / L^p

variable {μ L : ℝ} {p : ℕ}

lemma bill_sign (h : 0 ≤ C) (j : 0 < μ) (g : 0 < L) :
    0 ≤ coverBill M C μ L p := by
  have m := count_pos M
  unfold coverBill coverReserve
  positivity

theorem bill_initial (h : 0 ≤ C) (j : 0 < μ) (g : 0 < L) :
    C * count M * exp (-μ*L) ≤ coverBill M C μ L p := by
  have e := pow_div_factorial_le_exp (μ/2*L) (by positivity) p
  have y := (div_le_iff₀ (by positivity : (0:ℝ) < p.factorial)).mp e
  have m := count_pos M
  have a := mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ C * count M * exp (-μ*L))
  rw [← mul_assoc, mul_assoc (C * count M) (exp _) (exp _),← exp_add,
    show -μ*L+μ/2*L = -(μ/2)*L by ring] at a
  unfold coverBill coverReserve
  rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  rw [mul_pow] at a
  convert a using 1 <;> ring

/-- The factor K acts on a total difference on the preceding grid.
In the positive comparison K=1 and degree four suffices. -/
theorem bill_step (h : 0 ≤ C) (j : 0 < μ) (g : 0 < L)
    (_a : 0 ≤ K) (slack : 2*K*(l.val:ℝ)^3 ≤ (l.val:ℝ)^p) :
    K*(2*coverBill (fine l M) C μ (l.val*L) p) ≤ coverBill M C μ L p := by
  have y : (1:ℝ) ≤ l.val := by exact_mod_cast l.property
  have x : exp (-(μ/2)*(l.val*L)) ≤ exp (-(μ/2)*L) := by
    rw [exp_le_exp]
    exact mul_le_mul_of_nonpos_left (le_mul_of_one_le_left g.le y) (by linarith)
  have m := count_pos M
  have w : 0 ≤ coverReserve C μ p := by unfold coverReserve; positivity
  unfold coverBill
  rw [count_dilation,mul_pow]
  calc
    _ = (2*K*(l.val:ℝ)^3 * exp (-(μ/2)*(l.val*L))) *
        (coverReserve C μ p * count M) / ((l.val:ℝ)^p * L^p) := by ring
    _ ≤ ((l.val:ℝ)^p * exp (-(μ/2)*L)) * (coverReserve C μ p * count M) /
        ((l.val:ℝ)^p * L^p) := by gcongr
    _ = _ := by field_simp

end
end YMCS.Torus.Vacuum.Forest
