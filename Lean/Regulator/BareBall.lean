import BareEnergy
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

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace WilsonBall
variable {ι : Type} [Fintype ι] [DecidableEq ι] {β : ℝ}


open Slice.Continuation.Combined
lemma double_ball {η : ℝ} (p : 0 < β) (j : t ≤ 1)
    (s₀ : 2/√β < η) (disk : WilsonFree.Window r K ρ η)
    (h : 48 + detPrice k r K ρ ≤ C)
    (d : ∀ U : Field M, ‖determinant k U‖^2 ≤
      ‖determinant k (1:Field M)‖^2 * exp (C*count M)) :
    LinkBall (paired (N := M) β k) β C t := by
  constructor
  · intro U w
    have nz := physical_nz disk (small_one (M := M) disk.pos) k
    obtain ⟨z,g,v⟩ := det_ratio disk k (is_small p s₀ w)
    rw [norm_div,div_pow,div_eq_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr nz))] at g
    rw [paired,gauge_one,one_mul,paired,g,mul_comm (exp z),mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [gauge,← exp_add,exp_le_exp]
    have y := (abs_le.mp v).1
    linarith only [y,energy_price p w,mul_le_mul_of_nonneg_right h (count_pos M).le]
  · intro U _
    rw [paired,paired,gauge_one,one_mul,mul_comm (gauge β U)]
    exact mul_le_mul (d _) (gauge_outer p j _) (gauge_pos _ _).le (by positivity)

/-- Uniform even at depth zero. The large-field determinant is controlled
on the full compact configuration space. -/
theorem initial_ball (k : ℤ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
    ∀ᶠ β : ℝ in atTop, ∀ {M : Shape}, Wide M → ∀ {C t c : ℝ},
      C₀ ≤ C → t+2*c^2 ≤ 1 → BallPair (Laws.start M β k) β C c t := by
  obtain ⟨r,K,ρ,η,g⟩ := window_exists
  obtain ⟨Z,u,w⟩ := wilson_bound k
  refine ⟨max Z (max 48 (48+detPrice k r K ρ)),le_max_of_le_left u,?_⟩
  filter_upwards [inner_scales η 1 g.pos zero_lt_one] with β e
  intro M width C t c h j
  obtain ⟨m,p,q⟩ := (show Z ≤ C ∧ 48 ≤ C ∧ 48+detPrice k r K ρ ≤ C by
    simpa only [max_le_iff] using h)
  refine ⟨width,Laws.start_regular _ _ _,pure_ball e.1 j p,
    double_ball e.1 j e.2.2.1 g q ?_⟩
  intro U
  exact (w U).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right m (count_pos _).le)) (sq_nonneg _))

end WilsonBall

end
end YMCS.Torus.Vacuum.Forest
