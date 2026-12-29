import EnergyIntegrals
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
variable {M : Shape}

open Colour
open scoped ENNReal


open Real Comparison
variable {F : Field M → ℝ} {B r C c d u D t : ℝ}

def slope (C d D : ℝ) := 2*C+48*d+4*D
def treePrice (M : Shape) (B C d D : ℝ) := slope C d D * count M + 9/2*log B

lemma unmatched (M : Shape) (p : 0 ≤ D) (b : B = u^2) :
    roofLog M C D u ≤ floorLog M C d D u + treePrice M B C d D := by
  unfold roofLog floorLog treePrice slope
  rw [b,log_pow,show (Fintype.card (Node M):ℝ) = count M - 1 by linarith only [count_node M]]
  push_cast
  linarith only [p]

theorem Envelope.relative (v : Wide M) (a : Prices c D) (e : Envelope F B r C (t+2*c^2) d)
    (s : 0 ≤ d) (h : 1 ≤ B) (j : 16 ≤ r*B)
    (p : ∀ U, 0 ≤ F U) (m : Integrable F (prior M))
    (g : ∀ k U, F (rotate k U) = F U) {z : ℝ} (u : (∫ U, F U ∂prior M) ≤ z) (y : 0 < z) :
    Integrable (fun U => F U / z * exp (energyWeight t B U)) (prior M) ∧
    (∫ U, F U / z * exp (energyWeight t B U) ∂prior M) ≤ exp (treePrice M B C d D) := by
  have b : B = (√B)^2 := (sq_sqrt (zero_le_one.trans h)).symm
  have o : 1 ≤ √B := one_le_sqrt.mpr h
  have l := (e.lower v a s o b j p m g).trans u
  have f := e.upper v a o b p m
  have k := unmatched (C := C) (d := d) M a.price b
  have w : (∫ U, tilted F t B U ∂prior M) ≤ exp (treePrice M B C d D)*z := by
    refine f.2.trans ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr k) (p 1)).trans ?_)
    rw [exp_add,← mul_assoc,mul_comm _ z]
    exact mul_le_mul_of_nonneg_right l (exp_pos _).le
  simp_rw [div_mul_eq_mul_div,← show ∀ U, tilted F t B U = F U * exp (energyWeight t B U)
    from fun _ => rfl]
  rw [integral_div,div_le_iff₀ y]
  exact ⟨f.1.div_const _,w⟩

end
end YMCS.Torus.Vacuum.Forest
