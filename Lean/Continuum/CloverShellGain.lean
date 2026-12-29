import CloverShellSpare
/-! Nonperturbative improvement of every centered product by one retained factor, at every integer level. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Forest Torus.Vacuum.Comparison
variable {w : Field N → ℝ} {C D t u z B : ℝ} {L : Period} {x : Site N}
variable {ι : Type*} {l : Filter ι} {r : ι → Mesh 1}
variable {F H : Field N → ℂ} {s α A : ℝ} {m : ℕ}

def allowance (N : Shape) (β : ℝ) (k : ℤ) (B : ℝ) := 2 * ratio N β k * B
def headPrice (N : Shape) (a β : ℝ) (k : ℤ) (B : ℝ) :=
  allowance N β k B * (1 + ratio N β k) / a^3
def otherPrice (N : Shape) (s a β : ℝ) (k : ℤ) (B : ℝ) :=
  (β * (2*s) + allowance N β k B) / a^3

lemma slot_abs (a₀ : 0 < a) (g : 0 ≤ β) (h : PairHeat N β k B) (x : Site N) (p : Label) :
    variationOf β k (fun U => ‖localQ a β k p x U‖) ≤ headPrice N a β k B := by
  have e : variationOf β k (fun U => ‖localQ a β k p x U‖) =
      variationOf β k (fun U => ‖centeredY β k x p U‖) / a^3 := by
    simp only [variationOf,localQ,centeredY,norm_div,norm_pow,Complex.norm_real,
      Real.norm_of_nonneg a₀.le,← mul_div_assoc,integral_div]
    rw [div_right_comm]
  rw [e]
  exact div_le_div_of_nonneg_right (first_abs g h x p) (by positivity)

theorem retained_gain (a₀ : 0 < a) (g : 0 ≤ β) (h : PairHeat N β k B)
    (v : 0 ≤ s) (w : 0 ≤ B) (i : Fin n) (x : Fin n → Site N) (p : Fin n → Label) :
    ‖trim β k s (bundle (fun j => localQ a β k (p j) (x j)))‖ ≤
      headPrice N a β k B * otherPrice N s a β k B ^ (n-1) := by
  have y := ratio_pos g k N
  have z : 0 ≤ otherPrice N s a β k B := by unfold otherPrice allowance; positivity
  refine (spare β k s i (F':=fun j => localQ a β k (p j) (x j))
    (fun j => q_cont _ _ _ _ _) z ?_).trans
    (mul_le_mul_of_nonneg_right (slot_abs a₀ g h _ _) (pow_nonneg z _))
  intro j _ U e
  rw [localQ,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg a₀.le]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add
    (retained_bound g e _ _) (target_heat g h _ _))) (by positivity)

end YMCS.Marked.Shell
end
