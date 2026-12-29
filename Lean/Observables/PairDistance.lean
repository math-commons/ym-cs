import PairGram

/-!
# Distance to a proposed transfer value as a polynomial in the signed reads
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate NNReal
namespace YMCS.Marked.InfiniteBox.SpectralPair

open Doubling
variable {K M : Table} {i j a b p q n l r : ℕ} {c C B μ : ℝ}
variable {ι : Type} [Fintype ι] {u : ι → ℝ} {h k : ι → ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A : CommonTime.Flow E} {φ : StateWord → E} {s t : ℝ≥0} {x y : E}

variable {a₀ δ : ℝ}

def deviation (A : CommonTime.Flow E) (t : ℝ≥0) (a : ℝ) (x : E) :=
  A.T t x - (a:ℂ) • x

lemma distance_formula (A : CommonTime.Flow E) (t : ℝ≥0) (a : ℝ) (x : E) :
    ‖deviation A t a x‖^2 = form A (t+t) x - 2*a*form A t x + a^2*‖x‖^2 := by
  have u := A.symm t x x
  rw [← gram_self (fun _ => deviation A t a x) 0]
  unfold Doubling.gram deviation form
  rw [A.law,← A.symm]
  simp only [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,u,Complex.sub_re,Complex.mul_re,Complex.ofReal_im,
    Complex.ofReal_re,zero_mul,sub_zero]
  rw [show (⟪x,x⟫_ℂ).re = ‖x‖^2 from gram_self (fun _ => x) 0]
  ring

def Away (A : CommonTime.Flow E) (s : ℝ≥0) (a δ : ℝ) :=
  ∀ x : E, δ^2 * ‖x‖^2 ≤ ‖deviation A s a x‖^2

def Approx (A : CommonTime.Flow E) (s : ℝ≥0) (a : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ x : E, ‖x‖ = 1 ∧ ‖deviation A s a x‖ < ε

lemma no_away (w : Approx A s a₀) (h : 0 < δ) : ¬ Away A s a₀ δ := by
  obtain ⟨x,v,p⟩ := w δ h
  intro e
  have b := e x
  rw [v,one_pow,mul_one] at b
  exact p.not_ge (le_of_sq_le_sq b (norm_nonneg _))

lemma no_approx (w : ¬ Approx A s a₀) : ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ Away A s a₀ δ := by
  unfold Approx at w
  push Not at w
  obtain ⟨ε,i,h⟩ := w
  refine ⟨min ε 1,by positivity,min_le_right _ _,fun x => ?_⟩
  by_cases p : x = 0
  · simp [p]
  have y := norm_pos_iff.mpr p
  let c : ℂ := (‖x‖:ℂ)⁻¹
  have j : ‖c‖ = ‖x‖⁻¹ := by simp [c]
  have b : ‖c • x‖ = 1 := by rw [norm_smul,j,inv_mul_cancel₀ y.ne']
  have e : deviation A s a₀ (c • x) = c • deviation A s a₀ x := by
    rw [deviation,deviation,map_smul,smul_comm (a₀:ℂ),smul_sub]
  have f := h _ b
  rw [e,norm_smul,j,le_inv_mul_iff₀ y,mul_comm] at f
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_right (min_le_left _ _) y.le).trans f) 2

#print axioms distance_formula
#print axioms no_away
#print axioms no_approx

end YMCS.Marked.InfiniteBox.SpectralPair
