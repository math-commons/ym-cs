import ParityDiffInverse
/-!
# Changing from the mesh scale to the distance from the zero mode
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace YMCS.Curvature.Block.Wilson.Differences
variable {ι : Type} {T : ι → ℝ} {f g : ι → ℕ → ℝ} {d : ℕ}

variable {N R : ι → ℝ}

lemma Control.rescale (a : Control N d f) (h : ∀ i, T i = R i * N i)
    (b : Bounded (fun i _ => R i)) : Control T d f := by
  induction d generalizing f with
  | zero => exact a
  | succ d ih =>
    refine ⟨a.bound,?_⟩
    have e : step T f = fun i n => R i * step N f i n := by
      funext i n
      rw [step,step,h,mul_assoc]
    rw [e]
    exact (Control.fixed b).mul (ih a.2)

theorem Control.normalize (a : Control N d f) (h : ∀ i, T i = R i * N i)
    (b : Bounded (fun i _ => R i)) (z : ∀ i, R i ≠ 0)
    (v : Bounded (fun i n => f i n / R i)) :
    Control T d (fun i n => f i n / R i) := by
  cases d with
  | zero => exact v
  | succ d =>
    refine ⟨v,?_⟩
    have e : step T (fun i n => f i n / R i) = step N f := by
      funext i n
      rw [step,step,h]
      field_simp [z]
    rw [e]
    exact Control.rescale (d:=d) a.2 h b

def third (a : ℕ → ℝ) := a 3 - 3 * a 2 + 3 * a 1 - a 0

theorem Control.third_bound (a : Control T 3 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, |T i ^ 3 * third (f i)| ≤ C := by
  obtain ⟨C,h,k⟩ := a.2.2.2 0
  refine ⟨C,h,fun i => ?_⟩
  have e : T i ^ 3 * third (f i) = step T (step T (step T f)) i 0 := by
    simp [step,third]
    ring
  rw [e]
  exact k i

lemma Control.sq (a : Control T d f) : Control T d (fun i n => f i n ^ 2) := by
  simpa only [pow_two] using a.mul a

lemma Control.div_const (a : Control T d f) (c : ℝ) :
    Control T d (fun i n => f i n / c) := by
  simpa only [div_eq_mul_inv] using a.mul (Control.const c⁻¹)

#print axioms Control.rescale
#print axioms Control.normalize
#print axioms Control.third_bound
end YMCS.Curvature.Block.Wilson.Differences
end
