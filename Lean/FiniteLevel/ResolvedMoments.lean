import ResolvedDamping
/-!
# Integrability, linearity and decay against the complex observation density
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Resolved

open YMCS.Torus YMCS.Torus.Vacuum MeasureTheory Filter Real
open scoped Topology
variable {N : Shape}

open Polynomial
variable {f : Field N → ℝ} {d : Field N → ℂ} {P Q : ℂ[X]} {C₀ : ℝ}


def read (f : Field N → ℝ) (d : Field N → ℂ) (P : ℂ[X]) :=
  ∫ U, value f P U * d U ∂prior N

lemma integral (h : Continuous f) (i : Integrable d (prior N)) (P : ℂ[X]) :
    Integrable (fun U => value f P U * d U) (prior N) := by
  obtain ⟨U,_,a⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    ((value_cont h P).norm.continuousOn)
  exact i.bdd_mul (value_cont h P).aestronglyMeasurable
    (ae_of_all _ fun V => a (Set.mem_univ V))

lemma add (h : Continuous f) (i : Integrable d (prior N)) (P Q : ℂ[X]) :
    read f d (P+Q) = read f d P + read f d Q := by
  unfold read
  rw [← integral_add (integral h i P) (integral h i Q)]
  simp only [value,eval_add,add_mul]

lemma const (f : Field N → ℝ) (d : Field N → ℂ) (c : ℂ) (P : ℂ[X]) :
    read f d (C c * P) = c * read f d P := by
  unfold read
  rw [← integral_const_mul]
  simp only [value,eval_mul,eval_C,mul_assoc]

theorem decay (h : Continuous f) (j : Nonatomic f) (i : Integrable d (prior N)) (p : P ≠ 0)
    (b : 0 < C₀) (w : ∀ U, ‖value f P U‖^2 < C₀) :
    Tendsto (fun n : ℕ => read f d (damp P C₀ ^ n)) atTop (𝓝 0) := by
  have v := tendsto_integral_of_dominated_convergence (μ:=prior N)
    (F:=fun (n : ℕ) U => value f (damp P C₀ ^ n) U * d U)
    (f:=fun _ => (0:ℂ)) (fun U => ‖d U‖)
    (fun n => (integral h i _).aestronglyMeasurable) i.norm
    (fun n => ae_of_all _ fun U => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (bound b w n U))
    (show ∀ᵐ U ∂prior N, Tendsto (fun n : ℕ => value f (damp P C₀ ^ n) U * d U)
      atTop (𝓝 0) by
        filter_upwards [nonzero j p] with U t
        simpa using (fade b w t).mul_const (d U))
  simpa only [read,integral_zero] using v

#print axioms integral
#print axioms add
#print axioms const
#print axioms decay

end YMCS.Resolved
