import CloverShellInteriorCriterion
/-! Pay for every output link of the actual heat kernel at a shrinking defect threshold. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}
variable {A : Channel N M} {t : ℝ} {u v : Field N → ℝ}
open Unpaired
variable {q : Mesh 1} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q R₂ : ι → Mesh 1}
variable {m₀ : ℕ+} {B C E K₀ σ D₀ V ρ : ℝ}
open Torus.ObservationGrid (Recipe)
variable {Z₁ Z₂ : ℂ} {j : ℕ} {s : Mesh 1}
variable {A₁ : Channel q.sides M} {A₂ : Channel s.sides M}
variable {T₁ : Field q.sides → ℂ} {T₂ : Field s.sides → ℂ}
variable {d : ℝ} {u₀ : Comparison.Budget}
variable {θ : ℝ} {o : Mesh 1}
variable {H₀ : ℕ} {P₀ : ℝ}
variable {p₀ : Setup l τ 0} {X : Samples n}
open Real
variable {P : ℝ}

open Torus.Vacuum.Slice

lemma pay_noise (ht : 0 < τ) (V P : ℝ) :
    ∀ᶠ F : ℝ in atTop, ∀ M : Shape, Forest.count M ≤ V*F^3 →
      Forest.noiseCost M (F/τ) (radius F) ≤ exp (-(P*log F)) := by
  obtain ⟨D,h,g⟩ := Forest.uniform_noise
  filter_upwards [eventually_ge_atTop τ,eventually_ge_atTop (3*(V*D)),
    eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (2*τ*(P+12)))] with F a b i w M z
  have u := ht.trans_le a
  have j := g _ ((one_le_div ht).mpr a)
  have t := Forest.count_pos M
  have m : 3*Forest.count M * (normal (F/τ/2) / normal (F/τ)) ≤ exp (12*log F) := by
    refine (mul_le_mul_of_nonneg_left j (by positivity : 0 ≤ 3*Forest.count M)).trans ?_
    have y : 3*Forest.count M * D ≤ F^4 := by
      linarith only [mul_le_mul_of_nonneg_right z h.le,
        mul_le_mul_of_nonneg_right b (pow_pos u 3).le]
    refine y.trans ?_
    rw [← exp_log (pow_pos u 4),log_pow,exp_le_exp]
    norm_num
    linarith only [log_nonneg i]
  unfold Forest.noiseCost
  refine (mul_le_mul_of_nonneg_right m (exp_pos _).le).trans ?_
  have r : (P+12)*log F ≤ F/τ/2*radius F := by
    rw [radius,show F/τ/2*(log F^2/F) = log F^2/(2*τ) by field_simp,
      le_div_iff₀ (by positivity : 0 < 2*τ)]
    linarith only [mul_le_mul_of_nonneg_right w (log_nonneg i)]
  rw [← exp_add,exp_le_exp]
  linarith only [r]

end MarkFlow

end YMCS.Marked.Shell
end
