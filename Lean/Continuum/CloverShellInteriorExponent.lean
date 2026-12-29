import CloverShellInteriorLog
/-! After paying for the three face directions and the entire polynomial volume, retain any prescribed power. -/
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

lemma pay_volume (b : 1 ≤ B) (x : 3*V ≤ B) (y : Forest.count M ≤ V*B^3) :
    3 * Forest.count M * exp (-((P+12)*log B)) ≤ exp (-(P*log B)) := by
  have v : 0 < B := zero_lt_one.trans_le b
  have e : 3 * Forest.count M ≤ exp (12*log B) := by
    have z : 3 * Forest.count M ≤ B^4 := by
      linarith only [y,mul_le_mul_of_nonneg_right x (pow_pos v 3).le]
    refine z.trans ?_
    rw [← exp_log (pow_pos v 4),log_pow,exp_le_exp]
    norm_num
    linarith only [log_nonneg b]
  refine (mul_le_mul_of_nonneg_right e (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

lemma pay_slope (A : ℝ) (d : 0 < P) (u : 0 < ρ) :
    ∀ᶠ B : ℝ in atTop, 0 < (P+12)*log B/B ∧ (P+12)*log B/B ≤ ρ ∧
      A + 11*log B ≤ (P+12)*log B/B * B := by
  have dp : 0 < P+12 := by positivity
  have k := isLittleO_log_id_atTop.def (div_pos u dp)
  filter_upwards [k,eventually_gt_atTop 1,tendsto_log_atTop.eventually
    (eventually_ge_atTop A)] with B g b y
  have h := zero_lt_one.trans b
  have i := log_pos b
  simp only [id,Real.norm_eq_abs,abs_of_pos h,abs_of_pos i] at g
  rw [div_mul_cancel₀ _ h.ne']
  refine ⟨by positivity,(div_le_iff₀ h).mpr ?_,by nlinarith only [y,i,mul_pos d i]⟩
  rw [div_mul_eq_mul_div] at g
  linarith only [(le_div_iff₀ dp).mp g]

end MarkFlow

end YMCS.Marked.Shell
end
