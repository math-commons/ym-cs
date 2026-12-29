import CloverShellBlockGridSelected
/-! The elementary microscopic factor costs at most sixteen times the inverse spacing before normalization and subtraction. -/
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

lemma blade_bound (u : Corners → SU) : plaquettes u ≤ 2 := by
  have b := sum_le_sum (s:=univ) (fun i _ => (loss_range (u i)).2)
  simp only [sum_const,card_univ,Corners,Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul] at b
  unfold plaquettes
  norm_num at b
  linarith

lemma bare_bound (q : Mesh 1) (U : Field q.sides) (p : Label) (x : Site q.sides) :
    q.a * ‖Y (beta 1 q.a) U x p‖ ≤ 16 := by
  rw [component_eq,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg
    (beta_pos q).le,Real.norm_eq_abs,← mul_assoc]
  have v : q.a * beta 1 q.a = 4 := by
    unfold beta
    have := q.pos
    field_simp
  rw [v]
  have r := (average_le (blades U x p.1.1) (blades U x p.1.2)).trans
    (add_le_add (blade_bound _) (blade_bound _))
  linarith

lemma slot_bound {c : ℂ} (b : q.a * ‖c‖ ≤ 1) (p : Label) (x : Site q.sides)
    (U : Field q.sides) :
    q.a^4 * ‖(Y (beta 1 q.a) U x p - c) / (q.a:ℂ)^3‖ ≤ 17 := by
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg q.pos.le,
    pow_succ, mul_comm (q.a^3),mul_assoc,mul_div_cancel₀ _ (pow_pos q.pos _).ne']
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) q.pos.le).trans ?_
  rw [mul_add]
  linarith [bare_bound q U p x]
end MarkFlow

end YMCS.Marked.Shell
end
