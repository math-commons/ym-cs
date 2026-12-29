import CloverShellBlockGridMicro
/-! Uniform polynomial growth for the actual reference subtraction and every locally centered product, at all sites. -/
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

theorem global_marks (k : ℤ) (h : L ∈ sizes) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L,
      (∀ U, q.a^4 * ‖diagonalMark k q U‖ ≤ 17) ∧
      ∀ (n : ℕ) (P : Fin n → Label) (x : Fin n → Site q.sides) (U : Field q.sides),
        q.a^(4*n) * ‖productMark k q P x U‖ ≤ 17^n := by
  obtain ⟨B,D,t⟩ := both_bands k h
  have g (b : ℝ) : ∀ᶠ q : Mesh 1 in approach thermalNode L, q.a * b ≤ 1 := by
    have a := (spacing L).mul_const b
    rw [zero_mul] at a
    exact (a.eventually (gt_mem_nhds zero_lt_one)).mono fun _ u => u.le
  filter_upwards [t,g (amplitude B),g (amplitude D)] with q v u w
  constructor
  · exact fun U => slot_bound
      ((mul_le_mul_of_nonneg_left (mean_bound (beta_pos q).le v.2 (diag 0) 0) q.pos.le).trans w)
      _ _ U
  intro n P x U
  have b (j : Fin n) : q.a^4 * ‖localQ q.a (beta 1 q.a) k (P j) (x j) U‖ ≤ 17 :=
    slot_bound ((mul_le_mul_of_nonneg_left (mean_bound (beta_pos q).le v.1 (P j) (x j))
      q.pos.le).trans u) _ _ U
  have z := prod_le_prod (s:=univ) (fun j _ => mul_nonneg (pow_nonneg q.pos.le 4)
    (norm_nonneg _)) (fun j _ => b j)
  simpa only [productMark,norm_prod,prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fin,pow_mul] using z
end MarkFlow

end YMCS.Marked.Shell
end
