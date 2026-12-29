import CloverShellAcceptedSizes
/-! The complete sum of charged and uncharged events for an insertion with a pointwise polynomial bound is small in the positive normalization. -/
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

def referencePrice (p : Setup l τ k) (q : Mesh 1) (A : Channel q.sides M)
    (T : Field q.sides → ℂ) :=
  layerPrice A p.r₀ (beta 1 q.a) k T / (initLaw q k).reference

lemma Imposed.power {o : Mesh 1}
    (g : Imposed p ρ F q A₁) (v : 0 < K) (h : Continuous T₁)
    (d : ∀ U, q.a^j * ‖T₁ U‖ ≤ K)
    (x : Real.exp (-(Forest.rejectionRate l ρ * F)) ≤ o.a * q.a^j) :
    referencePrice p q A₁ T₁ ≤ 2 * K * o.a := by
  have t := pow_pos q.pos j
  have w : 0 < (initLaw q k).reference := Laws.reference_pos (Laws.actual_positive ..)
  have b := g _ (div_pos v t) T₁ h (fun U => (le_div_iff₀ t).mpr (by rw [mul_comm];exact d U))
  rw [referencePrice,div_le_iff₀ w]
  refine b.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right x w.le) (div_pos v t).le) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  field_simp

def Low (p : Setup l τ k) (n : ℕ) (o q s : Mesh 1) (A : Channel s.sides M) :=
  referencePrice p s A (fun U => diagonalMark k s U - firstReal k q) ≤ 36*o.a ∧
  ∀ (P : Fin n → Label) (x : Fin n → Site q.sides)
    (y : Fin n → Site s.sides) (t : Fin n → Axis → ℤ),
    referencePrice p s A (fun U => productMark k s P y U - localRead k P ⟨q,x,t⟩) ≤
      2*(17^n+1)*o.a

end MarkFlow

end YMCS.Marked.Shell
end
