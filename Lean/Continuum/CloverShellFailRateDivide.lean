import CloverShellFailRateMargin
/-! The signed partition function pays for the prefix without any lower bound on a conditional partition function. -/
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

def front {q : Mesh 1} (k : ℤ) (j : ℕ) (A : Channel q.sides M) (T : Field q.sides → ℂ) :=
  A.earlyCost j (fun U => density (beta 1 q.a) k U * T U) / ‖Z q.sides (beta 1 q.a) k‖

lemma Eligible.paid {A : Channel q.sides M} {T : Field q.sides → ℂ}
    (b : Eligible p m₀ ρ n F q J A) (r : Regime p m₀ ρ)
    (h : Continuous T) (v : 0 < C) (d : ∀ U, ‖T U‖ ≤ C) (j : ℕ) :
    front (q:=q) k j A T ≤ j * Real.exp (logPrice q k - earlyRate l ρ j * beta 1 q.a) * C := by
  obtain ⟨I,a⟩ := b.linked
  have z := norm_pos_iff.mpr (grid_nz k q)
  have w := Laws.reference_pos a.forward.original.2.1
  have e := a.initial r j b.temp b.suitable (inserted_int _ _ h) v (fun U => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (d U) (norm_nonneg _))
  rw [front,div_le_iff₀ z,logPrice,sub_eq_add_neg,Real.exp_add,Real.exp_log (div_pos w z)]
  refine e.trans ((mul_le_mul_of_nonneg_right
    (show ((min n j : ℕ):ℝ) ≤ j by exact_mod_cast min_le_right n j)
    (mul_pos (mul_pos (Real.exp_pos _) w) v).le).trans_eq ?_)
  field_simp

end MarkFlow

end YMCS.Marked.Shell
end
