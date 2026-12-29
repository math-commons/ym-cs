import CloverShellInteriorPowers
/-! A signed numerator bound with explicit reference normalization and a single terminal coupling. -/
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

def thinRead (p : Setup l τ k) (m₀ : ℕ+) (ρ θ : ℝ) (q : Mesh 1) (T : Field q.sides → ℂ) :=
  if h : ∃ A, Available p m₀ ρ θ q A then
    let F := beta 1 (parentAt l θ q).a
    capture (h.choose.thin F) (radius F) (fun U => density (beta 1 q.a) k U * T U) / num q k
  else 0

def weightedErr (k : ℤ) (q : Mesh 1) (H : Reading) (T : Field q.sides → ℂ) :=
  (expectation (beta 1 q.a) k T - H q T) * num q k / ((initLaw q k).reference : ℂ)

lemma thin_bound (y : ∃ A, Available p m₀ ρ θ q A) (hl : 2 ≤ l.val) (d : 1 ≤ P)
    (b : Light p m₀ P (beta 1 (parentAt l θ q).a) (parentAt l θ q).sides)
    (v : 0 < C) (h : Continuous T₁) (u : ∀ U, ‖T₁ U‖ ≤ C) :
    ‖weightedErr k q (thinRead p m₀ ρ θ) T₁‖ ≤
      5 * (exp (-(P*log (beta 1 (parentAt l θ q).a))) * C) := by
  obtain ⟨J,t⟩ := y.choose_spec.2
  obtain ⟨I,z⟩ := t.linked
  have o := inserted_int (beta 1 q.a) k h
  have a := z.thin_total hl d b o v (fun U => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (u U) (norm_nonneg _))
  have e := Laws.reference_pos z.forward.original.2.1
  simp only [weightedErr,thinRead,dif_pos y,expectation, num, ← sub_div,
    div_mul_cancel₀ _ (show Z q.sides (beta 1 q.a) k ≠ 0 from grid_nz k q),
    norm_div,Complex.norm_real,Real.norm_of_nonneg e.le]
  rw [div_le_iff₀ e]
  exact ((layer_bound _ _ o).trans a).trans_eq (by ring)

end MarkFlow

end YMCS.Marked.Shell
end
