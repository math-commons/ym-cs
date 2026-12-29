import CloverShellInteriorSelect
/-! The actual restricted numerator equals a free-link recursion in an arbitrarily small chart. Values assigned outside the input chart are immaterial. -/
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
variable {rule : Protection}
open Torus.Vacuum.Slice

def chartCapture (l : ℕ+) (t F : ℝ) (A : Channel N M) (Y : Field N → ℂ) :=
  ∫ V in Laws.flatSet M (radius F), A.freeSend Y F (representative (Forest.slack l t F) V)
    ∂prior M

theorem Route.chart_capture {Y : Field N → ℂ} (z : Route p n F W I J A) (hl : 32 ≤ l.val)
    (b : Entrance l t F M) (h : Admitted T) (c : ∀ U, Small t U → T U = Y U) :
    capture (A.protectedBy core F) (radius F) T = chartCapture l t F A Y := by
  obtain ⟨j,k⟩ := core_section A h F
  refine setIntegral_congr_fun (Laws.visible _ _) ?_
  intro V v
  exact (representative_inv j (Forest.slack l t F) V).symm.trans
    ((congrFun k.symm _).trans (z.local_free hl b.1 b.2.1 (b.2.2 V v) c))

def invariantTest (T : Field N → ℂ) :=
  Continuous T ∧ ∀ g U, T (rotate g U) = T U

lemma invariantTest.insert (h : invariantTest T) (β : ℝ) (k : ℤ) :
    Admitted (fun U => density β k U * T U) := by
  exact ⟨((density_continuous _ _).mul h.1).measurable,inserted_int _ _ h.1,
    fun g U => by rw [density_rotated,h.2]⟩

lemma invariant_one (N : Shape) : invariantTest (fun _ : Field N => 1) :=
  ⟨continuous_const,fun _ _ => rfl⟩

end MarkFlow

end YMCS.Marked.Shell
end
