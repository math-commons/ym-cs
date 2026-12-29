import CloverShellFailRateSlope
/-! The zero-depth pressure comparison controls the full positive reference divided by the original signed trace. -/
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

theorem slope_of_equipped (hl : 32 ≤ l.val) (ht : 0 < τ)
    (b : FoldBudget l k p.t p.c (Torus.Vacuum.Slice.rateOut p.s₂) γ D K μ) (a : Equipped p γ D) :
    SignedSlope k (15*p.transport) := by
  obtain ⟨_,_,_,_,_,ready⟩ := a.ready_along hl ht b
  obtain ⟨_,_,s,_,w⟩ := actual_window (by omega) ht b
  intro y h
  obtain ⟨A,t,r⟩ := w.quote s ready (by omega) h
  refine ⟨A,t,?_⟩
  filter_upwards [r,eventually_ge_atTop p.B] with F d u M v
  obtain ⟨x,z⟩ := ready.2.1.upper u 0 M
  have e : x 0 = 0 := by
    obtain ⟨_,book,_,_,_,_,_,g,_⟩ := z
    rw [g,book.offset_eq]
    simp
  have o : Observed p (p.dataAt γ D) M F 0 0 := ⟨x,z.end_point,e.symm⟩
  have j := d v o
  have g := zero_lt_one.trans_le (p.large.trans u)
  have z₀ := source_pos l k M g 0
  have z₁ := Laws.reference_pos (Laws.actual_positive M F k)
  simp only [Combined.Axial.discrepancy,Torus.Vacuum.Slice.Continuation.Combined.Axial.source,inputGrid,Function.iterate_zero_apply,pow_zero,
    mul_one,zero_add] at j z₀
  change 0 < ‖Z M F k‖ at z₀
  rw [Real.log_div z₁.ne' z₀.ne']
  exact j
end MarkFlow

end YMCS.Marked.Shell
end
