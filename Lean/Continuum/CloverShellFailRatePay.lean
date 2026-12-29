import CloverShellFailRateWeight
/-! Recover the full norm of a marked insertion with an explicit bound. The rejection rate is unchanged. -/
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

lemma Channel.divide (A : Channel N M) (T : Field N → ℂ) (c : ℂ) (V : Field M) :
    A.send (fun U => T U / c) V = A.send T V / c := by
  induction A with
  | stay => rfl
  | @step l M s before cut hs ih =>
    change cut.applyK s (before.send (fun U => T U / c)) V =
      cut.applyK s (before.send T) V / c
    simp only [Cut.applyK,ih,Complex.real_smul,← mul_div_assoc,integral_div]

theorem marked_cost {f : Comparison.Test M} (w : W.positive) (g : W.good)
    (b : Fits A W I false) (h : Integrable T (prior N)) (v : 0 < C)
    (q : ∀ U, ‖T U‖ ≤ ‖W.a U‖ * C) (a : f.rare W I D) :
    eventCost f (A.send T) ≤ Real.exp (-D) * W.reference * C := by
  have t (U) : ‖T U / (C:ℂ)‖ ≤ ‖W.a U‖ := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg v.le]
    exact (div_le_iff₀ v).mpr (q U)
  have d := after_cut w g b (h.div_const (C:ℂ)) t a
  simp only [eventCost,A.divide,norm_div,Complex.norm_real,Real.norm_of_nonneg v.le,
    div_mul_eq_mul_div,integral_div] at d
  exact (div_le_iff₀ v).mp d
end MarkFlow

end YMCS.Marked.Shell
end
