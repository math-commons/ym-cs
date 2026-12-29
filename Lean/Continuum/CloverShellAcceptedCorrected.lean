import CloverShellAcceptedSum
/-! Bound the residual by an exponential independent of the marked observable. -/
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
variable {Y : Field N → ℂ} {f : Comparison.Test N}

def repair (p : Setup l τ k) (ρ F : ℝ) (W : Laws N) (A : Channel N M)
    (T : Field N → ℂ) :=
  A.corrections (Forest.rejectionRate l ρ) W T F +
    signedExcess (Forest.exterior M p.r₀) (terminalFactor l ρ F) (A.send W.a) (A.send T)

def restored (p : Setup l τ k) (ρ F : ℝ) (W : Laws N) (A : Channel N M)
    (T : Field N → ℂ) := capture A p.r₀ T + repair p ρ F W A T

lemma repair_size (p : Setup l τ k) (ρ F : ℝ) (W : Laws N) (A : Channel N M)
    (T : Field N → ℂ) : ‖repair p ρ F W A T‖ ≤ remnant p ρ F W A T :=
  (norm_add_le ..).trans (add_le_add (A.norm_corrections W _ _ _)
    (signedExcess_bound _ (Real.exp_pos _).le _ _))

theorem Guarded.restored_gap (a : Guarded p ρ F W J A) (e : A.send W.a = J.a)
    (y : Measurable W.a) (h : Integrable T (prior N)) (v : Measurable T) :
    ‖(∫ U, T U ∂prior N) - restored p ρ F W A T‖ ≤ stopLoss l ρ F * ‖W.trace‖ := by
  have u : eventCost (Forest.exterior M p.r₀) (A.send W.a) ≤ allowance l ρ F * ‖W.trace‖ := by
    rw [e]
    exact a.last
  have b := mul_le_mul_of_nonneg_left u
    (show 0 ≤ terminalFactor l ρ F from (Real.exp_pos _).le)
  rw [← mul_assoc,combine_prices] at b
  have zz : (∫ U, T U ∂prior N) - capture A p.r₀ T =
      A.signedLoss T + signedEvent (Forest.exterior M p.r₀) (A.send T) := by
    rw [← A.signed_identity h,← signed_last p.r₀ (A.send_int h),sub_add_sub_cancel]
    rfl
  rw [restored,← sub_sub,zz,repair,add_sub_add_comm,stopLoss,add_mul]
  exact (norm_add_le ..).trans (add_le_add ((A.correction_gap W _ _ y h v).trans a.layers)
    ((signedEvent_gap _ (show 0 ≤ terminalFactor l ρ F from (Real.exp_pos _).le)
      (A.send_int W.ia) (A.meas y) (A.send_int h) (A.meas v)).trans b))

end MarkFlow

end YMCS.Marked.Shell
end
