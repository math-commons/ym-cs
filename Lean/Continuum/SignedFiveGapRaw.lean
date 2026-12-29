import SignedFiveStackGaps
/-! The strengthened polynomial estimate retains every empty slice in a single heat trace. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I]
variable {T A B : Mat I} {D : Cut.Frame T} {h : ℝ}

open Torus.Bridge
variable {V : ℕ → Probe → Mat I} {i s d : ℕ}

lemma stack_charge (x : Stack r) (V : ℕ → Probe → Mat I)
    (v : Probe → ℝ) (b : ∀ f, block r 2 f → ‖V r f‖^(2*i) ≤ v f) :
    x.bill (fun f => ‖V r f‖) ^ (2*i) ≤ x.bill v := by
  induction x with
  | mark f h => exact b f h
  | blank => simp [Stack.bill]
  | glue x y p q =>
    rw [Stack.bill,Stack.bill,mul_pow]
    exact mul_le_mul p q (pow_nonneg (y.nonneg (fun _ => norm_nonneg _)) _)
      ((pow_nonneg (x.nonneg (fun _ => norm_nonneg _)) _).trans p)

theorem raw_gaps (p : 0 ≤ β) (l j a b : ℕ) (h : 0 < i)
    (x : Stack r) (u : 0 < d) (e : s = x.steps+1+d) :
    ‖rawZ β l j (dim s a b) x.probeAt‖^(2*i) ≤
      x.bill (fun f => ‖rawZ β l j (dim (span r i) a b) (expand r 2 i f)‖) *
        Chart.signedSum β l j (dim (x.gaps+d) a b)^(2*i) := by
  obtain ⟨H,V,q,z,y⟩ := joint_exists p l j a b
  have t (m : ℕ) (w : 0 < m) : (H.T^m).trace.re = Chart.signedSum β l j (dim m a b) := by
    rw [z m w,Complex.ofReal_re]
  haveI : Nonempty H.J := heat_nonempty H (by
    have v := t 1 one_pos
    rw [pow_one] at v
    rw [v]
    exact signed_pos p _ _ _)
  have g := stack_gaps q H.positive x d
  have m := (y _ _ x.inside).1 s (by omega)
  rw [show s-(x.steps+1)=d by omega] at m
  rw [m,t _ (by omega)] at g
  refine (pow_le_pow_left₀ (norm_nonneg _) g (2*i)).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right (stack_charge x V _ ?_) (pow_nonneg (signed_pos p _ _ _).le _)
  intro f w
  refine (sewn_op _ _).trans ?_
  rw [(y r f w).2 i h]
  exact Complex.re_le_norm _

end YMCS.Marked.Shell.LocalPhase
end
