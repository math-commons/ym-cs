import LevelEvenCandidates
/-!
# The exact probability transitions from the fine input to an observation stop
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}

open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step
open YMCS.Marked.FiniteLevel.Depth
variable {l : ℕ+} {B : Schedule} {s : Shape3} {N : Shape} {F : ℝ}
open MeasureTheory SiteCut.Positive
variable {M : Shape} {n : ℕ} {β y : ℝ} {S : Set (Field N)}


inductive Channel (l : ℕ+) :
    ∀ (_ : ℕ) (_ : ℝ) (M N : Shape), (Laws N → Laws M) → Prop
  | nil (F : ℝ) (M : Shape) : Channel l 0 F M M id
  | step {n : ℕ} {F : ℝ} {M N : Shape} {Q : Laws N → Laws (Cells.fine l M)}
      (h : Channel l n (l.val*F) (Cells.fine l M) N Q) :
      Channel l (n+1) F M N (fun I =>
        (Q I).out (Cut.whole l M) (show 0 ≤ max (F/1) 0 from le_max_right _ _))

theorem channel_grid (l : ℕ+) (n : ℕ) (F : ℝ) (M : Shape) :
    ∃ Q, Channel l n F M (Thermal.grid l M n) Q := by
  induction n generalizing F M with
  | zero => exact ⟨_,.nil F M⟩
  | succ n ih =>
    rw [← shift_grid]
    obtain ⟨Q,h⟩ := ih (l.val*F) (Cells.fine l M)
    exact ⟨_,.step h⟩

variable {Q : Laws N → Laws M} (h : Channel l n F M N Q)
include h

theorem Channel.run (k : ℤ) :
    Q (Laws.start N ((l.val:ℝ)^n*F) k) = observed l 1 k n F M := by
  induction h with
  | nil => rw [pow_zero,one_mul,observed]; rfl
  | step _ ih => simp only [pow_succ,mul_assoc,ih,observed]

theorem Channel.shrinks (I J : Laws N) :
    ‖asDensity (Q I) - asDensity (Q J)‖ ≤ ‖asDensity I - asDensity J‖ := by
  induction h with
  | nil => exact le_rfl
  | @step t x T W P _ ih =>
    have z := apply_ratio (show 0 ≤ max (x/1) 0 from le_max_right _ _) 1 1 (P I) (P J)
    simp only [one_smul] at z
    exact z.trans (ih I J)

#print axioms channel_grid
#print axioms Channel.run
#print axioms Channel.shrinks

end YMCS.Level
