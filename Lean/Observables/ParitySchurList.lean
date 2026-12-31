import ParitySchurPath
/-!
# Ordered Gaussian increments on the actual history

Every prefix can be completed by an arbitrary compatible Gaussian
route. Prepending the recorded steps gives equality of the ordered
lists, including the terminal contribution.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route
namespace SchurPath
variable {f : ℕ → Frame r X z} {n : ℕ} (a : SchurPath f n)

variable (u : (f 0).Response)

def carried : ∀ j, (f j).Response
  | 0 => u
  | j+1 => if b : j < n+1 then (carried j).advance (a.step ⟨j,b⟩).K
    else ResponseState.start (.const 0) (.const 0) (.const 0)

lemma carried_next (i : Fin (n+1)) :
    a.carried u (i.val+1) = (a.carried u i).advance (a.step i).K := by
  rw [carried,dif_pos i.isLt]

def value (i : Fin (n+1)) := (a.carried u i).increment (a.step i).K

def entries : ℕ → List ℝ
  | 0 => []
  | j+1 => if b : j < n+1 then entries j ++ [a.value u ⟨j,b⟩] else []

theorem prepend_one (i : Fin (n+1))
    (R : (f (i.val+1)).Noise (a.cov (i.val+1))) :
    ∃ Q : (f i).Noise (a.cov i),
      Q.ledger (a.carried u i) =
        (a.value u i :: (R.ledger (a.carried u (i.val+1))).1,
          (R.ledger (a.carried u (i.val+1))).2) := by
  rw [carried_next]
  have w := a.advance_cov i
  generalize a.cov (i.val+1) = C at R w
  subst C
  exact ⟨_,(a.step i).ledger _ (a.solved i) R _⟩

theorem complete_prefix (j : ℕ) (hj : j ≤ n+1) (R : (f j).Noise (a.cov j)) :
    ∃ Q : (f 0).Noise (Schur.wilson _),
      Q.ledger u = (a.entries u j ++ (R.ledger (a.carried u j)).1,
        (R.ledger (a.carried u j)).2) := by
  induction j with
  | zero => exact ⟨R,by simp [entries,carried]; rfl⟩
  | succ j ih =>
    obtain ⟨P,p⟩ := a.prepend_one u ⟨j,hj⟩ R
    obtain ⟨Q,q⟩ := ih (by omega) P
    refine ⟨Q,?_⟩
    rw [q,p,entries,dif_pos (show j < n+1 from hj)]
    simp

theorem entries_all : a.entries u (n+1) = List.ofFn (a.value u) := by
  have h (j : ℕ) (hj : j ≤ n+1) :
      a.entries u j = List.ofFn (fun i : Fin j => a.value u (Fin.castLE hj i)) := by
    induction j with
    | zero => simp [entries]
    | succ j ih =>
      rw [entries,dif_pos (show j < n+1 from hj),ih (by omega),List.ofFn_succ',List.concat_eq_append]
      rfl
  exact h _ le_rfl

def boundary := (a.carried u (n+1)).response a.terminal.realLaw

theorem ordered :
    ∃ Q : (f 0).Noise (Schur.wilson _), Q.ledger u = (List.ofFn (a.value u),a.boundary u) := by
  obtain ⟨Q,h⟩ := a.complete_prefix u _ le_rfl a.terminal
  rw [entries_all] at h
  exact ⟨Q,by simpa only [boundary,terminal,YMCS.Curvature.Block.Route.ledger,List.append_nil] using h⟩

#print axioms carried_next
#print axioms complete_prefix
#print axioms ordered
end SchurPath
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
