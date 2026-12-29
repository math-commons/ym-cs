import LevelAlign
import LoopStepThermalCompatibility
/-!
# The observed law at any cut has exactly the trace used by the five physical boxes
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


def betaAt (B : Schedule) (j : ℕ) := beta 1 (B.spacing j)
def site (B : Schedule) (s : Shape3) (j : ℕ) := (B.mesh j s).sides

theorem shift_grid (l : ℕ+) (N : Shape) (j : ℕ) :
    Thermal.grid l (Cells.fine l N) j = Thermal.grid l N (j+1) := by
  induction j with
  | zero => rfl
  | succ j h => exact congrArg (Cells.fine l) h

theorem trace (l : ℕ+) (N : Shape) (F : ℝ) (k : ℤ) (j : ℕ) :
    (observed l 1 k j F N).trace =
      Z (Thermal.grid l N j) ((l.val:ℝ)^j * F) k := by
  induction j generalizing N F with
  | zero =>
    rw [pow_zero,one_mul]
    rfl
  | succ j ih =>
    have g (I : Laws (Cells.fine l N)) (s : ℝ) (h : 0 ≤ s) :
        (I.out (Cut.whole l N) h).trace = I.trace := Cut.exact h I.ia
    rw [observed,g,ih,shift_grid,pow_succ,mul_assoc]

theorem fine_site (e : B.ell = l.val) (s : Shape3) (j : ℕ) :
    Cells.fine l (site B s j) = site B s (j+1) := by
  funext i
  apply Subtype.ext
  change l.val * ((site B s j) i).val = _
  fin_cases i <;>
    simp [site,Schedule.mesh,Schedule.side,Schedule.count,e,pow_succ] <;> ring

theorem fine_beta (e : B.ell = l.val) (j : ℕ) :
    l.val * betaAt B j = betaAt B (j+1) := by
  unfold betaAt beta Schedule.spacing Schedule.count
  simp only [Nat.cast_mul,Nat.cast_pow,e,pow_succ,mul_one,div_div_eq_mul_div]
  ring

theorem site_grid (e : B.ell = l.val) (s : Shape3) (j n : ℕ) :
    Thermal.grid l (site B s j) n = site B s (n+j) := by
  induction n with
  | zero => rw [Thermal.grid,zero_add]
  | succ n h => rw [Thermal.grid,h,fine_site e,show n.succ+j=n+j+1 by omega]

theorem beta_grid (e : B.ell = l.val) (j n : ℕ) :
    (l.val:ℝ)^n * betaAt B j = betaAt B (n+j) := by
  induction n with
  | zero => rw [pow_zero,one_mul,zero_add]
  | succ n h => rw [pow_succ',mul_assoc,h,fine_beta e,show n.succ+j=n+j+1 by omega]

theorem shared (e : B.ell = l.val) (s : Shape3) (j n k : ℕ) :
    (observed l 1 k n (betaAt B j) (site B s j)).trace = genuine B k (n+j) s := by
  rw [trace,site_grid e,beta_grid e]
  rfl

#print axioms shift_grid
#print axioms trace
#print axioms fine_site
#print axioms fine_beta
#print axioms site_grid
#print axioms beta_grid
#print axioms shared

end YMCS.Level
