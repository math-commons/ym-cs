import LateralPrice

/-!
# Apply length comparison directly to any complex link function on a finite strip
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart
open LengthChange (rect count Port)
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → WilsonSlice.Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

variable {u v w c i : ℕ} {d e : Axis} {f g : Input → ℂ}
open Sewing (Encodes)



open Real Cyclic
open Torus.Vacuum Torus.Vacuum.Comparison
variable {P : Rigid.Order} {o : Axis} {L K : Axis → ℕ}
variable {R U : Axis → ℕ}

open Five.Exterior.Counts (Thermodynamic)
variable {μ H B : ℝ} {x y z : ℕ}

def signed (β : ℝ) (l : ℕ) (N : Shape) (f : Input → ℂ) :=
  expectation β l (f ∘ input (N:=N))

def portAt (a b r : ℕ) (f : Input → ℂ) : Port a b r → ℂ :=
  f ∘ tape (dim 1 a b)

lemma Local.widen (h : Local r d f) (b : r ≤ s) : Local s d f := by
  intro U V e
  exact h U V fun x i u v => e x i (u.trans b) (fun w => (v w).trans_le b)

lemma port_mean (h : Local r 2 f) (β : ℝ) (l a b s : ℕ) :
    LengthChange.avg (count a b r s) β l (portAt a b r f) = signed β l (rect a b r s) f := by
  refine congrArg (expectation β (l:ℤ)) ?_
  funext U
  unfold LengthChange.front
  rw [match_left]
  exact initial (count a b r s) h (by omega) U

lemma port_square (h : Local r 2 f) (β : ℝ) (l a b : ℕ) :
    LengthChange.square (count a b r r) β l (portAt a b r f) =
      (expectation β l (Clover.twice 2 (f ∘ input) (N:=rect a b r r))).re := by
  let e := count a b r r
  rw [← both_eq e (by omega) h]
  refine congrArg Complex.re (congrArg (expectation β (l:ℤ)) ?_)
  funext U
  unfold early late
  rw [match_left,match_right]
  have t := final_tape e h (by omega) U
  rw [show r+1+r-r=r+1 by omega] at t
  exact congrArg₂ (· * ·) (initial e h (by omega) U) (congrArg conj t)

theorem port_change (h : Local r 2 f) (w : Continuous f) (v : 0 ≤ β) (l a b s : ℕ) :
    ‖signed β l (rect a b r s) f - signed β l (rect a b r r) f‖^2 ≤
      ‖expectation β l (Clover.twice 2 (f ∘ input) (N:=rect a b r r))‖ *
        |LengthChange.price β l a b r s| := by
  have g := LengthChange.change_bound v l a b r s (portAt a b r f)
    (w.comp (tape_cont _))
  rw [port_mean h,port_mean h,port_square h] at g
  exact g.trans ((le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (abs_nonneg _)))

#print axioms Local.widen
#print axioms port_mean
#print axioms port_square
#print axioms port_change

end YMCS.Marked.Corner
