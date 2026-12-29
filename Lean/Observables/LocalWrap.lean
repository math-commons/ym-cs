import LocalPort

/-!
# Translate an adjoint pair across the periodic seam into one fixed cube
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

open Clover (endRow endView end_cont mirrorField twice)
variable {X : Chart.Index}

def offsetRow (r : ℕ) (d : Axis) (x : Chart.Index) (k : Axis) :=
  if k=d then x k + (r+1) else x k

def offsetView (r : ℕ) (d : Axis) (U : Input) : Input :=
  fun a => U (offsetRow r d a.1,a.2)

def together (r : ℕ) (d : Axis) (f : Input → ℂ) (U : Input) :=
  f (offsetView r d U) * conj (f (endView r r d U))

def jump (N : Shape) (r : ℕ) (d : Axis) : Site N :=
  fun k => if k=d then ((r+1:ℕ):ZMod (N k).val) else 0

lemma offset_cont (r : ℕ) (d : Axis) : Continuous (offsetView r d) :=
  continuous_pi fun _ => continuous_apply _

lemma together_cont (u : Continuous f) (r : ℕ) (d : Axis) :
    Continuous (together r d f) :=
  (u.comp (offset_cont ..)).mul (Complex.continuous_conj.comp (u.comp (end_cont ..)))

lemma together_local (u : ∀ k, Local r k f) (d k : Axis) :
    Local (2*(r+1)) k (together r d f) := by
  intro U V a
  refine congrArg₂ (· * ·) (u k _ _ ?_) (congrArg conj (u k _ _ ?_))
  · intro x i p q
    apply a (offsetRow r d x) i
    · unfold offsetRow;split <;> omega
    intro
    unfold offsetRow;split <;> omega
  intro x i p q
  have b : endRow r r d x i k < 2*(r+1) := by unfold endRow;split <;> omega
  simp only [endView,a _ _ b.le (fun _ => b)]

lemma offset_slide (r : ℕ) (d : Axis) (A : Field N) :
    input (slide (jump N r d) A) = offsetView r d (input A) := by
  funext x
  refine congrArg A (Prod.ext (funext fun k => ?_) rfl)
  change (x.1 k:ZMod (N k).val) + jump N r d k = (offsetRow r d x.1 k:ZMod (N k).val)
  by_cases e : k=d <;> simp [jump,offsetRow,e]

lemma end_jump (h : (N d).val = n+1) (c : r ≤ n) (x : Chart.Index) (i : Axis) :
    Clover.point N (endRow n r d x i) + jump N r d =
      Clover.point N (endRow r r d x i) := by
  funext k
  by_cases e : k=d
  · subst k
    have w : endRow n r d x i d + (r+1) = (N d).val + endRow r r d x i d := by
      simp only [endRow,if_true,h];omega
    have z := congrArg (Nat.cast : ℕ → ZMod (N d).val) w
    rw [Nat.cast_add,Nat.cast_add (N d).val,ZMod.natCast_self,zero_add] at z
    simp only [Pi.add_apply,Clover.point,jump,if_true]
    exact z
  simp [Clover.point,endRow,e,jump]

#print axioms offset_cont
#print axioms together_cont
#print axioms together_local
#print axioms offset_slide
#print axioms end_jump

end YMCS.Marked.Corner
