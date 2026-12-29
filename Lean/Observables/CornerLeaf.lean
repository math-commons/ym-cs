import CornerLinks

/-!
# One continuous function for the reference-subtracted clover on all periods
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Corner.Clover
open Torus Torus.Bridge Torus.Rigid
open Chart Half Reversal
open InfiniteBox InfiniteBox.Discrete
variable {N : Shape} {d e o i j : Axis} {x : Chart.Index} {r s n m l : ℕ}
variable {P : Pattern m} {U V : Input} {f g : Input → ℂ}
variable {w : Mesh 1} {L : Axis → ℕ}

def clov (U : Input) (x : Chart.Index) (i : Axis) : Torus.Block :=
  (8 * Complex.I)⁻¹ • ∑ a : Bool, ∑ b : Bool, leafSine (blade U x (i+1) (i+2) a b)

def field (w : Mesh 1) (l : ℕ) (p : Label) (x : Chart.Index) (U : Input) :=
  let β := beta 1 w.a
  ((β:ℂ)/2 * (clov U x p.val.1 * clov U x p.val.2).trace -
     Torus.center β l w.ref p) / (w.a:ℂ)^3

lemma field_eq (w : Mesh 1) (l : ℕ) (p : Label) (A : Field N) (h : ∀ d, 2 ≤ x d) :
    field w l p x (input A) = Q w.a (beta 1 w.a) l w.ref p (point N x) A := by
  simp only [field,Q,Y,clov,clover,blade_eq A h]

lemma line_cont (x : Chart.Index) (i : Axis) (b : Bool) :
    Continuous (fun U => line U x i b) := by
  cases b <;> simp only [line, if_true,Bool.false_eq_true,if_false] <;> fun_prop

lemma blade_cont (x : Chart.Index) (i j : Axis) (a b : Bool) :
    Continuous (fun U => blade U x i j a b) := by
  have h := (((line_cont x i a).mul (line_cont (hop x i a) j b)).mul
    (line_cont (hop x j b) i a).inv).mul (line_cont x j b).inv
  by_cases q : a=b
  · simp only [blade,orient,if_pos q]
    exact h
  simp only [blade,orient,if_neg q]
  exact h.inv

lemma clov_cont (x : Chart.Index) (i : Axis) :
    Continuous (fun U => clov U x i) := by
  suffices h : Continuous (fun U => ∑ a, ∑ b, leafSine (blade U x (i+1) (i+2) a b)) from
    (continuous_const (y := (8 * Complex.I)⁻¹)).smul h
  apply continuous_finsetSum
  intro a _
  apply continuous_finsetSum
  intro b _
  have h := blade_cont x (i+1) (i+2) a b
  exact h.subtype_val.sub h.inv.subtype_val

lemma field_cont (w : Mesh 1) (l : ℕ) (p : Label) (x : Chart.Index) :
    Continuous (field w l p x) :=
  ((continuous_const.mul ((clov_cont _ _).matrix_mul (clov_cont _ _)).matrix_trace).sub
    continuous_const).div_const _

#print axioms field_eq
#print axioms line_cont
#print axioms blade_cont
#print axioms clov_cont
#print axioms field_cont

end YMCS.Marked.Corner.Clover
