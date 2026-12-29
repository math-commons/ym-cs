import CornerCost

/-!
# One fixed octet dominates the signed expectation on all larger boxes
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

open Five.Exterior Five.Exterior.Slab.AlongTime
open Five.Exterior.Counts (Ready)
variable {M : ℝ} {z : ℕ}

lemma octet_eq (p : d ≠ e) (q : d ≠ o) (m : e ≠ o) (R : Axis → ℕ) (f : Input → ℂ) :
    octet R d e o f = octet R 0 1 2 f := by
  have a := swap (show (0:Axis) ≠ 1 by decide) R (fun _ => 1)
  have b := swap (show (0:Axis) ≠ 2 by decide) R (fun _ => 1)
  have c := swap (show (1:Axis) ≠ 2 by decide) R (fun _ => 1)
  fin_cases d <;> fin_cases e <;> fin_cases o <;>
    first | contradiction | simp [octet,fill,a,b,c]

lemma constant (h : Ready β l r (lengthOf s) M) (v : Fitting s L U)
    (p : d ≠ e) (q : d ≠ o) (m : e ≠ o) (a : U o ≤ U e) (b : U e ≤ U d) :
    expense β l L (cell s) U d e o - logZ β l (edge (cell s) U) +
      ((U d*U e*U o:ℕ):ℝ)*logZ β l (base (cell s)) ≤
      ((U d*U e*U o:ℕ):ℝ)*(21*log (r+1:ℝ)) := by
  have i := add_costs β l (first_bound h v p q m a b) (second_bound h v p q m a b)
    (third_bound h v p q m a b)
  have j := price h p q m v.positive
  linarith only [i,j]

theorem stable (h : Ready β l r (lengthOf s) M) (v : ∀ i, lengthOf s ≤ L i)
    (w : Continuous f) (z : ∀ a, Local s a f) :
    single β l L f ^ 8 ≤ single β l (cell (lengthOf s)) (octet (cell s) 0 1 2 f) *
      exp (21*log (r+1:ℝ)) := by
  have u := fitting v
  obtain ⟨d,e,o,p,q,m,a,b⟩ := arranged (copies s L)
  have i := bound h.nn l p q m w (R:=cell s) z u.positive u.short (constant h u p q m a b)
  rwa [base_cell,octet_eq p q m] at i

#print axioms octet_eq
#print axioms constant
#print axioms stable

end YMCS.Marked.Corner
