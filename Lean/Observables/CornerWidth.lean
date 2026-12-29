import CountsVolume

/-!
# Read the rounding price along any axis in the transfer spectrum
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

lemma read_order (v : 0 ≤ β) (l : ℕ) (L : Axis → ℕ) (p : d ≠ e) (q : d ≠ o) (m : e ≠ o) :
    logZ β l L = Stress.leafLog β l (L d) (L e) (L o) := by
  let a : Axis → Axis := ![e,o,d]
  have b : Function.Injective a := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [a,p,q,m,p.symm,q.symm,m.symm]
  let P : Rigid.Order := Equiv.ofBijective a (Finite.injective_iff_bijective.mp b)
  rw [← spin_log v l L P,logZ,chart]
  rfl

lemma move (v : 0 ≤ β) (l : ℕ) (L : Axis → ℕ) (p : d ≠ e) (q : d ≠ o) (m : e ≠ o)
    (a : 2 ≤ t) (b : t ≤ L d) :
    resize β l L d t ≤ Lattice.error β l t (L e) (L o) := by
  rw [resize,read_order v l _ p q m,read_order v l L p q m,
    Function.update_self,Function.update_of_ne p.symm,Function.update_of_ne q.symm]
  exact Counts.shift v _ a b _ _

def cell (s : ℕ) : Axis → ℕ := fun _ => s
def lengthOf (s : ℕ) := 2*(s+1)

lemma edge_cell (s : ℕ) (U : Axis → ℕ) (a : Axis) :
    edge (cell s) U a = U a*lengthOf s := by
  unfold edge Chart.span cell lengthOf
  ring

lemma base_cell (s : ℕ) : base (cell s) = cell (lengthOf s) := by
  funext i
  rw [base,edge_cell,one_mul]
  rfl

theorem price (h : Ready β l r (lengthOf s) M) (p : d ≠ e) (q : d ≠ o) (m : e ≠ o)
    (u : ∀ a, 0 < U a) :
    ((U d*U e*U o:ℕ):ℝ)*logZ β l (base (cell s)) - logZ β l (edge (cell s) U) ≤
      ((U d*U e*U o:ℕ):ℝ)*(2*log (r+1:ℝ)) := by
  rw [base_cell,read_order h.nn l _ p q m,read_order h.nn l _ p q m,
    edge_cell,edge_cell,edge_cell]
  exact h.volume (u d) (u e) (u o)

#print axioms read_order
#print axioms move
#print axioms edge_cell
#print axioms base_cell
#print axioms price

end YMCS.Marked.Corner
