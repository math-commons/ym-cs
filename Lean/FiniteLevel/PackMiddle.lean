import PackLimit
/-!
# Insert a marked strip between two empty strips with arbitrary lengths
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.FiniteLevel.Packing
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange Padding
open scoped Matrix.Norms.Frobenius
variable {N : Shape} {a b j r s l n m t u v : ℕ} {β : ℝ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}


def middle (e : u = s+1+r) (d : v = u+1+t) (x : Interior N v) : Interior N r :=
  right e (left d x)

lemma middle_cont (e : u = s+1+r) (d : v = u+1+t) :
    Continuous (middle (N:=N) e d) := by
  unfold middle right left
  fun_prop

def surrounded (e : u = s+1+r) (d : v = u+1+t) (f : Mask (Interior N r)) :
    Mask (Interior N v) :=
  concat d (concat e Mask.empty f) Mask.empty

lemma surround_read (e : u = s+1+r) (d : v = u+1+t)
    (f : S → Mask (Interior N r)) (z : S → ℂ) :
    mixture (fun i => surrounded (N:=N) e d (f i)) z = mixture f z ∘ middle (N:=N) e d := by
  funext x
  simp [mixture,surrounded,middle,concat,Mask.pull,Mask.both,Mask.mul,Mask.empty]

lemma surround_matrix (T : Gate (model p j h) I) (e : u = s+1+r) (d : v = u+1+t)
    (f : S → Mask (Interior N r)) (z : S → ℂ) :
    testMatrix T (fun i => surrounded (N:=N) e d (f i)) z =
      emptyMatrix T t * testMatrix T f z * emptyMatrix T s := by
  simp only [testMatrix,emptyMatrix,surrounded,Matrix.mul_sum,Matrix.sum_mul,
    mul_smul_comm,smul_mul_assoc,T.join,Matrix.mul_assoc]

omit [Fintype S] in
lemma table_eq (T : Gate (model p j h) I) (e : (N 2).val = r+1+r+1)
    (f : S → Fin 3 → Mask (Interior N r)) (z : S → Fin 3 → ℂ) :
    table (fun i => testMatrix T (f i) (z i)) =
      fun i k => read e (charge β j l) (mixture (f i) (z i)) (mixture (f k) (z k)) := by
  funext i k
  exact read_eq e T _ _ _ _

#print axioms middle_cont
#print axioms surround_read
#print axioms surround_matrix
#print axioms table_eq
end YMCS.Marked.FiniteLevel.Packing
