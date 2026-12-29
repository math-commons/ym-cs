import SlabSwapGram

/-!
# Two placements of the very same marked transfer matrix
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Padding
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

def segment (e : t = s+1+(r+1+n)) (U : Interior N t) : Interior N r :=
  left (m:=r) (n:=n) rfl (right e U)

def swapRead (e : t = s+1+(r+1+n)) (f : Interior N r → ℂ) (U : Interior N t) :=
  f (segment e U) - f (segment (s:=n) (n:=s) (by omega) U)

def betweenMask (e : t = s+1+(r+1+n)) (f : Mask (Interior N r)) : Mask (Interior N t) :=
  concat e Mask.empty (concat (m:=r) (n:=n) rfl f Mask.empty)

lemma between_read (e : t = s+1+(r+1+n)) (f : S → Mask (Interior N r)) (z : S → ℂ) :
    mixture (fun i => betweenMask e (f i)) z = mixture f z ∘ segment e := by
  funext x
  simp [mixture,betweenMask,segment,concat,Mask.pull,Mask.both,Mask.mul,Mask.empty]

lemma between_matrix (T : Gate (model p j h) I) (e : t = s+1+(r+1+n))
    (f : S → Mask (Interior N r)) (z : S → ℂ) :
    testMatrix T (fun i => betweenMask e (f i)) z =
      emptyMatrix T n * testMatrix T f z * emptyMatrix T s := by
  simp only [testMatrix,emptyMatrix,Matrix.mul_sum,Matrix.sum_mul,mul_smul_comm,
    smul_mul_assoc,betweenMask,T.join]

def swapMask (e : t = s+1+(r+1+n)) (f : S → Mask (Interior N r)) :
    S ⊕ S → Mask (Interior N t) :=
  Sum.elim (fun i => betweenMask e (f i))
    (fun i => betweenMask (s:=n) (n:=s) (by omega) (f i))

def swapCoef (z : S → ℂ) : S ⊕ S → ℂ := Sum.elim z (fun i => -z i)

lemma swap_read (e : t = s+1+(r+1+n)) (f : S → Mask (Interior N r)) (z : S → ℂ) :
    mixture (swapMask e f) (swapCoef z) = swapRead e (mixture f z) := by
  funext x
  simp [mixture,swapRead,swapMask,swapCoef,betweenMask,segment,concat,Mask.pull,Mask.both,
    Mask.mul,Mask.empty,Fintype.sum_sum_type,sub_eq_add_neg]

lemma swap_matrix (T : Gate (model p j h) I) (e : t = s+1+(r+1+n))
    (f : S → Mask (Interior N r)) (z : S → ℂ) :
    testMatrix T (swapMask e f) (swapCoef z) =
      emptyMatrix T n * testMatrix T f z * emptyMatrix T s -
      emptyMatrix T s * testMatrix T f z * emptyMatrix T n := by
  rw [← between_matrix T e,← between_matrix T (t:=t) (s:=n) (n:=s) (by omega)]
  simp [swapMask,swapCoef,testMatrix,Fintype.sum_sum_type,sub_eq_add_neg]

#print axioms between_read
#print axioms between_matrix
#print axioms swap_read
#print axioms swap_matrix

end YMCS.Marked.Padding
