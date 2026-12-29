import CrossTraceInequality

/-!
# Continuous strip probes, concatenation and their common matrix representatives
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.CrossTrace
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Padding
variable {u v w c d : ℕ}

def Rep (T : Gate (model p j h) I) (f : Interior N r → ℂ) (A : Mat I) :=
  ∃ (S : Type) (_ : Fintype S) (M : S → Mask (Interior N r)) (z : S → ℂ),
    f = mixture M z ∧ A = testMatrix T M z

def join (e : t = r+1+s) (f : Interior N r → ℂ) (g : Interior N s → ℂ)
    (U : Interior N t) := f (left e U) * g (right e U)

lemma join_cont (e : t = r+1+s) {f : Interior N r → ℂ} {g : Interior N s → ℂ}
    (a : Continuous f) (b : Continuous g) : Continuous (join e f g) :=
  (a.comp (show Continuous (left (X:=_) (G:=_) e) from by unfold left;fun_prop)).mul
    (b.comp (by unfold right;fun_prop))

variable {T : Gate (model p j h) I} {f : Interior N r → ℂ} {g : Interior N s → ℂ}
variable {A B : Mat I}

lemma represent (T : Gate (model p j h) I) (a : Continuous f) : ∃ A, Rep T f A := by
  obtain ⟨B,H⟩ := isCompact_univ.exists_bound_of_continuousOn a.continuousOn
  obtain ⟨M,z,b⟩ := separate (one_pos.trans_le (le_max_right B 1)) a.measurable
      (fun x => (H x (Set.mem_univ _)).trans (le_max_left _ _))
  exact ⟨_,_,inferInstance,M,z,b,rfl⟩

lemma blank (T : Gate (model p j h) I) (r : ℕ) : Rep T (fun _ : Interior N r => 1) (emptyMatrix T r) := by
  refine ⟨Unit,inferInstance,fun _ => Mask.empty,fun _ => 1,?_,?_⟩
  · funext x
    simp [mixture,Mask.empty]
  · simp [testMatrix,emptyMatrix]

lemma Rep.joined (a : Rep T f A) (b : Rep T g B) (e : t = r+1+s) :
    Rep T (join e f g) (B*A) := by
  obtain ⟨S,i,M,z,rfl,rfl⟩ := a
  obtain ⟨D,k,W,y,rfl,rfl⟩ := b
  refine ⟨D × S,inferInstance,fun x => concat e (M x.2) (W x.1),fun x => y x.1 * z x.2,?_,?_⟩
  · funext U
    simp only [join,mixture,concat,Mask.pull,Mask.both,Mask.mul,Fintype.sum_prod_type,Complex.ofReal_mul]
    rw [mul_comm,Finset.sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun b _ => by ring
  simp only [testMatrix,Fintype.sum_prod_type,T.join,Matrix.sum_mul,Matrix.mul_sum,smul_mul_assoc,
    mul_smul_comm,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  simp only [mul_comm (z _) (y _)]

#print axioms join_cont
#print axioms represent
#print axioms blank
#print axioms Rep.joined

end YMCS.Marked.CrossTrace
