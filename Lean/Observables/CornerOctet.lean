import CornerFold

/-!
# Undo an entire rectangular array of reflected cells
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

def octet (R : Axis → ℕ) (d e o : Axis) (f : Input → ℂ) := fill R (fun _ => 1) d e o f

def base (R : Axis → ℕ) := edge R (fun _ => 1)

lemma expense_power (U : Axis → ℕ) (d e o : Axis) :
    2*U d * (2*U e) * (2*U o) = 8*(U d*U e*U o) := by ring

lemma unroll (v : 0 ≤ β) (l : ℕ) (p : d ≠ e) (q : d ≠ o) (m : e ≠ o)
    (w : Continuous f) (z : ∀ a, Local (R a) a f) (u : ∀ a, 0 < U a) :
    total β l (edge R U) (fill R U d e o f) ≤
      total β l (base R) (octet R d e o f) ^ (U d*U e*U o) := by
  have C := collapse v l q m w z (u o)
  have B := collapse v l m.symm p w z (U:=Function.update U o 1) (by
    rw [Function.update_of_ne m]; exact u e)
  have A := collapse v l p.symm q.symm w z
    (U:=Function.update (Function.update U o 1) e 1) (by
      rw [Function.update_of_ne p,Function.update_of_ne q]; exact u d)
  rw [permute q m R (Function.update U o 1)] at C
  rw [permute m.symm p R (Function.update (Function.update U o 1) e 1),
    Function.update_of_ne m] at B
  rw [all_one p q m,Function.update_of_ne p,Function.update_of_ne q,
    permute p.symm q.symm R (fun _ => 1)] at A
  rw [pow_mul,pow_mul]
  exact C.trans (pow_le_pow_left₀ (norm_nonneg _)
    (B.trans (pow_le_pow_left₀ (norm_nonneg _) A _)) _)

theorem comparison (v : 0 ≤ β) (l : ℕ) (p : d ≠ e) (q : d ≠ o) (m : e ≠ o)
    (w : Continuous f) (z : ∀ a, Local (R a) a f)
    (u : ∀ a, 0 < U a) (b : ∀ a, edge R U a ≤ L a) :
    (single β l L f ^ 8) ^ (U d*U e*U o) ≤
      total β l (base R) (octet R d e o f) ^ (U d*U e*U o) *
        exp (expense β l L R U d e o - logZ β l (edge R U)) := by
  have g := rows v l p q m w z u b
  rw [expense_power,pow_mul] at g
  apply g.trans
  have k := unroll v l p q m w z u
  rw [weights v] at k
  rw [exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _)]
  exact (mul_right_comm ..).le.trans (mul_le_mul_of_nonneg_right k (exp_pos _).le)

#print axioms expense_power
#print axioms unroll
#print axioms comparison

end YMCS.Marked.Corner
