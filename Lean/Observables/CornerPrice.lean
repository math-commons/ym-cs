import CornerOctet

/-!
# Normalize the array inequality by the multiplicity of the cells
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

variable {B C A : ℝ}

lemma root {x y u v w : ℝ} {m : ℕ} (i : 0 < m) (b : 0 ≤ x) (c : 0 ≤ y)
    (h : x^m ≤ (y * exp v)^m * exp (u-w)) (p : u-w + m*v ≤ m*C) :
    x ≤ y * exp C := by
  apply (pow_le_pow_iff_left₀ b (mul_nonneg c (exp_pos _).le) i.ne').mp
  apply h.trans
  rw [mul_pow,mul_pow,mul_assoc,← exp_nat_mul,← exp_nat_mul,← exp_add,add_comm]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr p) (pow_nonneg c m)

theorem bound (v : 0 ≤ β) (l : ℕ) (p : d ≠ e) (q : d ≠ o) (m : e ≠ o)
    (w : Continuous f) (z : ∀ a, Local (R a) a f)
    (u : ∀ a, 0 < U a) (b : ∀ a, edge R U a ≤ L a)
    (j : expense β l L R U d e o - logZ β l (edge R U) +
      ((U d*U e*U o:ℕ):ℝ)*logZ β l (base R) ≤ ((U d*U e*U o:ℕ):ℝ)*C) :
    single β l L f ^ 8 ≤ single β l (base R) (octet R d e o f) * exp C := by
  have a := comparison v l p q m w z u b
  rw [weights v] at a
  exact root (Nat.mul_pos (Nat.mul_pos (u d) (u e)) (u o))
    (pow_nonneg (norm_nonneg _) _) (norm_nonneg _) a j

lemma add_costs (β : ℝ) (l : ℕ)
    (a : resize β l L d (edge R U d) ≤ U d*A)
    (b : resize β l (cut L R U d) e (edge R U e) ≤ (U d:ℝ)*U e*B)
    (c : resize β l (cut (cut L R U d) R U e) o (edge R U o) ≤ (U d:ℝ)*U e*U o*C) :
    expense β l L R U d e o ≤ ((U d*U e*U o:ℕ):ℝ)*(4*A+2*B+C) := by
  rw [expense]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left a (by positivity : (0:ℝ) ≤ U e*(U o:ℝ)),
    mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) (U o)),c]

#print axioms root
#print axioms bound
#print axioms add_costs

end YMCS.Marked.Corner
