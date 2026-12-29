import QuantizeTrace

/-!
# Real trace equality upgrades an idempotent to an orthogonal projection in the limit
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Quantize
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


open scoped Matrix.Norms.Frobenius
variable {x y z : ℝ}

variable {ι : ℕ → Type} [∀ i, Fintype (ι i)]
variable {A B C D E F₀ : Chain ι}

def average (X : Mat I) := (1/2:ℂ) • (X+Xᴴ)

omit [Fintype I] in
lemma average_hermitian (X : Mat I) : (average X)ᴴ = average X := by
  simp [average,add_comm]

lemma average_dist (X : Mat I) : ‖X-average X‖ = (1/2:ℝ)*‖X-Xᴴ‖ := by
  have a : X-average X = (1/2:ℂ) • (X-Xᴴ) := by
    unfold average
    module
  rw [a,norm_smul]
  simp

lemma Near.square (h : Near A B) (v : Limited A) : Near (A*A) (B*B) :=
  (h.right v).trans (h.left (h.limited v))

theorem idempotent_rank (a : Mass A x) (v : Near (A*A) A) (u : Read (A*A) x) :
    ∃ k : ℕ, (k:ℝ) = x := by
  have e : dag (dag A) = A := by ext n; simp [dag]
  have b := Near.of_read a a.dag (by rw [e];exact u)
  let H : Chain ι := fun n => average (A n)
  have d : Near A H := by
    simpa only [Near,H,average_dist,dag,mul_zero] using Filter.Tendsto.const_mul (1/2:ℝ) b
  exact rank_limit (d.mass a) (fun _ => average_hermitian _) ((d.square a.limited).symm.trans
    (v.trans d))

#print axioms average_hermitian
#print axioms average_dist
#print axioms Near.square
#print axioms idempotent_rank

end YMCS.Marked.Quantize
