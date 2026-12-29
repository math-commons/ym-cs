import CornerOrder

/-!
# A signed integral and log partition function indexed by the three side counts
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

def box (L : Axis → ℕ) : Shape := fun i => Chart.length (L i)
def single (β : ℝ) (l : ℕ) (L : Axis → ℕ) (f : Input → ℂ) := value β l (box L) f
def total (β : ℝ) (l : ℕ) (L : Axis → ℕ) (f : Input → ℂ) := ‖marked β l (box L) f‖
def logZ (β : ℝ) (l : ℕ) (L : Axis → ℕ) := log (Z (box L) β l).re

def resize (β : ℝ) (l : ℕ) (L : Axis → ℕ) (d : Axis) (s : ℕ) :=
  logZ β l (Function.update L d s) - (s:ℝ)/(L d) * logZ β l L

lemma weights (v : 0 ≤ β) (l : ℕ) (L : Axis → ℕ) (f : Input → ℂ) :
    total β l L f = single β l L f * exp (logZ β l L) := by
  have p := (strict_trace (box L) v l).2
  rw [logZ,exp_log p,single,value_eq v,div_mul_cancel₀ _ p.ne']
  rfl

lemma spin_log (v : 0 ≤ β) (l : ℕ) (L : Axis → ℕ) (P : Rigid.Order) :
    logZ β l (L ∘ P) = logZ β l L := by
  have e : (Z (box L ∘ P) β l).re = (Z (box L) β l).re :=
    tendsto_nhds_unique (signed_limit v l (box L ∘ P))
      ((signed_limit v l (box L)).congr fun _ => (signed_order P).symm)
  exact congrArg log e

lemma spin_total (v : 0 ≤ β) (l : ℕ) (L : Axis → ℕ) (h : Proper P) (z : Continuous f) :
    total β l (L ∘ P) f = total β l L (rename P f) := by
  rw [weights v,weights v,spin_log v]
  exact congrArg (· * _) (h β l (box L) f z)

lemma chart (L : Axis → ℕ) : box L = dim (L 2) (L 0) (L 1) := by
  funext i
  fin_cases i <;> rfl

lemma update (L : Axis → ℕ) (s : ℕ) (h : P d = 2) :
    Function.update (L ∘ P) d s = Function.update L 2 s ∘ P := by
  funext x
  simp only [Function.update_apply,Function.comp_apply,← h,P.injective.eq_iff]

lemma reshape (L : Axis → ℕ) (s : ℕ) :
    box (Function.update L 2 s) = dim s (L 0) (L 1) := by
  rw [chart]
  simp

#print axioms weights
#print axioms spin_log
#print axioms spin_total
#print axioms chart
#print axioms update
#print axioms reshape

end YMCS.Marked.Corner
