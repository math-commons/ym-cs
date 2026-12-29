import StripCutWordOSObservable
/-! The identity word has exactly unit norm at every signed cutoff and every positive separation. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open ObservationGrid (cell roundSize raster round_side Candidate Profile)
open Vacuum.Forest (count)
open scoped Classical
variable {H : Panel} {c δ : ℝ} {m : ℕ}

variable {g β : ℝ} {k : ℤ} {A B : ℕ} {α w : ℕ → ℝ} {G : Period → ℝ}

open Matrix MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
variable {N : Shape} {I J : Type} [Fintype I] [Fintype J]
variable {d : ℕ}

def blank (A B d : ℕ) : Word A B d := fun _ => .empty

lemma blank_entry (p : 0 ≤ β) (k : ℤ) (A B d m n : ℕ) :
    entryWord β k (blank A B d) (blank A B d) m n = 1 := by
  unfold entryWord expected wordMask
  simp only [positions,blank,Mask.empty,prod_const_one,mul_one,one_smul]
  apply div_self
  change Torus.Z (dim (size d (m+1) (n+1)) A B) β k ≠ 0
  rw [(strict_trace _ p k).1]
  exact Complex.ofReal_ne_zero.mpr (strict_trace _ p k).2.ne'

lemma prepend_blank (A B d s : ℕ) : prependEmpty (blank A B d) s = blank A B (d+s) := by
  induction s with
  | zero => rfl
  | succ s h =>
    rw [prependEmpty,h]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero]; rfl
    rw [Fin.cons_succ]
    rfl

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
