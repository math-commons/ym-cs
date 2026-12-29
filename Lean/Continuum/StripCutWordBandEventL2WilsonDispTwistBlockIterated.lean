import StripCutWordBandEventL2WilsonDispTwistBlockPeel
/-! Iteration along the short direction without asserting independence of adjacent loops. -/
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
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}
namespace Wilson
open Vacuum Vacuum.Slice.Continuation
variable {N : Shape} {ρ : Measure X} {c : ℝ}
namespace Dispersion
variable {J I : Type} [Fintype J]
namespace Twist
open Rectangle Function
variable {β : ℝ}
namespace Block
variable {k : ℤ}

variable {l : ℕ} (e : (N 2).val = l+1) (t : Fin (l+1)) (x : Plane.Base N) (o : Fin 2)
variable {s : ℝ} {M : ℕ}

def factor (K : ℝ) := 2 / price K
lemma factor_pos (K : ℝ) : 0 < factor K := div_pos (by norm_num) (price_pos _)

theorem iterated (z : ∀ i, 1 < (N i).val) (q : 2^j < (N (Rectangle.across o).castSucc).val)
    (g : 0 ≤ β) (a : 0 ≤ K) (r : β ≤ K*((2^j:ℕ):ℝ)) (b : 2*256^3*exp s ≤ scale3 n)
    (u : M < (N o.castSucc).val) :
    charge e t x o (2^j) n M s β ≤ factor K ^ M * Conditional.norm0 N β := by
  induction M generalizing x with
  | zero =>
    simp [charge,mass,moment,blockScore,Conditional.norm0]
  | succ M ih =>
    have h := peel e t x o z q g a r b u
    refine le_trans (b:=factor K * charge e t (advance o 1 x) o (2^j) n M s β) ?_ ?_
    · rw [factor,div_mul_eq_mul_div,le_div_iff₀ (price_pos _),mul_comm]
      exact h
    rw [pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih _ (by omega)) (factor_pos _).le

end Block

end Twist

end Dispersion

end Wilson

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
