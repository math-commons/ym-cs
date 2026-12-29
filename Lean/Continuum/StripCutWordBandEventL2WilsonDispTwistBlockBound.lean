import StripCutWordBandEventL2WilsonDispTwistBlockLift
/-! Uniform exponential moment for adjacent strips of dyadic length on a physical one-time marginal. -/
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

open Conditional
variable {A B M : ℕ} {s : ℝ}

set_option maxHeartbeats 550000 in
theorem bound (g : 0 ≤ β) (a : 0 ≤ K) (r : β ≤ K*((2^j:ℕ):ℝ))
    (b : 2*256^3*exp s ≤ scale3 n) (u : 2^j < A) (v : M < A)
    (m l : ℕ) (x : Plane.Base (dim 1 A A)) (o : Fin 2) :
    (∫ X, moment x o (2^j) n M s X ∂law β 0 A A m l) ≤ Block.factor K ^ M := by
  let N := Conditional.box A A m l
  have y : 1 < A := lt_of_le_of_lt (Nat.one_le_pow j 2 (by decide)) u
  have h : 2^j < (N (Rectangle.across o).castSucc).val := by
    fin_cases o <;> exact u.trans_le (le_max_right 1 A)
  have h' : M < (N o.castSucc).val := by
    fin_cases o <;> exact v.trans_le (le_max_right 1 A)
  have z : ∀ i, 1 < (N i).val := by
    intro i
    fin_cases i
    · exact y.trans_le (le_max_right 1 A)
    · exact y.trans_le (le_max_right 1 A)
    exact lt_of_lt_of_le (show 1 < size 0 (m+1) (l+1) by unfold size; omega) (le_max_right 1 _)
  rw [lift g m l (moment_cont _ _ _ _ _ _).measurable,div_le_iff₀ (norm_pos _ _)]
  simp only [remark (A:=A) (size 0 (m+1) (l+1))]
  exact iterated (N:=N) (stamp A A m l) (level m l) x o z h g a r b h'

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
