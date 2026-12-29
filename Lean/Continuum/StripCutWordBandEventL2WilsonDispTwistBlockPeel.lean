import StripCutWordBandEventL2WilsonDispTwistBlockSum
/-! Remove one strip while keeping the full exponential weight of all later strips. -/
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

lemma later_weight (q : M+1 < (N o.castSucc).val) (d n : ℕ) (s : ℝ) :
    Untouched (row e t x (Rectangle.across o)) d
      (fun U => moment (advance o 1 x) o d n M s (links e U t)) := by
  intro V U
  unfold moment blockScore
  apply congrArg (fun z : ℝ => exp (s*z))
  refine sum_congr rfl fun i y => ?_
  have h := mem_range.mp y
  rw [further,later e t x o (by omega : 0 < 1+i) (by omega)]

def charge (d n M : ℕ) (s β : ℝ) :=
  mass β fun U => moment x o d n M s (links e U t)

lemma charge_nn (d n M : ℕ) (s β : ℝ) : 0 ≤ charge e t x o d n M s β :=
  integral_nonneg fun _ => mul_nonneg (exp_pos _).le (exp_pos _).le

theorem peel (z : ∀ i, 1 < (N i).val) (q : 2^j < (N (Rectangle.across o).castSucc).val)
    (g : 0 ≤ β) (a : 0 ≤ K) (r : β ≤ K*((2^j:ℕ):ℝ)) (b : 2*256^3*exp s ≤ scale3 n)
    (u : M+1 < (N o.castSucc).val) :
    price K * charge e t x o (2^j) n (M+1) s β ≤
      2 * charge e t (advance o 1 x) o (2^j) n M s β := by
  let y := advance o 1 x
  let W := fun U => moment y o (2^j) n M s (links e U t)
  have w : Continuous W := (moment_cont _ _ _ _ _ _).comp (slice_map_cont e t)
  have h := localized (row_straight e t x _ q z) g a r
    ((based_cont x o _).comp (slice_map_cont e t)) (strip_mobile e t x o z q)
    (mg_cont n s) (fun _ => (exp_pos _).le) w (fun _ => (exp_pos _).le)
    (later_weight e t x o u _ _ _)
  unfold charge
  simp only [moment_head x o _ _ M]
  exact h.trans (mul_le_mul_of_nonneg_right (haar_mg b) (charge_nn e t y o _ _ _ _ _))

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
