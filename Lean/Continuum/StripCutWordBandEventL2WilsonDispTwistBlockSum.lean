import StripCutWordBandEventL2WilsonDispTwistBlockResponse
import StripCutWordBandEventL2WilsonDispTwistBlockRails
/-! Exponential moment of a row of adjacent strip measurements. -/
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

def blockScore (d n M : ℕ) (X : Links N) :=
  ∑ i ∈ range M, profile n (stripLoop (advance o i x) o d X)

lemma score_cont (d n M : ℕ) : Continuous (blockScore x o d n M) :=
  continuous_finsetSum _ (fun _ _ => (profile_cont n).comp (strip_cont _ _ _))

lemma score_bounds (d n M : ℕ) (X : Links N) :
    0 ≤ blockScore x o d n M X ∧ blockScore x o d n M X ≤ (M:ℝ) := by
  refine ⟨sum_nonneg fun _ _ => (exp_pos _).le,?_⟩
  refine (sum_le_sum (g:=fun _ => (1:ℝ)) fun _ _ => profile_le _ _).trans ?_
  simp

lemma score_head (d n M : ℕ) (X : Links N) :
    blockScore x o d n (M+1) X = profile n (stripLoop x o d X) +
      blockScore (advance o 1 x) o d n M X := by
  unfold blockScore
  rw [sum_range_succ',add_comm]
  simp only [further,add_comm 1]
  rfl

def moment (d n M : ℕ) (s : ℝ) (X : Links N) := exp (s * blockScore x o d n M X)

lemma moment_cont (d n M : ℕ) (s : ℝ) : Continuous (moment x o d n M s) :=
  Real.continuous_exp.comp (continuous_const.mul (score_cont _ _ _ _ _))

lemma moment_head (d n M : ℕ) (s : ℝ) (X : Links N) :
    moment x o d n (M+1) s X = mg n s (basedStrip x o d X) *
      moment (advance o 1 x) o d n M s X := by
  simp only [moment,score_head,mul_add,Real.exp_add,mg,profile,based_trace]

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
