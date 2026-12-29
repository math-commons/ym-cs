import StripCutWordBandEventL2WilsonDispTwistBend
/-! Conjugation by each unmodified prefix implements a prescribed total left rotation of the path holonomy. -/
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
variable {p : ℕ → I} {V : SU}

variable [DecidableEq I]

theorem bend_on (h : Simple p m) (V : SU) (U : I → SU) {i : ℕ} (l : i < m) :
    bend p V m U (p i) = turn p V i U * U (p i) := by
  induction m generalizing U with
  | zero => omega
  | succ m ih =>
    rw [bend,comp_apply]
    by_cases b : i = m
    · subst i
      rw [bend_away V _ (fun j q => h.fresh q)]
      exact update_self _ _ _
    have y : i < m := by omega
    rw [ih (h.cut (by omega)) _ y]
    have t (j : ℕ) (q : j < m) : pivot (p m) (turn p V m) U (p j) = U (p j) :=
      update_of_ne (h.fresh q) _ _
    rw [turn,turn,t i y,along_eq (W:=U) (fun j q => t j (q.trans y))]

theorem along_bend (h : Simple p m) (V : SU) (U : I → SU) {i : ℕ} (l : i ≤ m) :
    along p (bend p V m U) i = V^i * along p U i := by
  induction i with
  | zero => simp [along]
  | succ i ih =>
    rw [along,along,ih (by omega),bend_on h V U (by omega),turn,pow_succ]
    group

omit [DecidableEq I] in
lemma turn_inv (p : ℕ → I) (V : SU) (i : ℕ) (U : I → SU) :
    turn p V⁻¹ i U = (turn p V i U)⁻¹ := by
  unfold turn
  group

omit [DecidableEq I] in
lemma turn_half (p : ℕ → I) (V : SU) (i : ℕ) (U : I → SU) :
    halfTrace (turn p V i U) = halfTrace V := by
  simpa only [turn,inv_inv] using half_conj (along p U i)⁻¹ V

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
