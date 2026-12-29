import StripCutWordBandEventL2WilsonChoice
import StripCutWordBandEventL2WilsonSandwich
/-! A one-sided tail estimate for the finite uniform distribution of path slopes. The average negative response never needs an upper estimate. -/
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

variable {J : Type} [Fintype J]

def fraction (f : J → ℝ) (c : ℝ) :=
  ((Finset.univ.filter (fun j => c < f j)).card : ℝ) / Fintype.card J

lemma share (f : J → ℝ) (c : ℝ) :
    fraction f c = mean (fun j => if c < f j then (1:ℝ) else 0) := by
  simp only [fraction,mean,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma fraction_zero {f : J → ℝ} (h : ∀ j, f j ≤ c) : fraction f c = 0 := by
  simp [share,mean,fun j => (h j).not_gt]

lemma fraction_pick {f : J → ℝ} (p : 0 < fraction f c) : ∃ j, c < f j := by
  by_contra! h
  exact p.ne' (fraction_zero h)

variable [Nonempty J]

lemma tail_mean {f : J → ℝ} (p : 0 ≤ c) (b : ∀ j, f j ≤ 1) :
    mean f ≤ c + fraction f c := by
  have q : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  rw [share,mean,mean,← mul_div_cancel_left₀ c q.ne',← add_div]
  apply div_le_div_of_nonneg_right _ q.le
  rw [show (Fintype.card J : ℝ) * c = ∑ _ : J, c by simp,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  split
  · exact (b j).trans (le_add_of_nonneg_left p)
  · rename_i h
    exact (le_of_not_gt h).trans (by simp)

lemma frequent {f : J → ℝ} (p : 0 < c) (b : ∀ j, f j ≤ 1) (h : c ≤ mean f) :
    c/2 ≤ fraction f (c/2) := by
  linarith only [tail_mean (half_pos p).le b,h]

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
