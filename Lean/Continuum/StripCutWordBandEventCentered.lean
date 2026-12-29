import StripCutWordBandEventThreeSigned
/-! Center at the exact one-point function before taking any limit. The second variable contributes only its one-slice variance. -/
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
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u v : Word A B d} {N : Shape}

theorem centered (p : 0 ≤ β) (k : ℤ) (u v : Word A B 0)
    (m r : ℕ) (z : 0 < s) :
    slopeAt β k u (m+2*r*s) s r v ^ 2 ≤
      variance β k (v 0) m (2*(2*r)*s+(4*s-1)) *
        energy s (advanced β k u m s (2*r)) := by
  let a := m+(4*s-1-2*s)+2*r*s+2*r*s
  let b := 2*(2*r)*s+(4*s-1)
  have h : a+2*s = m+b := by
    unfold a b
    rw [show 2*(2*r)*s=2*r*s+2*r*s by ring]
    omega
  have x := (sandwich p k (v 0) a (2*s)).2.1
  rw [single_word,marked_eq p k _ h] at x
  have t : cost β k v (blank A B 0) m s r = marked β k (v 0) m b := by
    rw [← marked_eq p k _ h,marked,single_word]
    rfl
  have y := (advanced_compare p k u m (2*r) z).2.2.1
  apply (remove_blank p k u v m r z (marked β k (v 0) m b)).trans
  refine mul_le_mul_of_nonneg_right ?_ ((sq_nonneg _).trans y)
  rw [t]
  change (entryWord β k v v a (2*s)).re - 2*marked β k (v 0) m b *
    marked β k (v 0) m b + marked β k (v 0) m b ^ 2 ≤ variance β k (v 0) m b
  unfold variance
  linarith only [x]

theorem quarter (p : 0 ≤ β) (k : ℤ) (u v : Word A B 0)
    (m r : ℕ) (z : 0 < s) :
    4*slopeAt β k u (m+2*r*s) s r v ^ 2 ≤ energy s (advanced β k u m s (2*r)) := by
  have y := (advanced_compare p k u m (2*r) z).2.2.1
  have e := (centered p k u v m r z).trans
    (mul_le_mul_of_nonneg_right (variance_bounds p k _ _ _).2 ((sq_nonneg _).trans y))
  linarith only [e]

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
