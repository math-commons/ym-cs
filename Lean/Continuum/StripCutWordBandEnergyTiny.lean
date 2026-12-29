import StripCutWordBandEnergyLower
/-! The one-step square estimate in the exact signed regulator excludes a compact interval in every sufficiently accurate transfer frame. -/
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
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u : Word A B d} {P : WilsonSlice.Mat H.J}

lemma delayed_limit (p : 0 ≤ β) (k : ℤ) (u : Word A B d) (m s r t : ℕ) :
    Tendsto (fun j => delayed β k j u m (2*r*s) s t) atTop
      (𝓝 (advanced β k u m s r t)) :=
  Complex.continuous_re.continuousAt.tendsto.comp (word_limit p k u u _ _)

lemma advanced_limit (p : 0 ≤ β) (k : ℤ) (u : Word A B d) (m s r : ℕ) :
    Tendsto (fun j => energy s (delayed β k j u m (2*r*s) s)) atTop
      (𝓝 (energy s (advanced β k u m s r))) := by
  have t := delayed_limit p k u m s r
  exact (((t _).add (t _)).sub ((t _).const_mul 2)).const_mul ((s:ℝ)^2)

theorem energy_tiny {l v : ℝ} (p : 0 ≤ β) (h : 0 < l) (b : v < 1)
    (z : 0 < s)
    (a : energy s (advanced β k u m s r) < l^(2*r)*(1-v)^2*κ) :
    Tiny β k u (m+2*r*s) (s-1) s l v κ := by
  have t := advanced_limit p k u m s r
  filter_upwards [t.eventually (gt_mem_nhds a)] with j f
  intro H P e
  have y : 0 ≤ l^(2*r)*(1-v)^2 := by positivity
  exact lt_of_mul_lt_mul_left ((e.energy_lower p h.le b.le m (2*r) z).trans_lt f) y

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
