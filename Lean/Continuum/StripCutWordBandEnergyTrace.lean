import StripCutWordBandForwardBound
/-! A delayed one-step square on the original probe has a positive spectral expansion with the earlier circumference. -/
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

def powerCost (H : Panel) (P : WilsonSlice.Mat H.J) (m n s : ℕ) :=
  total H P m n 1 (linkSquare s)

lemma expand_cost (P : WilsonSlice.Mat H.J) (m n : ℕ) (z : 0 < s) :
    pairing H (m+2*s) (n+s) (pulse H P s) (pulse H P s) = powerCost H P m n s := by
  rw [pulse_norm,reflected_curvature,powerCost,total]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show m+2*s = m+1+(2*s-1) by omega,show n+s = n+1+(s-1) by omega]
  simp only [weight,linkSquare,ratioPower,pow_add,pow_one]
  ring

def delayed (β : ℝ) (k : ℤ) (j : ℕ) (u : Word A B d) (m n s t : ℕ) :=
  (approxWord β k j u u (m+(4*s-1-t)) (n+t)).re

lemma Frame.delayed_read (e : Frame β k j u H P) (m n : ℕ)
    {t : ℕ} (a : t ≤ 4*s-1) (r : 0 < s) :
    delayed β k j u m n s t = (reflected H P (m+(4*s-1-t)+1) (n+t+1)).re /
      den H d m (s-1+n) s := by
  have b : size d (m+3*s+1) (s-1+n+1) = size d (m+(4*s-1-t)+1) (n+t+1) := by
    unfold size
    omega
  rw [delayed,approxWord,← e.match_word,den,b,e.read _ (size_pos _ _ _),Complex.ofReal_re,
    reflected_real,← Complex.ofReal_div,orient_real,Complex.ofReal_re,Complex.ofReal_re]

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
