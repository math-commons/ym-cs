import StripCutWordBandInterval
/-! Move any fixed number of unit intervals from the longer free arc to the measured one. The total trace and the chosen eigenbasis are unchanged. -/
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

lemma same_den (H : Panel) (d m n s r : ℕ) :
    den H d m (n+r*s) s = den H d (m+r*s) n s := by
  unfold den
  rw [show size d (m+3*s+1) (n+r*s+1) = size d (m+r*s+3*s+1) (n+1) by
    unfold size; omega]

lemma shift_left (P : WilsonSlice.Mat H.J) (m n s r : ℕ) (f : ℝ → ℝ → ℝ) :
    total H P (m+r*s) n s f =
    total H P m n s (fun a b => a^r * f a b) := by
  unfold total
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [weight,ratioPower,show m+r*s+1 = m+1+s*r by ring,pow_add,pow_mul]
  ring

lemma shift_right (P : WilsonSlice.Mat H.J) (m n s r : ℕ) (f : ℝ → ℝ → ℝ) :
    total H P m (n+r*s) s f =
    total H P m n s (fun a b => b^r * f a b) := by
  unfold total
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [weight,ratioPower,show n+r*s+1 = n+1+s*r by ring,pow_add,pow_mul]
  ring

def sector (H : Panel) (P : WilsonSlice.Mat H.J) (d m n s : ℕ) (l u : ℝ) :=
  total H P m n s (piece l u) / den H d m n s

lemma Frame.shift (e : Frame β k j u H P) (m n s r x y : ℕ) (h : x+y=3) :
    poly β k j u m (n+r*s) s x y =
    total H P m n s (fun a b => b^r * mixPower x y a b) / den H d (m+r*s) n s := by
  rw [e.moment _ _ _ x y h,same_den,shift_right]

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
