import StripCutWordBandLocalLimit
/-! Two one-step bounds at the first three allowed separations imply positive late curvature. -/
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

def localSlope (s : ℕ) (F : ℕ → ℝ) := (s:ℝ)*(F 0-F 1)
def localSquare (s : ℕ) (F : ℕ → ℝ) := (s:ℝ)^2*(F 0+F 2-2*F 1)
def retained (δ K : ℝ) := δ^2/2/exp (8*K)

lemma retained_pos (e : 0 < δ) (K : ℝ) : 0 < retained δ K := by
  unfold retained
  positivity

lemma paid (s : ℕ) {F : ℕ → ℝ} (e : 0 ≤ δ) (c : 0 < K)
    (a : F 0 ≤ 1) (u : δ ≤ localSlope s F) (v : localSquare s F ≤ K*δ/4) :
    δ^2/2 ≤ response s δ K (F 0) (F 1) (F 2) := by
  have h : localSquare s F/K ≤ δ/4 := (div_le_iff₀ c).mpr (by linarith only [v])
  rw [show δ^2/2 = δ*(δ/2) by ring,response]
  apply mul_le_mul_of_nonneg_left _ e
  unfold localSlope at u
  unfold localSquare at h
  linarith only [u,h,mul_le_mul_of_nonneg_left a e]

theorem three (p : 0 ≤ β) (e : 0 ≤ δ) (c : 0 < K)
    (h : 2*K ≤ (s:ℝ)) (r : 0 < s)
    (x : δ ≤ localSlope s (short β k u m s))
    (y : localSquare s (short β k u m s) ≤ K*δ/4) :
    retained δ K ≤ exactValue β k u m (s-1) s 2 1 + exactValue β k u m (s-1) s 0 3 -
      2*exactValue β k u m (s-1) s 1 2 := by
  rw [retained,div_le_iff₀ (exp_pos _),mul_comm _ (exp _),← short_far β k u m r]
  exact (paid s e c (entry_le_one p k u _ _) x y).trans (short_response p k u m e c h r)

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
