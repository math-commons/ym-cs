import StripCutWordMove
import StripCutWordSew
import StripCutRatio
/-! The denominator uses both word widths in addition to the free arcs. The two normalizations cancel at the exact total lattice height. -/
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
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open ObservationGrid (cell roundSize raster round_side Candidate Profile)
open Vacuum.Forest (count)
open scoped Classical
variable {H : Panel} {c δ : ℝ} {m : ℕ}

open Matrix
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {P : Mat H.J}
variable {d : ℕ}

lemma double_word (q : 0 < δ) (H : Panel) (P : Mat H.J) (c : ℝ) (m n : ℕ) :
    double (weights H c δ) (move H d P) (δ*m) (δ*n) =
      exp (-(m:ℝ)*c) * exp (-(n:ℝ)*c) / (raw H 0 ^ (d+1)) ^ 2 * (reflected H P m n).re := by
  rw [double,range_trace,← tsum_mul_left]
  apply tsum_congr
  intro i
  rw [pair,step_power q,step_power q,move_norm]
  ring

def wordRatio (H : Panel) (d : ℕ) (P : Mat H.J) (m n : ℕ) :=
  (reflected H P m n).re / (H.T ^ size d m n).trace.re

lemma calibrate_word {A B D E L₀ Z : ℝ} (a : 0 < A) (b : 0 < B) (d₀ : 0 < D)
    (p : 0 < L₀) (z : 0 < Z) (m n : ℕ) :
    A*B/(L₀^(d+1))^2*E/(A*L₀^m*(B*L₀^n))/(D*Z/(D*L₀^size d m n)) = E/Z := by
  rw [size,pow_add L₀ (m+n),pow_add L₀ m n,show 2*(d+1) = (d+1)*2 by omega,pow_mul]
  field_simp

theorem word_ratio (q : 0 < δ) (H : Panel) (P : Mat H.J) (c : ℝ) (m n : ℕ)
    (e : 0 < raw H 0) (p : 0 < (H.T ^ size d m n).trace.re) :
    normalized (weights H c δ) (move H d P) (δ*size d m n) (δ*m) (δ*n) =
      wordRatio H d P m n := by
  rw [normalized,double_word q,step_power q,step_power q,step_power q,traceAt,
    (power_sum q H c (size_pos d m n)).tsum_eq]
  exact calibrate_word (exp_pos _) (exp_pos _) (exp_pos _) e p m n

theorem Reads.word {β : ℝ} {A B : ℕ} {k : ℤ} (p : 0 ≤ β) (u : Reads H β k A B j)
    (q : 0 < δ) (P : Mat H.J) (c : ℝ) (m n : ℕ) :
    normalized (weights H c δ) (move H d P) (δ*size d m n) (δ*m) (δ*n) =
      wordRatio H d P m n := by
  refine word_ratio q H P c m n (reads_pos p u) ?_
  rw [u _ (size_pos d m n),Complex.ofReal_re]
  exact signed_pos p _ _ _


end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
