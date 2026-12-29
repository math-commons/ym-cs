import StripCutExpansion
/-! For a slice the two marked steps cost exactly two time ticks. The common vacuum subtraction cancels from the physical ratio. -/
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
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open ObservationGrid (cell roundSize raster round_side Candidate Profile)
open Vacuum.Forest (count)
open scoped Classical
variable {H : Panel} {c δ : ℝ} {m : ℕ}

open Matrix
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {P : Mat H.J}

lemma step_power (q : 0 < δ) (H : Panel) (c : ℝ) (m j : ℕ) :
    weights H c δ j ^ (δ*m) = exp (-(m:ℝ)*c) * raw H j ^ m :=
  power_tick q H c m j

lemma double_tick (q : 0 < δ) (H : Panel) (P : Mat H.J) (c : ℝ) (m n : ℕ) :
    double (weights H c δ) (transmit H P) (δ*m) (δ*n) =
      exp (-(m:ℝ)*c) * exp (-(n:ℝ)*c) / raw H 0 ^ 2 * (reflected H P m n).re := by
  rw [double,range_trace,← tsum_mul_left]
  apply tsum_congr
  intro i
  rw [pair,step_power q,step_power q,transmit_norm]
  ring

def height2 (m n : ℕ) := m+n+2

def quotient (H : Panel) (P : Mat H.J) (m n : ℕ) :=
  (reflected H P m n).re / (H.T ^ height2 m n).trace.re

lemma positive_height (m n : ℕ) : 0 < height2 m n := by unfold height2; omega

lemma calibrate {A B D E L₀ Z : ℝ} (a : 0 < A) (b : 0 < B) (d : 0 < D)
    (p : 0 < L₀) (z : 0 < Z) (m n : ℕ) :
    A*B/L₀^2*E/(A*L₀^m*(B*L₀^n))/(D*Z/(D*L₀^height2 m n)) = E/Z := by
  rw [height2,pow_add,pow_add]
  field_simp

theorem physical_ratio (q : 0 < δ) (H : Panel) (P : Mat H.J) (c : ℝ) (m n : ℕ)
    (e : 0 < raw H 0) (p : 0 < (H.T ^ height2 m n).trace.re) :
    normalized (weights H c δ) (transmit H P) (δ*height2 m n) (δ*m) (δ*n) =
      quotient H P m n := by
  rw [normalized,double_tick q,step_power q,step_power q,step_power q,traceAt,
    (power_sum q H c (positive_height m n)).tsum_eq]
  exact calibrate (exp_pos _) (exp_pos _) (exp_pos _) e p m n

theorem Reads.ratio {β : ℝ} {A B : ℕ} {k : ℤ} (p : 0 ≤ β) (u : Reads H β k A B j)
    (q : 0 < δ) (P : Mat H.J) (c : ℝ) (m n : ℕ) :
    normalized (weights H c δ) (transmit H P) (δ*height2 m n) (δ*m) (δ*n) =
      quotient H P m n := by
  refine physical_ratio q H P c m n (reads_pos p u) ?_
  rw [u _ (positive_height m n),Complex.ofReal_re]
  exact signed_pos p _ _ _

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
