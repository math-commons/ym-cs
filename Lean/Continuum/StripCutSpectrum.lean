import StripCutPass
/-! The finite transfer matrix retains a specific ordered eigenbasis, including repeated and zero eigenvalues. One unit of time is 1/δ lattice steps. -/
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
abbrev Panel := YMCS.StripPrice.Cut.Heat
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open ObservationGrid (cell roundSize raster round_side Candidate Profile)
open Vacuum.Forest (count)
open scoped Classical
variable {H : Panel} {c δ : ℝ} {m : ℕ}

def basis (H : Panel) := YMCS.StripPrice.Cut.frame H.positive

def listing (H : Panel) : Fin (Fintype.card H.J) ≃ H.J :=
  let d := (Fintype.equivFin H.J).symm
  (Tuple.sort (fun i => -(basis H).e (d i))).trans d

lemma sorted (H : Panel) : Antitone (fun j => (basis H).e (listing H j)) := by
  let d := (Fintype.equivFin H.J).symm
  exact fun _ _ a => neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -(basis H).e (d i)) a)

def raw (H : Panel) := pad (fun j => (basis H).e (listing H j))

lemma raw_nn (H : Panel) (j : ℕ) : 0 ≤ raw H j := by
  unfold raw pad
  split
  · exact (basis H).nn _
  exact le_rfl

lemma raw_sum (H : Panel) (p : 0 < m) :
    HasSum (fun j => raw H j ^ m) (H.T ^ m).trace.re := by
  rw [(basis H).trace,Complex.ofReal_re,← Equiv.sum_comp (listing H) (fun j => (basis H).e j ^ m)]
  exact pad_sum _ p

def weights (H : Panel) (c δ : ℝ) := fun j => (exp (-c)*raw H j) ^ (1/δ)

lemma weights_nn (H : Panel) (c δ : ℝ) (j : ℕ) : 0 ≤ weights H c δ j :=
  rpow_nonneg (mul_nonneg (exp_pos _).le (raw_nn _ _)) _

lemma weights_sorted (H : Panel) (c : ℝ) (q : 0 < δ) : Antitone (weights H c δ) := by
  have u : Antitone (raw H) := pad_down (fun _ => (basis H).nn _) (sorted H)
  exact fun _ j a => rpow_le_rpow (mul_nonneg (exp_pos _).le (raw_nn H j))
    (mul_le_mul_of_nonneg_left (u a) (exp_pos _).le) (by positivity)

lemma power_tick (q : 0 < δ) (H : Panel) (c : ℝ) (m j : ℕ) :
    power (weights H c δ) (δ*m) j = exp (-(m:ℝ)*c) * raw H j ^ m := by
  rw [power,weights,← rpow_mul (mul_nonneg (exp_pos _).le (raw_nn _ _)),
    show 1/δ*(δ*m) = m by field_simp,rpow_natCast,mul_pow,← exp_nat_mul,
    show (m:ℝ)* -c = -(m:ℝ)*c by ring]

theorem power_sum (q : 0 < δ) (H : Panel) (c : ℝ) (p : 0 < m) :
    HasSum (power (weights H c δ) (δ*m)) (exp (-(m:ℝ)*c) * (H.T ^ m).trace.re) := by
  rw [show power (weights H c δ) (δ*m) = _ from funext (power_tick q H c m)]
  exact (raw_sum H p).mul_left _

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
