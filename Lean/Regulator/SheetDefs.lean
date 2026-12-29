import LevelCompact
import RayChoice
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}
variable {U V W : Set ℝ}

open Vacuum.Slice.Continuation.Combined.Axial RegularCover
open Vacuum.Forest (count)
variable {τ F d γ σ D B V A : ℝ} {n : ℕ} {M : Shape} {r : Recipe l τ k}

def Recipe.anchor (r : Recipe l τ k) (R F : ℝ) (M : Shape) (n : ℕ) :=
  capZ r.setup r.γ r.D r.D' (r.prices R) r.d F M n

def Recipe.readout (r : Recipe l τ k) (R F : ℝ) (M : Shape) (n : ℕ) :=
  2 * log ‖r.anchor R F M n‖ - log ‖r.anchor R F (twiceTime M) n‖

def actualBill (l : ℕ+) (k : ℤ) (F : ℝ) (M : Shape) (n : ℕ) :=
  2 * rawLog l k M F n - rawLog l k (twiceTime M) F n

lemma restored_log {u z : ℂ} (e : ‖1-u*z‖ ≤ d) (q : d ≤ 1/2) :
    z ≠ 0 ∧ |log ‖u‖ + log ‖z‖| ≤ 2*d := by
  have h := (norm_sub_norm_le 1 (u*z)).trans e
  rw [norm_one,norm_mul] at h
  have hp : 0 < ‖u‖ * ‖z‖ := by linarith
  have g := Torus.Pressure.log_error e q
  rw [norm_mul,Real.log_mul (left_ne_zero_of_mul hp.ne') (right_ne_zero_of_mul hp.ne')] at g
  exact ⟨norm_ne_zero_iff.mp (right_ne_zero_of_mul hp.ne'),g⟩

end
end YMCS.Torus.ObservationGrid
