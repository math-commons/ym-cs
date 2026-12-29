import LevelNull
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

/-- Keep the transverse links exactly unchanged. -/
def twiceTime (M : Shape) : Shape := ![M 0,M 1,2*M 2]

/-- A ratio of *original* partition functions on a box and its two-sheet cover. -/
def thermal (g : ℝ) (k : ℤ) (M : Shape) (s : ℝ) :=
  (Z M (beta g s) k).re^2 / (Z (twiceTime M) (beta g s) k).re

lemma twice_count (M : Shape) :
    Vacuum.Forest.count (twiceTime M) = 2*Vacuum.Forest.count M := by
  rw [count_three,count_three]
  simp [twiceTime]
  ring

lemma thermal_eq (M : Shape) (p : 0 < g) (v : 0 < s) (k : ℤ) (z : ℝ) :
    thermal g k M s = exp (2*normalized (beta g s) k z M -
      normalized (beta g s) k z (twiceTime M)) := by
  have b : 0 ≤ beta g s := by unfold beta; positivity
  unfold normalized
  rw [twice_count,show ∀ A B N : ℝ, 2*(A-N*z) - (B-2*N*z) = 2*A-B from
    fun A B N => by ring,exp_sub,two_mul,exp_add,exp_log (strict_trace M b k).2,
    exp_log (strict_trace _ b k).2]
  exact congrArg (fun x : ℝ => x / (Z (twiceTime M) (beta g s) k).re) (sq _)

def Follows (A : ℝ → Shape) (L : Period) :=
  ∀ a : ℕ → ℝ, (∀ i, 0 < a i) → Tendsto a atTop (𝓝[>] 0) →
    Tendsto (fun i => sides (a i) (A (a i))) atTop (𝓝 L)

lemma follows_mesh (p : L ∈ sizes) : Follows (meshOf L) L :=
  fun _ y e => tendsto_pi_nhds.mpr fun j => round_side y e (p j)

lemma Follows.double {A : ℝ → Shape} (e : Follows A (cell t x y)) :
    Follows (twiceTime ∘ A) (cell (2*t) x y) := by
  intro a u b
  have z := tendsto_pi_nhds.mp (e _ u b)
  apply tendsto_pi_nhds.mpr
  intro j
  fin_cases j
  · exact z 0
  · exact z 1
  convert (z 2).const_mul (2:ℝ) using 1
  funext i
  simp [sides,twiceTime]
  ring
  rfl

end
end YMCS.Torus.ObservationGrid
