import LevelStates
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Analytic.IsolatedZeros
set_option autoImplicit false
open Finset Filter Real
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section

variable {p q u v t x y r : ℝ} {i j m n : ℕ} {f g : ℝ → ℝ} {X Y : ℕ → ℝ}

def rightPlane := {z : ℂ | 0 < z.re}

def heatPiece (X : ℕ → ℝ) (j : support X) (z : ℂ) :=
  Complex.exp (-z * energy X j.val)

def continuation (X : ℕ → ℝ) (z : ℂ) := ∑' j, heatPiece X j z

lemma piece_price (X : ℕ → ℝ) (j : support X) (z : ℂ) :
    ‖heatPiece X j z‖ = exp (-z.re * energy X j.val) := by
  rw [heatPiece,Complex.norm_exp]
  simp

lemma HeatList.read (h : HeatList f X) (p : 0 < t) :
    continuation X t = (exp (f t) : ℂ) := by
  rw [continuation,← (h.states p).tsum_eq,Complex.ofReal_tsum]
  apply tsum_congr
  intro j
  simp only [heatPiece,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]

lemma HeatList.majorize (h : HeatList f X) (z : ℂ) (d : z ∈ rightPlane) :
    Summable (fun j => ‖heatPiece X j z‖) := by
  simp only [piece_price]
  exact (h.states d).summable

lemma HeatList.upper (h : HeatList f X) (z : ℂ) (d : z ∈ rightPlane) :
    ‖continuation X z‖ ≤ exp (f z.re) := by
  refine (norm_tsum_le_tsum_norm (h.majorize z d)).trans_eq ?_
  simp only [piece_price]
  exact (h.states d).tsum_eq

end
end YMCS.Torus.ShortTrace
