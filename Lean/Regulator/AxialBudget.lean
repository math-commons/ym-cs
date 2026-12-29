import AxialDecay
open Matrix Filter Finset
open scoped Matrix.Norms.L2Operator Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison YMCS.LatticePaths
noncomputable section
variable {M : Shape} {K R : ℕ} {U V : Field M} {δ r ε : ℝ}
namespace Fold
variable {w : ℕ → ℝ} {x : Site M} {f : Field M → ℂ}

def multiplier (j : ℕ) :=
  ((6*(j+1):ℕ):ℝ)^2 * (4*(2*((6*(j+1)+2:ℕ):ℝ)+1)^3)

def loading (w : ℕ → ℝ) (R : ℕ) := ∑ j ∈ range R, w j * multiplier j

theorem term_sum (w : ℕ → ℝ) (U : Field M) (j : ℕ) :
    (∑ x, term w U x j) = w j * multiplier j * energy U := by
  simp only [term,radius,mul_pow,Real.sq_sqrt (cost_nn _ _ _),← mul_sum,cost_sum,multiplier]
  ring

variable {C : ℝ} {g : Site M → Field M → ℂ}

/-- The sum is independent of the choices of local frames made in the proof.
Only a fifth polynomial moment enters the energy coefficient. -/
theorem sum_layers (e : ∀ x, Layers (g x) x r R w) (p : 0 < r)
    (m : Small r U) (u : roomier M R) (h : ∀ j, 0 ≤ w j) (k : loading w R ≤ C) :
    ‖∑ x, g x U‖ ≤ C*energy U + count M*(w R*r^2) := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => (e i).point p m u h)).trans ?_)
  rw [sum_add_distrib,sum_comm,sum_const,card_univ,nsmul_eq_mul]
  simp_rw [term_sum]
  rw [← sum_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_right k (energy_nonneg U)) _

structure LocalSum (F : Field M → ℂ) (r C : ℝ) (R : ℕ) (w : ℕ → ℝ) where
  g : Site M → Field M → ℂ
  equal : ∀ V, Small r V → F V = ∑ x, g x V
  layers : ∀ x, Layers (g x) x r R w
  positive : 0 < r
  shape : roomier M R
  weight : ∀ j, 0 ≤ w j
  budget : loading w R ≤ C

variable {F : Field M → ℂ}

theorem LocalSum.estimate (e : LocalSum F r C R w) (m : Small r U) :
    ‖F U‖ ≤ C*energy U + count M*(w R*r^2) := by
  rw [e.equal _ m]
  exact sum_layers e.layers e.positive m e.shape e.weight e.budget
end Fold

end
end YMCS.Torus.Vacuum.Forest
