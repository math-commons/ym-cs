import WOffsetHolder
import WOffsetKernel
/-! Physical lattice speeds in the two space directions and in time. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}

open Profile.Quadrature.Reconstruction
open scoped InnerProductSpace
variable {M : ℕ → Shape} {b₀ : ℕ → ℝ} {θ α γ s t r₀ c : ℝ}
    {X Y : ℕ → ℕ} {u d f : ℕ → ℤ} {v w : ∀ i, Plane.Base (M i)} {R : ℕ → ℤ}

def travel (M : ℕ → Shape) (f d : ℕ → ℤ) (c : ℝ) (i : ℕ) :=
  |((f i-d i:ℤ):ℝ)| / (c*span M i)

lemma travel_limit (l : Near (span M) atTop d s) (m : Near (span M) atTop f t)
    (c : ℝ) : Tendsto (travel M f d c) atTop (𝓝 (|t-s|/c)) := by
  unfold Near at l m
  refine (((m.sub l).abs).div_const c).congr fun i => ?_
  have e : (0:ℝ) < span M i := by exact_mod_cast (M i 2).pos
  rw [travel,Int.cast_sub,← sub_div,abs_div,abs_of_pos e,← div_mul_eq_div_div,mul_comm (span M i:ℝ)]

lemma travel_short (l : Near (span M) atTop d s) (m : Near (span M) atTop f t)
    (e : |t-s| < c) :
    ∀ᶠ i in atTop, |((f i-d i:ℤ):ℝ)| ≤ c*span M i := by
  unfold Near at l m
  filter_upwards [((m.sub l).abs).eventually (gt_mem_nhds e)] with i j
  have a : (0:ℝ) < span M i := by exact_mod_cast (M i 2).pos
  rw [← sub_div,abs_div,abs_of_pos a] at j
  rw [Int.cast_sub]
  exact ((div_lt_iff₀ a).mp j).le

lemma holderCost_pos (u : 0 < c) (v : θ < 1) : 0 < holderCost θ c := by
  have h : 0 < 1-θ := by linarith
  unfold holderCost charge modulus
  positivity

#print axioms travel_limit
#print axioms travel_short

end YMCS.Torus.WilsonLoop.Time.Separation
