import RectangleResult
/-!
# One-shape physical gap tests at odds 7/50 and 71/500
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Rectangle
open Torus Torus.ShortTrace Torus.ObservationGrid
open Five Five.Exterior Five.Exterior.LimitRank Five.Exterior.Slab InfiniteBox
open Stress.Time (share scale_list tail_power)
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
variable {l d : ℕ} {S : ℝ}
variable {a b c h p q r u v w : ℝ}

theorem fine_physical (j : 0 < S) (p : 0 < R) (b : Input l S R (500/571)) :
    ∃ μ, 1/(520*R) < μ ∧ Certified l μ := by
  refine ⟨_,?_,fine_test.apply j p (r:=500/571) (by norm_num) b⟩
  convert fine_test.mass p fine_scale using 1
  norm_num

theorem quick_physical (j : 0 < S) (p : 0 < R) (b : Input l S R (50/57)) :
    ∃ μ, 1/(70*R) < μ ∧ Certified l μ := by
  refine ⟨_,?_,quick_test.apply j p (r:=50/57) (by norm_num) b⟩
  convert quick_test.mass p quick_scale using 1
  norm_num

theorem simple_physical (j : 0 < S) (p : 0 < R) (b : Input l S R (22/25)) :
    ∃ μ, 1/(220*R) < μ ∧ Certified l μ := by
  refine ⟨_,?_,simple.apply j p (r:=22/25) (by norm_num) b⟩
  convert simple.mass p simple_scale using 1
  norm_num

theorem copies_physical (a : Candidate 1 l P) (p : 0 < d)
    (h : Copies (Stress.rect (relative P 1)) d) (c : 0 < R)
    (j : 500/571 ≤ (d:ℝ) * purity (box P R) 2 2) :
    ∃ μ, 1/(520*R) < μ ∧ Ranked l d μ := by
  refine ⟨_,?_,fine_test.copies a p h c (by linarith only [j])⟩
  convert fine_test.mass c fine_scale using 1
  norm_num

#print axioms fine_physical
#print axioms quick_physical
#print axioms simple_physical
#print axioms copies_physical
end YMCS.Marked.FiniteLevel.Rectangle
