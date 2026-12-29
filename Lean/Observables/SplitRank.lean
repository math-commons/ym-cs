import SplitPass

/-!
# Removing the reference subtraction from the unmarked counts
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Band
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l : ℕ} {S : ℝ}
variable {d : ℕ}
variable {W : ℕ → ℝ} {B C D e b : ℝ}
variable {b₀ : ℕ → ℝ}
open Strip.Cutoff Integrated
variable {β w : ℕ → ℝ}
variable {u J : ℝ}

lemma cost_relative (P : Period → ℝ) (d : ℕ) (t x y : ℝ) :
    cost (Stress.rect (relative P 1)) d t x y = cost (Stress.rect P) d t x y := by
  have w (r : ℝ) : massVol (ObservationGrid.cell r x y) = r*x*y := rfl
  simp only [cost,Stress.rect,relative,slide,w]
  ring

lemma Stair.raw (v : Stair (Stress.rect (relative P 1)) d t J ε) :
    Stair (Stress.rect P) d t J ε := by
  refine ⟨v.rank,v.pos,v.growth,v.overhead,v.budget,v.small,?_,?_⟩
  · rw [mainCost,← cost_relative]
    exact v.seed
  intro n
  constructor
  · rw [← cost_relative]
    exact (v.guard n).first
  rw [← cost_relative]
  exact (v.guard n).second

lemma ranked_scalar (w : Ranked l d α) : ThermalBound.Scalar l d := by
  obtain ⟨p,j,⟨P,z,f,g⟩,_⟩ := w
  exact ⟨_,_,d,_,f,p,le_rfl,half_pos j,g _ (half_pos j) (half_lt_self j)⟩

#print axioms cost_relative
#print axioms Stair.raw
#print axioms ranked_scalar

end YMCS.Five.Exterior.Slab.Band
