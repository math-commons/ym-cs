import PeakBallNorm
/-!
# Backward translation enlarges the ball by the physical path length
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
variable {V : Axis → Sections M} {δ m : ℝ}
variable {n : ℕ} {t q l : ℝ} {J : Uniform M →ₗ[ℝ] Uniform M} {W : Axis → Uniform M}
open YMCS.Torus.Prediction
variable {F : Axis → Uniform M} {χ ζ : Site M → ℝ} {p : ℝ} {v₀ : Uniform M}
variable {R L s a : ℝ} {ρ : Site M → ℝ} {C : ℝ → Uniform M → ℝ}
variable {A T : Finset (Site M)} {ω : List Axis}
variable {N k u : ℕ}
variable {o : Site M} {d₀ : ℝ}
variable {K G : ℝ} {w : Uniform M}
variable {α β : Type} [Fintype α] [Fintype β]
variable {z D₀ : ℝ} {u : Uniform M}

lemma local_translate (hh : 0 < h) (o y : Site M) (w : Uniform M)
    (e : ∀ x, radius h o x ≤ r → radius h o (x+y) ≤ s) :
    localNorm h o r (slide y w) ≤ localNorm h o s w := by
  apply (sq_le_sq₀ (local_nonneg hh _ _ _) (local_nonneg hh _ _ _)).mp
  rw [physical_sq hh,physical_sq hh]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have sub : (zone (radius h o) r).image (fun x => x+y) ⊆ zone (radius h o) s := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _,e x (mem_filter.mp hx).2⟩
  have a := sum_le_sum_of_subset_of_nonneg (f:=fun u => ‖w u‖^2) sub
    (fun _ _ _ => sq_nonneg _)
  rw [sum_image (add_left_injective y).injOn] at a
  exact a

lemma Reach.back (e : Reach h s y) (hh : 0 < h) (o : Site M) (r : ℝ) (w : Uniform M) :
    localNorm h o r (slide (-y) w) ≤ localNorm h o (r+s) w := by
  obtain ⟨z,rfl,a⟩ := e
  refine local_translate hh o _ _ fun x hx => ?_
  rw [← sub_eq_add_neg]
  exact ((radius_radial hh o).begin_le x z).trans (add_le_add hx a)

lemma local_sub (hh : 0 < h) (o : Site M) (r : ℝ) (w u : Uniform M) :
    localNorm h o r (w-u) ≤ localNorm h o r w + localNorm h o r u := by
  rw [sub_eq_add_neg,← local_neg h o r u]
  exact local_add hh _ _ _ _

#print axioms Reach.back
#print axioms local_sub

end YMCS.Peak.Lattice
