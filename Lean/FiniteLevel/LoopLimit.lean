import LoopEstimate
/-!
# Bounded-perimeter balanced spatial contours have trivial unscaled limit
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop
open LatticePaths Vacuum
variable {N : Shape}

open YMCS.Marked.FiniteLevel.FiveBox
open SiteCut SiteCut.MomentCap

variable {W : ℕ → Shape} {β : ℕ → ℝ}

theorem microscopic (h : Refinement W β) (l : ℕ) (C : ∀ j, Spatial (W j)) (L : ℕ)
    (bound : ∀ᶠ j in atTop, (C j).word.length ≤ L)
    (bal : ∀ᶠ j in atTop, (C j).balanced) :
    Tendsto (fun j => expectation (β j) l (C j).value) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have r := ((radius_zero 0).comp h.grows).const_mul 2 |>.const_mul ((L:ℝ)^4)
  have t := (residue_zero.comp ((request_top 0).comp h.grows)).const_mul 4
  have z := r.add (t.mul_const ((2:ℝ)^L+1))
  simp only [mul_zero,zero_mul,add_zero,Function.comp_def] at z
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ z
  filter_upwards [bound,bal,ready h (l:ℤ) (le_refl 0)] with j p q a
  exact (C j).uniform q a p

lemma box_balanced (x : Bridge.Plane.Base N) (a b : ℕ) : (Spatial.box x a b).balanced := by
  rintro ⟨i,c⟩
  cases c <;> simp [Spatial.box,rectangle,forward,links,List.count_replicate]

lemma box_length (x : Bridge.Plane.Base N) (a b : ℕ) :
    (Spatial.box x a b).word.length = 2*(a+b) := by
  simp [Spatial.box,rectangle,forward]
  omega

theorem fixed_rectangle (h : Refinement W β) (l a b : ℕ) (x : ∀ j, Bridge.Plane.Base (W j)) :
    Tendsto (fun j => expectation (β j) l (Spatial.box (x j) a b).value) atTop (𝓝 1) :=
  microscopic h l (fun j => Spatial.box (x j) a b) (2*(a+b))
    (Eventually.of_forall fun _ => (box_length _ _ _).le)
    (Eventually.of_forall fun _ => box_balanced _ _ _)

#print axioms microscopic
#print axioms box_balanced
#print axioms box_length
#print axioms fixed_rectangle

end YMCS.Torus.WilsonLoop
