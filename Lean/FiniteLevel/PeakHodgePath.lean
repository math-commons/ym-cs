import PeakHodgeRows
/-!
# A signed word at the identity is a controlled translation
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
variable {A₀ : (Axis → Uniform M) → Uniform M} {T₀ : α → (Axis → Uniform M) → Uniform M} {E : ℝ}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)}
variable {k₀ : List (Tap Axis)} {paths : Axis → List (Tap Axis)}

def blank (M : Shape) : Field M := fun _ => 1

lemma blank_at (M : Shape) (i : Axis) (w : Uniform M) :
    direct (blank M) i w = slide (Prediction.d M i) w := by
  funext x
  rw [direct_at]
  exact adj_one _

lemma blank_back (M : Shape) (i : Axis) (w : Uniform M) :
    (direct (blank M) i).symm w = slide (-Prediction.d M i) w := by
  apply (direct (blank M) i).injective
  rw [LinearIsometryEquiv.apply_symm_apply,blank_at]
  funext x
  rw [slide,slide,add_neg_cancel_right]

lemma slide_add (x y : Site M) (w : Uniform M) :
    slide x (slide y w) = slide (x+y) w := by
  funext z
  rw [slide,slide,add_assoc,slide]

theorem flat_path (M : Shape) (hh : 0 < h) (p : List (Axis × Bool)) :
    ∃ x : Site M, Hops h (h*(p.length+1)) x ∧
      ∀ w, along (direct (blank M)) p w = slide x w := by
  induction p with
  | nil =>
    refine ⟨0,by simpa using hops_zero M hh,?_⟩
    intro w
    funext x
    simp [along,slide]
  | cons a p ih =>
    obtain ⟨x,e,v⟩ := ih
    obtain ⟨i,d⟩ := a
    have f : h*(((i,d)::p).length+1) = h + h*(p.length+1) := by
      rw [List.length_cons]
      push_cast
      ring
    rw [f]
    cases d
    · refine ⟨_,(hops_step M hh i).add e,?_⟩
      intro w
      change direct (blank M) i (along _ p w) = _
      rw [v,blank_at,slide_add]
    refine ⟨_,(hops_step M hh i).neg.add e,?_⟩
    intro w
    change (direct (blank M) i).symm (along _ p w) = _
    rw [v,blank_back,slide_add]

#print axioms flat_path

end YMCS.Peak.Lattice
