import PeakBallBack
/-!
# Local first differences along any pair of signed paths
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

def Gradient (w : Uniform M) (o : Site M) (h R b : ℝ) :=
  ∀ i, localNorm h o R (jump (Prediction.d M i) w) ≤ h*b

lemma jump_step (w : Uniform M) (i : Axis) (y : Site M) :
    jump (Prediction.d M i + y) w =
      slide (Prediction.d M i) (jump y w) + jump (Prediction.d M i) w := by
  funext x
  rw [Pi.add_apply,slide,jump,jump,jump,← add_assoc]
  abel

lemma Gradient.along (g : Gradient w o h R b) (hh : 0 < h) (ω : List Axis)
    (a : r+ω.length*h ≤ R) :
    localNorm h o r (jump (offset M ω) w) ≤ ω.length*h*b := by
  induction ω generalizing r with
  | nil =>
    have e : jump (0:Site M) w = 0 := by funext x; simp [jump]
    simp [offset,e,localNorm,fieldL2]
  | cons i z ih =>
    rw [List.length_cons] at a
    push_cast at a
    have v := ih (r:=r+h) (by linarith only [a])
    have d : r ≤ R := by
      linarith only [a,hh,show 0 ≤ z.length*h by positivity]
    rw [offset,jump_step,List.length_cons]
    refine (local_add hh _ _ _ _).trans ((add_le_add ((local_step hh _ _ _ _).trans v)
      ((local_order hh _ d _).trans (g i))).trans_eq ?_)
    push_cast
    ring

lemma Reach.jump_le (e : Reach h s y) (hh : 0 < h) (hb : 0 ≤ b)
    (g : Gradient w o h R b) (a : r+s ≤ R) :
    localNorm h o r (jump y w) ≤ s*b := by
  obtain ⟨z,rfl,p⟩ := e
  exact (g.along hh z ((add_le_add le_rfl p).trans a)).trans (mul_le_mul_of_nonneg_right p hb)

theorem Hops.jump_le (e : Hops h s y) (hh : 0 < h) (hb : 0 ≤ b)
    (g : Gradient w o h R b) (a : r+2*s ≤ R) :
    localNorm h o r (jump y w) ≤ 2*s*b := by
  obtain ⟨u,v,zu,zv,rfl⟩ := e
  have eq : jump (u-v) w = slide (-v) (jump u w - jump v w) := by
    funext x
    rw [slide,Pi.sub_apply,jump,jump,jump,show x + -v + v = x by abel,
      show x + -v+u=x+(u-v) by abel]
    abel
  rw [eq]
  have d : r+s+s ≤ R := by linarith
  exact (zv.back hh _ _ _).trans ((local_sub hh _ _ _ _).trans
    ((add_le_add (zu.jump_le hh hb g d) (zv.jump_le hh hb g d)).trans_eq (by ring)))

#print axioms Gradient.along
#print axioms Hops.jump_le

end YMCS.Peak.Lattice
