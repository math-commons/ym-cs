import PeakHodgeCorrect
/-!
# A mixed exact-field identity for a single direction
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

def flatCurl (F : Axis → Uniform M) (i j : Axis) :=
  deltaStar i (F j) - deltaStar j (F i)

lemma pair_sub_left (h : ℝ) (w u v : Uniform M) :
    pair h (w-u) v = pair h w v - pair h u v := by
  rw [pair,map_sub,inner_sub_left]
  rfl

lemma pair_sub_right (h : ℝ) (w u v : Uniform M) :
    pair h w (u-v) = pair h w u - pair h w v := by
  rw [pair,map_sub,inner_sub_right]
  rfl

lemma pair_channel (h : ℝ) (F : Axis → Uniform M) (v : Uniform M) :
    pair h (channel F) v = ∑ j, pair h (delta j (F j)) v := by
  rw [pair,channel,map_sum,sum_inner]
  rfl

theorem exact_identity (h : ℝ) (F W : Axis → Uniform M) (i : Axis) :
    ∑ j, pair h (corrected i F j) (delta i (W j)) =
    ∑ j, pair h (deltaStar i (F j)) (flatCurl W i j) := by
  have bit (j : Axis) :
      pair h (if j=i then channel F else 0) (delta i (W j)) =
      if j=i then pair h (channel F) (delta i (W i)) else 0 := by
    split
    · subst j; rfl
    · simp [pair]
  simp only [correction_at,pair_sub_left,bit,sum_sub_distrib,sum_ite_eq',
    mem_univ,if_true,pair_channel,flatCurl,pair_sub_right,flat_pair]

#print axioms exact_identity

end YMCS.Peak.Lattice
