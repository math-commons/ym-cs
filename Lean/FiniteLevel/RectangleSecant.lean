import RectanglePair
/-!
# A single line supports the power function on both parts of the spectrum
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
def rise (a b p : ℝ) :=
  ((1-p)^(b-1)-p^(b-1))/((1-p)^(a-1)-p^(a-1))

def offset (a b p : ℝ) := p^(b-1)-rise a b p * p^(a-1)

lemma rise_pos (m : Small p) (e : 1 < a) (j : 1 < b) : 0 < rise a b p :=
  div_pos (sub_pos.mpr (rpow_lt_rpow m.1 m.lt (sub_pos.mpr j)))
    (sub_pos.mpr (rpow_lt_rpow m.1 m.lt (sub_pos.mpr e)))

lemma right_end (m : Small p) (e : 1 < a) (b : ℝ) :
    rise a b p * (1-p)^(a-1)+offset a b p = (1-p)^(b-1) := by
  have y := div_mul_cancel₀ ((1-p)^(b-1)-p^(b-1))
    (sub_pos.mpr (rpow_lt_rpow m.1 m.lt (sub_pos.mpr e))).ne'
  unfold offset rise
  linarith only [y]

lemma line_sum (m : Small p) (e : 1 < a) (j : 1 < b) :
    rise a b p * pair a p + offset a b p = pair b p := by
  have t : rise a b p * p^(a-1)+offset a b p = p^(b-1) := by unfold offset;ring
  rw [pair,pair,break_power m.1 e.le,break_power m.rest.le e.le,
    break_power m.1 j.le,break_power m.rest.le j.le,rpow_one,rpow_one]
  linarith only [congrArg (fun u : ℝ => u*p) t,congrArg (fun u : ℝ => u*(1-p)) (right_end m e b)]

lemma ray (g : 0 ≤ x) (e : 1 < a) (b : ℝ) :
    (x^(a-1))^((b-1)/(a-1)) = x^(b-1) := by
  rw [← rpow_mul g,mul_div_cancel₀ _ (sub_pos.mpr e).ne']

lemma upper_side (m : Small p) (e : 1 < a) (j : a ≤ b) (g : 0 ≤ x)
    (r : x ≤ p ∨ 1-p ≤ x) :
    rise a b p * x^(a-1)+offset a b p ≤ x^(b-1) := by
  have h := convexOn_rpow (show 1 ≤ (b-1)/(a-1) by
    rw [le_div_iff₀ (sub_pos.mpr e)];linarith)
  have i := rpow_lt_rpow m.1 m.lt (sub_pos.mpr e)
  have d := rpow_nonneg g (a-1)
  rcases r with v|v
  · rcases v.eq_or_lt with t|t
    · subst x;unfold offset;linarith
    have z := rpow_lt_rpow g t (sub_pos.mpr e)
    have f := h.slope_mono_adjacent d (rpow_nonneg m.rest.le _) z i
    rw [ray m.1 e,ray g e,ray m.rest.le e] at f
    rw [div_le_iff₀ (sub_pos.mpr z)] at f
    change _ ≤ rise a b p * _ at f
    unfold offset
    linarith only [f]
  rcases v.eq_or_lt with t|t
  · rw [← t,right_end m e]
  have z := rpow_lt_rpow m.rest.le t (sub_pos.mpr e)
  have f := h.slope_mono_adjacent (rpow_nonneg m.1 _) d i z
  rw [ray m.1 e,ray g e,ray m.rest.le e] at f
  rw [le_div_iff₀ (sub_pos.mpr z)] at f
  change rise a b p * _ ≤ _ at f
  linarith only [f,right_end m e b]

#print axioms rise_pos
#print axioms right_end
#print axioms line_sum
#print axioms ray
#print axioms upper_side
end YMCS.Marked.FiniteLevel.Rectangle
