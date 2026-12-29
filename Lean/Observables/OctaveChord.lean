import OctaveScales

/-!
# Near linearity from the short and long ends on a single square
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.SquareSequence
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
open Band
variable {l d : ℕ} {S : ℝ}
variable {B C D e b u v w : ℝ}
variable {Y A : ℕ → ℝ}

def residual (F : Box) (d : ℕ) (t u : ℝ) :=
  F (u*t) t t - log d - u*level F d t

def Straight (F : Box) (d : ℕ) (t e : ℝ) :=
  ∀ u : ℝ, 1/4 ≤ u → u ≤ 4 → |residual F d t u| ≤ e

lemma chord (a : Trace F) (h : 0 < t) (i : 0 < x) (j : 0 < y)
    (p : 0 < u) (g : u < w) (l : u ≤ v) (r : v ≤ w) :
    (w-u)*F (v*t) x y ≤ (w-v)*F (u*t) x y + (v-u)*F (w*t) x y := by
  have o := p.trans g
  have m := sub_pos.mpr g
  have k := (a.convex i j).2
    (show u*t ∈ Set.Ioi (0:ℝ) from mul_pos p h)
    (show w*t ∈ Set.Ioi (0:ℝ) from mul_pos o h)
    (show 0 ≤ (w-v)/(w-u) from div_nonneg (sub_nonneg.mpr r) m.le)
    (show 0 ≤ (v-u)/(w-u) from div_nonneg (sub_nonneg.mpr l) m.le)
    (by field_simp;ring)
  simp only [smul_eq_mul] at k
  rw [show (w-v)/(w-u)*(u*t)+(v-u)/(w-u)*(w*t)=v*t by field_simp;ring] at k
  refine (mul_le_mul_of_nonneg_left k m.le).trans_eq ?_
  field_simp

lemma residual_chord (a : Trace F) (h : 0 < t) (d : ℕ)
    (p : 0 < u) (g : u < w) (l : u ≤ v) (r : v ≤ w) :
    (w-u)*residual F d t v ≤ (w-v)*residual F d t u + (v-u)*residual F d t w := by
  unfold residual
  linarith only [chord a h h h p g l r]

lemma straight (a : Trace F) (h : 0 < t) (p : 0 ≤ e)
    (l : residual F d t (1/4) ≤ e) (r : residual F d t 4 ≤ e) :
    Straight F d t (4*e) := by
  intro u i j
  have z : residual F d t 1 = 0 := by simp [residual,level]
  have m := residual_chord a h d (by norm_num) (by norm_num) i j
  rw [abs_le]
  constructor
  · rcases le_total 1 u with k|k
    · have b := residual_chord a h d (by norm_num : (0:ℝ)<1/4)
        (by linarith only [k]) (by norm_num) k
      rw [z] at b
      linarith only [b,mul_le_mul_of_nonneg_left l (sub_nonneg.mpr k),
        mul_le_mul_of_nonneg_right j p]
    have b := residual_chord a h d (by linarith only [i] : 0 < u)
      (by linarith only [k]) k (by norm_num : (1:ℝ) ≤ 4)
    rw [z] at b
    linarith only [b,mul_le_mul_of_nonneg_left r (sub_nonneg.mpr k),
      mul_le_mul_of_nonneg_right i p,p]
  linarith only [m,p,mul_le_mul_of_nonneg_left l (sub_nonneg.mpr j),
    mul_le_mul_of_nonneg_left r (sub_nonneg.mpr i)]

#print axioms chord
#print axioms residual_chord
#print axioms straight

end YMCS.Five.Exterior.Slab.SquareSequence
