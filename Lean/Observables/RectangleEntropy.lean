import RectanglePopulation

/-!
# Rényi entropy and the two-temperature chord
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Rectangle
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N V u B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

open Slab.AlongTime.Pressure
open LimitRank (dens)
variable {A D H K a c : ℝ} {G : ι → Box} {v v' : ι → ℝ}

variable {w₀ : ι → ℝ}

def renyi (f : ℝ → ℝ) (a b : ℝ) := (b*f a - a*f b)/(b-a)

lemma shift (f : ℝ → ℝ) (a b z : ℝ) :
    renyi (fun t => f t + t*z) a b = renyi f a b := by
  unfold renyi
  ring

lemma doubling (f : ℝ → ℝ) (u : 0 < a) :
    renyi f a (2*a) = 2*f a - f (2*a) := by
  unfold renyi
  rw [show 2*a-a = a by ring]
  field_simp

lemma convex (w : HeatList f X) (u : 0 < a) (h : a < b) (v : b ≤ 1) :
    (1-a)*f b ≤ (1-b)*f a + (b-a)*f 1 := by
  have o : 0 < 1-a := sub_pos.mpr (h.trans_le v)
  have i := div_nonneg (sub_nonneg.mpr v) o.le
  have j := div_nonneg (sub_nonneg.mpr h.le) o.le
  have q := (heat_convex w).2 (show a ∈ Set.Ioi 0 from u)
    (show (1:ℝ) ∈ Set.Ioi 0 from (one_pos : (0:ℝ) < 1)) i j (by field_simp;ring)
  simp only [smul_eq_mul] at q
  rw [show (1-b)/(1-a)*a+(b-a)/(1-a)*1=b by field_simp;ring] at q
  field_simp at q
  linarith only [q]

theorem chord (w : HeatList f X) (u : 0 < a) (h : a < b) (v : b ≤ 1) :
    f a - a*f 1 ≤ (1-a)*renyi f a b := by
  have i := mul_le_mul_of_nonneg_left (convex w u h v) u.le
  have o := sub_pos.mpr h
  rw [renyi,← mul_div_assoc,le_div_iff₀ o]
  linarith only [i]

#print axioms shift
#print axioms doubling
#print axioms convex
#print axioms chord

end YMCS.Five.Exterior.OneSquare.Rectangle
