import RectangleZero

/-!
# Heat lines for both orientations of a moving rectangle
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

def row (G : ι → Box) (D : ℝ) (w : ι → ℝ) :=
  fun i t x => adjusted (G i) (t*(2*D)) x (w i)

def col (G : ι → Box) (D : ℝ) (w : ι → ℝ) :=
  fun i t y => adjusted (G i) (t*(2*D)) (w i) y

lemma Block.row (h : Block U G p A D v v')
    (i : ∀ j, v j ≤ w₀ j) (k : ∀ j, w₀ j ≤ 4*D) :
    Lines U (4*D+1) (Rectangle.row G D w₀) := by
  have d := h.pos
  have z := mul_pos two_pos d
  have r := lt_trans (by norm_num : (0:ℝ) < 1/4) h.order
  have f j := adjusted_trace (h.trace j)
  have u j := r.trans_le ((h.left j).1.trans (i j))
  constructor
  · intro j x b
    exact ⟨_,dilation ((f j).lists b (u j)).choose_spec z⟩
  · intro j t b
    obtain ⟨X,a⟩ := (f j).lists (u j) (mul_pos b z)
    refine ⟨X,a.1,a.2.1,fun s g => ?_⟩
    rw [Rectangle.row,← (f j).turn g (u j) (mul_pos b z)]
    exact a.2.2 _ g
  intro t b
  let M := max (4*D+1) (t*(2*D))
  refine ⟨ceiling A p * (M*M*M),Eventually.of_forall fun j x a => ?_⟩
  have o : 0 < x := lt_trans (by norm_num : (0:ℝ) < 1/4) a.1
  have l := (h.right j).2.trans (h.dilate b).le
  have p := d.trans (h.dilate b)
  rw [Rectangle.row,← (f j).turn o (u j) p]
  exact h.bound j a.1.le (i j) l (a.2.le.trans (le_max_left _ _))
    (((k j).trans (lt_add_one _).le).trans (le_max_left _ _)) (le_max_right _ _)

lemma Block.col (h : Block U G p A D v v')
    (i : ∀ j, v' j ≤ w₀ j) (k : ∀ j, w₀ j ≤ 4*D) :
    Lines U (4*D+1) (Rectangle.col G D w₀) := by
  have d := h.pos
  have z := mul_pos two_pos d
  have r := lt_trans (by norm_num : (0:ℝ) < 1/4) h.order
  have f j := adjusted_trace (h.trace j)
  have u j := r.trans_le ((h.right j).1.trans (i j))
  constructor
  · intro j y b
    exact ⟨_,dilation ((f j).lists (u j) b).choose_spec z⟩
  · intro j t b
    obtain ⟨X,a⟩ := (f j).lists (mul_pos b z) (u j)
    refine ⟨X,a.1,a.2.1,fun s g => ?_⟩
    rw [Rectangle.col,(f j).turn (mul_pos b z) (u j) g]
    exact a.2.2 _ g
  intro t b
  let M := max (4*D+1) (t*(2*D))
  refine ⟨ceiling A p * (M*M*M),Eventually.of_forall fun j x a => ?_⟩
  have o : 0 < x := lt_trans (by norm_num : (0:ℝ) < 1/4) a.1
  have l := (h.left j).2.trans (h.dilate b).le
  have p := d.trans (h.dilate b)
  rw [Rectangle.col,(f j).turn p (u j) o]
  exact h.bound j a.1.le l (i j) (a.2.le.trans (le_max_left _ _))
    (le_max_right _ _) (((k j).trans (lt_add_one _).le).trans (le_max_left _ _))

#print axioms Block.row
#print axioms Block.col

end YMCS.Five.Exterior.OneSquare.Rectangle
