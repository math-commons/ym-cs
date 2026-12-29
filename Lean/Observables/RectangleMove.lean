import RectangleCross

/-!
# Propagating the exterior zero to a square in two steps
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

lemma Block.rightward (h : Block U G p A D v v')
    (i : ∀ j, v j ≤ w₀ j) (k : ∀ j, w₀ j ≤ 4*D)
    (g : Vanish U G p D v w₀) :
    Vanish U G p D (fun _ => 4*D) w₀ := by
  have d := h.pos
  have f := h.order.trans_le h.size
  have e : 4*D ∈ arc (4*D+1) := ⟨by linarith,lt_add_one _⟩
  have r : D < 4*D+1 := by linarith
  intro t b
  simpa only [Vanish,cross,Rectangle.row,wedge,mul_assoc] using
    (move_start (p:=p) (h.row i k) h.order r h.left
      (by simpa only [Vanish,cross,Rectangle.row,wedge,mul_assoc] using g) b e)

lemma Block.upward (h : Block U G p A D v v')
    (i : ∀ j, v' j ≤ w₀ j) (k : ∀ j, w₀ j ≤ 4*D)
    (g : Vanish U G p D w₀ v') :
    Vanish U G p D w₀ (fun _ => 4*D) := by
  have d := h.pos
  have f := h.order.trans_le h.size
  have e : 4*D ∈ arc (4*D+1) := ⟨by linarith,lt_add_one _⟩
  have r : D < 4*D+1 := by linarith
  intro t b
  simpa only [Vanish,cross,Rectangle.col,wedge,mul_assoc] using
    (move_start (p:=p) (h.col i k) h.order r h.right
      (by simpa only [Vanish,cross,Rectangle.col,wedge,mul_assoc] using g) b e)

theorem Block.square (h : Block U G p A D v v')
    (b : (∀ i, v i ≤ v' i) ∨ (∀ i, v' i ≤ v i)) :
    Vanish U G p D (fun _ => 4*D) (fun _ => 4*D) := by
  have l : D ≤ 4*D := by linarith [h.pos]
  have x j := (h.left j).2.trans l
  have y j := (h.right j).2.trans l
  rcases b with b|b
  · exact h.upward y (fun _ => le_rfl) (h.rightward b y h.cold)
  exact h.rightward x (fun _ => le_rfl) (h.upward b x h.cold)

#print axioms Block.rightward
#print axioms Block.upward
#print axioms Block.square

end YMCS.Five.Exterior.OneSquare.Rectangle
