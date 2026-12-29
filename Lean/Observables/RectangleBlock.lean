import RectangleLine

/-!
# Removing the volume term uniformly at the initial shapes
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

structure Block (U : Ultrafilter ι) (G : ι → Box) (p : ℕ) (A D : ℝ)
    (v w : ι → ℝ) : Prop where
  trace : ∀ i, Trace (G i)
  order : 1/4 < A
  size : A ≤ D
  left : ∀ i, v i ∈ Set.Icc A D
  right : ∀ i, w i ∈ Set.Icc A D
  degree_pos : 0 < p
  small : ∀ i, score (fun t => G i t (v i) (w i)) p (1/4) < 1
  limit : Tendsto (fun i => score (fun t => G i t (v i) (w i)) p (1/4)) (U:Filter ι) (𝓝 0)

lemma Block.pos (h : Block U G p A D v v') : 0 < D :=
  lt_trans (by norm_num : (0:ℝ) < 1/4) (h.order.trans_le h.size)

lemma Block.dilate (h : Block U G p A D v v') (q : 1/2 < t) : D < t*(2*D) := by
  nlinarith only [mul_lt_mul_of_pos_right q h.pos]

lemma Block.bound (h : Block U G p A D v v') (i : ι)
    (q : 1/4 ≤ t) (m : v i ≤ x) (n : v' i ≤ y) (u : t ≤ L) (k : x ≤ L) (w : y ≤ L) :
    adjusted (G i) t x y ≤ ceiling A p * (L*L*L) := by
  have r := upper (h.trace i) h.order (h.left i).1 (h.right i).1 h.degree_pos (h.small i) q m n
  have o : (0:ℝ) < 1/4 := by norm_num
  have b := (o.trans h.order).le
  have j := b.trans ((h.left i).1.trans m)
  have z := b.trans ((h.right i).1.trans n)
  have l := (o.le.trans q).trans u
  have f : 0 ≤ ceiling A p := by
    have k := factor_pos h.order
    have d : 0 ≤ log (p:ℝ) := log_nonneg (by exact_mod_cast h.degree_pos)
    unfold ceiling
    positivity
  exact r.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul u k j l) w z (mul_nonneg l l)) f)

#print axioms Block.pos
#print axioms Block.dilate
#print axioms Block.bound

end YMCS.Five.Exterior.OneSquare.Rectangle
