import LoopTimeTileFixed
/-!
# Every fixed nonzero physical insertion stays out of a short forward interval
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Tile
open Bar (trace bound cycle peel)
variable {i j k : Axis} {c : Cut N} {m n l s : ℕ} {β : ℝ}

open YMCS.Marked.FiniteLevel.Flow
variable {I : Type} {G : Grid I} {f : Filter I} (d : G.Grows f)
    (e : ∀ i, G.beta i = 4 / G.mesh i)

lemma wrap (z : ℤ) (r : ℕ) (h : z < (N 2).val) (y : (r:ℤ) < z + (N 2).val)
    (q : z < 0 ∨ (r:ℤ) < z) : r+1 ≤ (z:Stamp N).val := by
  have a := ZMod.val_intCast (n:=(N 2).val) z
  rcases q with x|x
  · have u : z % (N 2).val = z + (N 2).val := by
      rw [← Int.add_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [u] at a
    omega
  rw [Int.emod_eq_of_lt (by omega) h] at a
  omega

lemma depth (t x : ℝ) (u : 0 < t) (v : 0 < x) :
    t * (Strips.depth (4 / t) x:ℝ) ≤ x/2 + t := by
  rw [Strips.depth,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
  refine add_le_add_left ?_ _
  calc
    _ ≤ t * (4 / t * x / 8) :=
      mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) u.le
    _ = _ := by field_simp;ring

include d e
lemma delayed {x t : ℝ} (v : 0 < x) (w : x ≤ |t|) :
    ∀ᶠ i in f, Strips.depth (G.beta i) x + 1 ≤
      (G.round i t : Stamp (G.box i)).val := by
  have m : Tendsto (fun i => G.mesh i * (G.round i t:ℝ)) f (𝓝 t) :=
    d.rounded _ tendsto_const_nhds
  filter_upwards [d.pos,d.fine.eventually_lt_const (show 0 < x/8 by positivity),
    d.long.eventually (eventually_gt_atTop (2*|t|+x)),m.eventually_lt_const
      (show t < t+x/8 by linarith),m.eventually_const_lt (show t-x/8 < t by linarith)]
    with i j h y a b
  have z := depth (G.mesh i) x j v
  rw [← e] at z
  unfold Grid.period at y
  have s := le_abs_self t
  have r := neg_le_abs t
  apply wrap
  · have p : (G.round i t:ℝ) < ((G.box i 2).val:ℝ) :=
      (mul_lt_mul_iff_right₀ j).mp (by linarith)
    exact_mod_cast p
  · have p : (Strips.depth (G.beta i) x:ℝ) < G.round i t + ((G.box i 2).val:ℝ) :=
      (mul_lt_mul_iff_right₀ j).mp (by rw [mul_add];linarith)
    exact_mod_cast p
  rcases le_total 0 t with k|k
  · rw [abs_of_nonneg k] at w
    have p : (Strips.depth (G.beta i) x:ℝ) < (G.round i t:ℝ) :=
      (mul_lt_mul_iff_right₀ j).mp (by linarith)
    right;exact_mod_cast p
  rw [abs_of_nonpos k] at w
  have p : (G.round i t:ℝ) < 0 := (mul_lt_mul_iff_right₀ j).mp (by rw [mul_zero];linarith)
  left;exact_mod_cast p

end Tile

#print axioms Tile.wrap
#print axioms Tile.depth
#print axioms Tile.delayed

end YMCS.Torus.WilsonLoop.Time
