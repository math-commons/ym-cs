import WilsonFiner
/-!
# Squares of prescribed positive physical side throughout the refinement
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

open Forest.Fold (roomier)
variable {θ t s : ℝ} {l : ℕ+} {h j : ℕ}


def side (l : ℕ+) (h : ℕ) (s : ℝ) (n : ℕ) := ⌊s*((h:ℝ)*l.val^n)⌋₊

lemma ratio_le (l : ℕ+) (c : 0 < s) (g : 0 < h) (n : ℕ) :
    sideRatio l h n (side l h s n) ≤ s :=
  (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity))

lemma ratio_limit (d : 2 ≤ l.val) (g : 0 < h) (c : 0 < s) :
    Tendsto (fun n => sideRatio l h n (side l h s n)) atTop (𝓝 s) := by
  have p := (tendsto_pow_atTop_atTop_of_one_lt
    (show (1:ℝ) < l.val by exact_mod_cast (show 1 < l.val from d))).const_mul_atTop
      (show (0:ℝ) < h by positivity)
  have r := (tendsto_const_nhds (x:=s)).sub (tendsto_inv_atTop_zero.comp p)
  rw [sub_zero] at r
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le r tendsto_const_nhds ?_ (ratio_le l c g)
  intro n
  simp only [Function.comp_apply,sideRatio,side]
  have z : 0 < (h:ℝ)*l.val^n := by positivity
  rw [le_div_iff₀ z,sub_mul,inv_mul_cancel₀ z.ne']
  linarith only [Nat.lt_floor_add_one (s * ((h:ℝ)*l.val^n))]

lemma positive_side (d : 2 ≤ l.val) (g : 0 < h) (c : 0 < s) :
    ∀ᶠ n in atTop, 0 < side l h s n := by
  filter_upwards [(ratio_limit d g c).eventually (lt_mem_nhds c)] with n z
  by_contra! h
  simp only [sideRatio,Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_div,lt_self_iff_false] at z

def squareAt (l : ℕ+) (M : Shape) (h : ℕ) (s : ℝ) (n : ℕ) : Spatial (lattice l M n) :=
    boxSquare (lattice l M n) (side l h s n)

#print axioms side
#print axioms ratio_le
#print axioms ratio_limit
#print axioms positive_side
#print axioms squareAt
end YMCS.Torus.WilsonLoop.Profile
