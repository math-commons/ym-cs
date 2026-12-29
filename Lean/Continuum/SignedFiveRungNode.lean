import SignedFiveRungGrid
/-! Choose the first site of a complete block and retain the integer lift of each coordinate. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {ε w : ℝ} {X : Samples n}

variable {ι : Type} {G₁ : Filter ι} {Q : ι → Mesh 1} {u₁ : ι → ℝ}

open MarkFlow
variable {o : ℕ+} {θ φ τ : ℝ} {z : ℂ}

variable {δ : ℝ} {P : Mesh 1 → Prop} {Y₁ : ι → ℝ → ℂ}

variable {G₂ : Filter ι} {H : ι → ι} {T U : ι → ℂ}

variable {R R₁ : Selection}

variable {A : ℕ → Mesh 1} {D₀ : ℕ → ℝ}

def coarsePlace (K : ℕ) (x : ℝ) := ⌊Int.fract x * K⌋₊

lemma place_lt (x : ℝ) (u₀ : 0 < m) : coarsePlace m x < m := by
  have y : (0:ℝ) < m := by exact_mod_cast u₀
  have g₀ := Nat.floor_le (mul_nonneg (Int.fract_nonneg x) y.le)
  have z := g₀.trans_lt (mul_lt_of_lt_one_left y (Int.fract_lt_one x))
  exact_mod_cast z

lemma place_close (x : ℝ) (u₀ : 0 < m) :
    |(coarsePlace m x:ℝ)/m + ⌊x⌋ - x| ≤ 1/(m:ℝ) := by
  have y : (0:ℝ) < m := by exact_mod_cast u₀
  have g₀ := Nat.floor_le (mul_nonneg (Int.fract_nonneg x) y.le)
  rw [add_sub_assoc,← neg_sub,← sub_eq_add_neg,← Int.fract,coarsePlace,
    abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ y).mpr g₀)),neg_sub,sub_le_iff_le_add,
    ← add_div,le_div_iff₀ y]
  linarith [Nat.lt_floor_add_one (Int.fract x * m)]

def rungNode (o : ℕ+) (θ : ℝ) (d : ℕ) (t x : ℝ) : ZMod (rungSide o θ d t).val :=
  ((rungBlock o θ d * coarsePlace (coarseCount o θ d t) x : ℕ) : ZMod (rungSide o θ d t).val)

lemma rung_val (o : ℕ+) (θ : ℝ) (d : ℕ) (t x : ℝ) :
    (rungNode o θ d t x).val = rungBlock o θ d * coarsePlace (coarseCount o θ d t) x := by
  refine ZMod.val_natCast_of_lt ?_
  exact Nat.mul_lt_mul_of_pos_left
    (place_lt x (lt_of_lt_of_le (by decide) (coarse_ge o θ d t))) (rung_pos o θ d)

lemma rung_fraction (o : ℕ+) (θ : ℝ) (d : ℕ) (t x : ℝ) :
    ((rungNode o θ d t x).val:ℝ)/(rungSide o θ d t).val =
      (coarsePlace (coarseCount o θ d t) x:ℝ)/coarseCount o θ d t := by
  have a : (rungBlock o θ d:ℝ) ≠ 0 := by exact_mod_cast (rung_pos o θ d).ne'
  rw [rung_val,show (rungSide o θ d t).val = rungBlock o θ d * coarseCount o θ d t from rfl]
  simp only [Nat.cast_mul,mul_div_mul_left _ _ a]

end YMCS.Marked.Shell.LocalPhase
end
