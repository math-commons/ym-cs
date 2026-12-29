import TileMeanGap
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace YMCS.Torus.Squares
noncomputable section
open Cells Prediction
variable {M N P : Shape} {b l : ℕ} {I J : Type}

open Vacuum Vacuum.Forest
variable {k : ℕ+} {A H τ ε δ : ℝ}

open scoped Matrix.Norms.L2Operator
open Matrix YMCS.LatticePaths
variable {a a' t u v r s z : ℝ} {c : Axis} {A B C D : SU}

open YMCS.TreeQuotient (segment rev)
variable {F : Field M} {i j : Axis} {x : Site M} {n m : ℕ}
open Schur.Estimate YMCS.TreeQuotient.Wave
variable {G : Field (fine k M)} {e : Site M × Axis} {w : Seeds k}


def spread (k : ℕ+) : ℝ := (14*(k.val:ℝ))^2

lemma spread_large (k : ℕ+) : (k.val:ℝ)^2 ≤ spread k :=
  pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k.val]) 2

lemma spread_unit (k : ℕ+) : 1 ≤ spread k :=
  le_trans (one_le_pow₀ (by exact_mod_cast k.property : (1:ℝ) ≤ k.val)) (spread_large k)

/-- The error of each individual offset transport relative to the same
straight transport is paid for by the nearby fine faces. -/
theorem sample_spread (h : Torus.near G (start k e.1) (16*k.val+2) r)
    (u : 0 ≤ r) (w : Seeds k) :
    op.d (oneSample G w e) (straight k M G e) ≤ spread k * r := by
  let p := walks k w
  let q := segment e.2 k.val
  let y := start k e.1
  let L := Torus.links G
  have b : p.length ≤ 6*k.val := (YMCS.MeanSeries.walk_length k w).trans (by omega)
  have v : q.length = k.val := List.length_replicate ..
  have j : (p++q).length+(q++p).length ≤ 14*k.val := by simp only [List.length_append]; omega
  have m : L.endAt y (p++q) = L.endAt (L.endAt y q) p := by
    simp only [Links.endAt,List.map_append,List.sum_append]; abel
  have d₁ : L.endAt y (p++q) = L.endAt y (q++p) := by
    rw [m]
    simp [Links.endAt,add_assoc]
  have z := L.across op y (p++q) (q++p) u d₁
    (perm_closed L List.perm_append_comm)
    (local_squares G y _ (fun a j₁ => h a (by omega)))
  change op.d (L.along y (p ++ (q ++ rev p))) (L.along y q) ≤ _
  rw [← List.append_assoc,Links.join,m]
  change op.d (_ * L.along _ (L.backward p)) _ ≤ _
  rw [(L.reverse_along _ p).1,← op.right (L.along (L.endAt y q) p),
    mul_assoc,inv_mul_cancel,mul_one,← Links.join]
  exact z.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by exact_mod_cast j) 2) u)

def ample (k : ℕ+) (a : ℝ) := 13*k.val*a

theorem one_near (h : ∀ e, op.d (G e) 1 ≤ a) (p : 0 ≤ a)
    (e : Site M × Axis) (w : Seeds k) :
    op.d (oneSample G w e) 1 ≤ ample k a :=
  (path_near h _ _).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast YMCS.MeanSeries.staple_length k e.2 w) p)

end
end YMCS.Torus.Squares
