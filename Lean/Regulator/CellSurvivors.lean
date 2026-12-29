import CellSurvive
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
open Prediction Cells Schur.Estimate LatticePaths
variable {M : Shape} {l : ℕ+} {s B τ : ℝ} {X : Laws M}

/-- Drop a path as soon as it violates a face or mismatch cap.
Use the uncut normalizing constants all the way to the terminal test. -/
def survivors (l : ℕ+) (ht : 0 < τ) (k : ℤ) (A α D δ : ℝ) :
    (n : ℕ) → (M : Shape) → (B : ℝ) → 0 ≤ B → Test M → ℝ × ℝ
  | 0,M,B,_,f => chancesOf (Laws.start M B k) (onFlat (allowance A α δ B) f)
  | n+1,M,B,h,f =>
    survivors l ht k A α D δ n (fine l M) (l.val*B) (by positivity)
      (Test.back (guardNoise l M (noiseAllowance τ D δ B))
        (show 0 ≤ B/τ by positivity) (onFlat (allowance A α δ B) f))

lemma canonical_pair (l : ℕ+) (ht : 0 < τ) (k : ℤ) (n : ℕ)
    (M : Shape) (B : ℝ) (p : 0 ≤ B) :
    (canonical l ht k n M B p).good ∧ (canonical l ht k n M B p).positive := by
  obtain ⟨_,_,d⟩ := runs l ht k n M p
  exact ⟨(canonical_totals d).1,(canonical_totals d).2.1⟩

lemma chances_mono (a : X.good) (w : X.positive) (f g : Test M) (v : ∀ U, f.w U ≤ g.w U) :
    chancesOf X f ≤ chancesOf X g :=
  ⟨div_le_div_of_nonneg_right (integral_mono (f.weight X.ie) (g.weight X.ie)
    (fun U => mul_le_mul_of_nonneg_left (v U) (a U).left)) w.1.le,
    div_le_div_of_nonneg_right (integral_mono (f.weight X.ip) (g.weight X.ip)
      (fun U => mul_le_mul_of_nonneg_left (v U) (a U).right)) w.2.le⟩

lemma cut_mono (c : Cut l M) (p : 0 ≤ s) (r : ℝ) (f : Test M) (U : Field (fine l M)) :
    (Test.back c p (onFlat r f)).w U ≤ (Test.back (Cut.whole l M) p f).w U := by
  refine integral_mono (Test.joint_int _ _ p U) (Test.joint_int _ _ p U) ?_
  intro V
  exact mul_le_mul (mul_le_mul_of_nonneg_left (c.hi U V) (Cut.kernel_nn s U V))
    (onFlat_le r f V) (Test.lo _ _) ((Cut.whole l M).nn _ U V)

theorem survivors_le (l : ℕ+) (ht : 0 < τ) (k : ℤ) (A α D δ : ℝ)
    (n : ℕ) (p : 0 ≤ B) (f : Test M) :
    survivors l ht k A α D δ n M B p f ≤ chancesOf (canonical l ht k n M B p) f := by
  induction n generalizing M B with
  | zero =>
    obtain ⟨x,y⟩ := canonical_pair l ht k 0 M B p
    rw [survivors]
    exact chances_mono x y _ _ (onFlat_le _ f)
  | succ n ih =>
    obtain ⟨x,y⟩ := canonical_pair l ht k n (fine l M) (l.val*B) (by positivity)
    rw [survivors,canonical,← back_chances]
    exact (ih _ _).trans (chances_mono x y _ _ (cut_mono _ _ _ _))

theorem joint_partition (l : ℕ+) (ht : 0 < τ) (k : ℤ) (A α D δ : ℝ)
    (n : ℕ) (p : 0 ≤ B) (f g : Test M) (v : ∀ U, f.w U + g.w U = 1) :
    jointScan l ht k A α D δ n M B p f + survivors l ht k A α D δ n M B p g = both 1 := by
  induction n generalizing M B with
  | zero =>
    rw [jointScan,survivors]
    exact chances_sum (canonical_pair l ht k 0 M B p).2 (flat_sum _ v)
  | succ n ih =>
    rw [jointScan,survivors]
    exact ih _ _ _ (cut_sum _ _ (flat_sum _ v))
end
end YMCS.Torus.Vacuum.Forest
