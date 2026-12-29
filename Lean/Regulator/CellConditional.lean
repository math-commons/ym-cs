import CellJointControl
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
open Prediction Cells Schur.Estimate LatticePaths
variable {M : Shape} {B τ : ℝ} {X : Laws M}

lemma survivors_mono (l : ℕ+) (ht : 0 < τ) (k : ℤ) (A α D δ : ℝ)
    (n : ℕ) (p : 0 ≤ B) (f g : Test M) (v : ∀ U, f.w U ≤ g.w U) :
    survivors l ht k A α D δ n M B p f ≤ survivors l ht k A α D δ n M B p g := by
  have h {M : Shape} {f g : Test M} (j : ∀ U, f.w U ≤ g.w U)
      (r : ℝ) (U : Field M) : (onFlat r f).w U ≤ (onFlat r g).w U := by
    simp only [onFlat,Test.restrict,Set.indicator,Set.mem_setOf_eq]
    split
    · exact j U
    · exact le_rfl
  induction n generalizing M B with
  | zero =>
    obtain ⟨a,b⟩ := canonical_pair l ht k 0 M B p
    rw [survivors,survivors]
    exact chances_mono a b _ _ (h v _)
  | succ n ih =>
    rw [survivors,survivors]
    refine ih _ _ _ ?_
    intro U
    have b : 0 ≤ B/τ := by positivity
    refine integral_mono (Test.joint_int _ _ b U) (Test.joint_int _ _ b U) ?_
    exact fun V => mul_le_mul_of_nonneg_left (h v _ V) (Cut.nn _ _ _ _)

lemma conditional_error {x y m e : ℝ} (a : e < 1) (b : 0 ≤ 1-m) (c : 1-m ≤ e)
    (j : 0 ≤ y) (i : y ≤ m) (t : 0 ≤ x-y) (w : x-y ≤ e) :
    0 < m ∧ |y/m-x| ≤ e := by
  have z : 0 < m := by linarith only [a,c]
  have q : 0 ≤ y/m := div_nonneg j z.le
  have h : y/m ≤ 1 := (div_le_iff₀ z).mpr (by rwa [one_mul])
  have r : y/m-y = y/m*(1-m) := by field_simp
  have s := mul_nonneg q b
  have u := (mul_le_of_le_one_left b h).trans c
  rw [← r] at s u
  exact ⟨z,abs_le.mpr ⟨by linarith only [s,w],by linarith only [u,t]⟩⟩

lemma chances_one (x : X.positive) : chancesOf X (Test.sure M) = both 1 := by
  have v := chances_sum (X := X) x (f := noneLeft M) (g := Test.sure M)
    (fun U => zero_add (1:ℝ))
  have z : chancesOf X (noneLeft M) = 0 := by simp [chancesOf,Test.pure,Test.doubled,noneLeft]
  rwa [z,zero_add] at v

lemma survivors_nonneg (l : ℕ+) (ht : 0 < τ) (k : ℤ) (A α D δ : ℝ)
    (n : ℕ) (p : 0 ≤ B) (f : Test M) :
    0 ≤ survivors l ht k A α D δ n M B p f := by
  induction n generalizing M B with
  | zero =>
    obtain ⟨a,b⟩ := canonical_pair l ht k 0 M B p
    rw [survivors]
    exact ⟨div_nonneg (integral_nonneg fun U => mul_nonneg (a U).left (Test.lo _ _)) b.1.le,
      div_nonneg (integral_nonneg fun U => mul_nonneg (a U).right (Test.lo _ _)) b.2.le⟩
  | succ n ih =>
    rw [survivors]
    exact ih _ _
end
end YMCS.Torus.Vacuum.Forest
