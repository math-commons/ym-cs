import PackCharge
/-!
# Extending both spatial widths in a common spectrum
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

open Five
variable {F : Box}

namespace Pack

lemma charge_pos (r : ℕ) : 0 < charge r := one_pos.trans_le (charge_one r)

variable (S : Spectrum F)

lemma widen_row (ht : 0 < t) (hy : 0 < y) (hr : 0 < r)
    (he : 0 ≤ ε) (e : charge r * ε < 1)
    (a : ∀ m ∈ Set.Icc 1 (2*degree r), S.value r t y m ≤ ε)
    (b : ∀ m ∈ Set.Icc 1 (2*degree r), S.value r t m y ≤ ε)
    (hx : x ∈ Set.Icc 1 (4*degree r)) : S.value r t x y ≤ charge r * ε := by
  have v := widen (S.cutX ht hy) (s := x) hr he e
  simp only [Spectrum.cutX,unit_time] at v
  exact v (fun m u l => a _ (Spectrum.multiple u l)) b hx

lemma widen_col (ht : 0 < t) (hx : 0 < x) (hr : 0 < r)
    (he : 0 ≤ ε) (e : charge r * ε < 1)
    (a : ∀ m ∈ Set.Icc 1 (2*degree r), S.value r t m x ≤ ε)
    (b : ∀ m ∈ Set.Icc 1 (2*degree r), S.value r t x m ≤ ε)
    (hy : y ∈ Set.Icc 1 (4*degree r)) : S.value r t x y ≤ charge r * ε := by
  have v := widen (S.cutY ht hx) (s := y) hr he e
  simp only [Spectrum.cutY,unit_time] at v
  exact v (fun m u l => a _ (Spectrum.multiple u l)) b hy

lemma enlarge (hr : 0 < r) (ht : 0 < t) (he : 0 ≤ ε)
    (e : charge r * (charge r * ε) < 1) (h : S.test r t ε)
    (hx : x ∈ Set.Icc 1 (4*degree r)) (hy : y ∈ Set.Icc 1 (4*degree r)) :
    S.value r t x y ≤ charge r * (charge r * ε) := by
  have u := mul_nonneg (charge_pos r).le he
  have a := lt_of_le_of_lt (le_mul_of_one_le_left u (charge_one r)) e
  apply widen_row S ht (one_pos.trans_le hy.1) hr u e _ _ hx
  · intro z hz
    exact widen_row S ht (one_pos.trans_le hz.1) hr he a (h z hz)
      (fun i j => h i j z hz) hy
  intro z hz
  exact widen_col S ht (one_pos.trans_le hz.1) hr he a
    (fun i j => h i j z hz) (h z hz) hy


#print axioms charge_pos
#print axioms widen_row
#print axioms widen_col
#print axioms enlarge
end Pack
end YMCS.Marked.FiniteLevel.ThinDisk
