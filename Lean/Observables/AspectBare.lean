import AspectRead

/-!
# A summable bound at arbitrarily fine mesh is equivalent to finite rank
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}

def Bare (g : ℝ) (k : ℤ) (S R : ℝ) :=
  ∃ e : ℕ → ℝ, Summable e ∧
    ∀ n, ∃ᶠ o in base S (length R n), reading g k n o / ratio n ≤ e n

theorem Bare.prices (h : Bare g k S R) (p : 0 < g) (a : Candidate g k P)
    (s : 0 < S) (u : 0 < R) : series P R := by
  obtain ⟨e,t,f⟩ := h
  refine Summable.of_nonneg_of_le (bill_nn p a u) (fun n => ?_) t
  have w := (reading_limit p a s u n).div_const (ratio n)
  rw [mul_div_cancel_left₀ _ (ratio_pos n).ne'] at w
  exact le_of_tendsto_of_frequently w (f n)

theorem bare_iff (p : 0 < g) (a : Candidate g k P) (s : 0 < S) (u : 0 < R) :
    Bare g k S R ↔ StableRank P := by
  rw [← series_iff p a u]
  refine ⟨fun h => h.prices p a s u,fun h => ?_⟩
  have t : Summable (bill P R) := h
  refine ⟨_,t.add (inv_ratio_sum 1),fun n => ?_⟩
  haveI := base_live s (long u n)
  have w := (reading_limit p a s u n).div_const (ratio n)
  rw [mul_div_cancel_left₀ _ (ratio_pos n).ne'] at w
  exact ((w.eventually (gt_mem_nhds (lt_add_of_pos_right (bill P R n)
    (one_div_pos.mpr (ratio_pos n))))).mono fun _ y => le_of_lt y).frequently

theorem Bare.clovers (h : Bare 1 l S R) (s : 0 < S) (u : 0 < R) :
    ∃ d α, Ranked l d α := by
  obtain ⟨P,a,_⟩ := Descent.common_profile (l:ℤ) one_pos
  exact (h.prices one_pos a s u).clovers a u

#print axioms Bare.prices
#print axioms bare_iff
#print axioms Bare.clovers

end YMCS.Five.Exterior.Slab.AlongTime
