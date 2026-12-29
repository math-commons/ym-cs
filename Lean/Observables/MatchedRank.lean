import MatchedLimit

/-!
# A price-free trial criterion, including the fully split case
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

open scoped InnerProductSpace ComplexConjugate
open Strip.Cutoff
variable {α₀ w₀ : ℕ → ℝ} {m : ℕ} {H : Strip.Cutoff.Panel}
variable {H' : Strip.Cutoff.Panel} {c δ : ℝ}

def Trials (g : ℝ) (k : ℤ) (R : ℝ) :=
  ∃ e : ℕ → ℝ, Summable e ∧ ∀ᶠ n in atTop, Often g k (length R n) (e n)

def StrictTrials (g : ℝ) (k : ℤ) (R C : ℝ) :=
  ∀ᶠ n in atTop, Ultimately g k (length R n) (C/ratio n)

theorem Trials.rank (p : 0 < g) (a : Candidate g k P) (t : TrueLimit g k P) (u : 0 < R)
    (h : Trials g k R) : StableRank P := by
  obtain ⟨e,f,y⟩ := h
  obtain ⟨V⟩ := spectra (Band.raw_trace p a)
  refine (variation_iff V p a u).mp (Summable.of_norm_bounded_eventually f ?_)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [y] with n z
  rw [Real.norm_eq_abs,abs_of_nonneg (variation_nn V u n)]
  exact z.upper p a t V (long u n)

theorem strict_trials (p : 0 < g) (a : Candidate g k P) (t : TrueLimit g k P) (u : 0 < R)
    (c : 0 < C) (h : StableRank P) : StrictTrials g k R C := by
  obtain ⟨z,d,q,v⟩ := h
  obtain ⟨V⟩ := spectra (Band.raw_trace p a)
  filter_upwards [(vanishing_cost a p V q v u).eventually (gt_mem_nhds c)] with n y
  refine strict_ultimately p a t V (long u n) (lt_of_le_of_lt ?_
    ((lt_div_iff₀' (ratio_pos n)).mpr y))
  exact mul_le_mul_of_nonneg_left (sub_le_self _
    (div_nonneg (top_nonnegative a V (by have := long u n; positivity)) (by norm_num)))
    (long u n).le

lemma StrictTrials.trials (p : 0 < g) (u : 0 < R) (h : StrictTrials g k R C) :
    Trials g k R :=
  ⟨_,inv_ratio_sum C,h.mono fun n v => v.often p (long u n)⟩

theorem trials_iff (p : 0 < g) (a : Candidate g k P) (t : TrueLimit g k P) (u : 0 < R) :
    Trials g k R ↔ StableRank P :=
  ⟨Trials.rank p a t u,fun h => (strict_trials p a t u one_pos h).trials p u⟩

theorem strict_trials_iff (p : 0 < g) (a : Candidate g k P) (t : TrueLimit g k P) (u : 0 < R)
    (c : 0 < C) : StrictTrials g k R C ↔ StableRank P :=
  ⟨fun h => (h.trials p u).rank p a t u,strict_trials p a t u c⟩

theorem trial_screen (k : ℤ) (s : 0 < S) (u : 0 < R) :
    Trials 1 k R ↔ ∃ B, Screen 1 k S R B := by
  obtain ⟨P,a,t,_⟩ := Descent.common_profile k one_pos
  exact (trials_iff one_pos a t u).trans (screen_iff one_pos a s u).symm

theorem Trials.clovers (h : Trials 1 l R) (u : 0 < R) : ∃ d α, Ranked l d α := by
  obtain ⟨P,a,t,_⟩ := Descent.common_profile (l:ℤ) one_pos
  obtain ⟨_,d,q,v⟩ := h.rank one_pos a t u
  exact ⟨d,clover_rank a q v⟩

#print axioms Trials.rank
#print axioms strict_trials
#print axioms StrictTrials.trials
#print axioms trials_iff
#print axioms strict_trials_iff
#print axioms trial_screen
#print axioms Trials.clovers

end YMCS.Five.Exterior.Slab.AlongTime
