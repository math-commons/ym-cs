import BroadStart

/-!
# One spatial threshold independent of the final thermal time
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Broad
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N V B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

open LimitRank (side)
variable {κ K A D μ : ℝ} {σ : Spectrum F}

lemma choose_time (i : 0 < T) (p : T ≤ t) :
    ∃ (L : ℝ) (n : ℕ), T ≤ L ∧ L < 2*T ∧ side L n = t := by
  obtain ⟨n,a,b⟩ := exists_nat_pow_near ((one_le_div i).mpr p) (by norm_num : (1:ℝ)<2)
  have q : (0:ℝ) < 2^n := by positivity
  refine ⟨t / 2^n,n,(le_div_iff₀ q).mpr ?_,(div_lt_iff₀ q).mpr ?_,mul_div_cancel₀ _ q.ne'⟩
  · rw [mul_comm]; exact (le_div_iff₀ i).mp a
  · rw [pow_succ] at b
    linarith only [(div_lt_iff₀ i).mp b]

lemma test_of_start (i : 0 < T) (s : startTest F d T M) (σ : Spectrum F) :
    σ.test d T (allowance d M T) :=
  fun _ a _ b => s _ a _ b _
    (σ.heat _ _ (mul_pos (wide_pos a) i) (mul_pos (wide_pos b) i))

def Family (F : Box) (d : ℕ) (M R : ℝ) :=
  ∀ t, R ≤ t → ∀ σ : Spectrum F,
    Covers σ d t (R/t) (degree d) (allowance d M t)

theorem family (h : Fast F z d (pref d) μ) (j : 0 < d) (b : 0 < M) (p : d*M < μ) :
    ∃ R : ℝ, 0 < R ∧ Family F d M R := by
  obtain ⟨T,v⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and (start h j b p))
  have i := (v T le_rfl).1
  refine ⟨2*T,by positivity,?_⟩
  intro t u σ
  obtain ⟨L,n,l,k,e⟩ := choose_time i (show T ≤ t by linarith)
  have a := along (i.trans_le l) j b (test_of_start (i.trans_le l) (v L l).2 σ) n
  rw [e] at a
  have w := Set.Icc_subset_Icc (div_le_div_of_nonneg_right k.le (by linarith : 0 ≤ t))
    (le_refl (2*degree d))
  exact fun _ x _ y => a _ (w x) _ (w y)

#print axioms choose_time
#print axioms test_of_start
#print axioms family

end YMCS.Five.Exterior.Broad
