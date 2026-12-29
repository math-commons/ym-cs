import ExteriorDecay
import FiveCofinal
/-! From one scale to a volume-independent rank-one window on the scalar
heat lists. The five-box input is an explicit hypothesis. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open Torus.ObservationGrid
variable {g S : ℝ} {k : ℤ} {P : Period → ℝ}

def window (F : Box) (x y t m : ℝ) :=
  ∀ X, HeatList (fun s => F s x y) X →
    rest X 1 t / (X 0 ^ t) ≤ exp (-m*t) / 162 ∧
    ∀ j : ℕ, 1 ≤ j → 0 < X j → m ≤ energy X j - energy X 0

lemma window_of_budget {m : ℝ} (ht : 0 < t) (hm : 0 ≤ m)
    (h : loss F t x y ≤ budget m t) : window F x y t m := by
  intro X w
  have v := excited_tail w ht hm h
  exact ⟨v,fun j a b => spectral_gap w ht v a b⟩

lemma one_count_input (w : Trace F) (c : ContinuousOn (onSquare F) square)
    (a : delta F ≤ 1/51200) (b : exp (logB F) ≤ 5/4) :
    control F 1 3 (budget rate 1) := by
  have u : Small F 1 := by
    unfold Small
    norm_num
    constructor <;> linarith
  obtain ⟨d,hd,he,h⟩ := w.common c u
  have q : d = 1 := by omega
  subst d
  intro x hx y hy
  have v := (abs_le.mp (h x hx y hy)).2
  simp only [Nat.cast_one,log_one,sub_zero] at v
  rw [loss,miss,unit_budget,mul_one]
  linarith [add_one_le_exp (F 2 x y - 2 * F 1 x y)]

theorem rank_one (w : Trace F) (h : control F 1 3 (budget rate 1)) (n : ℕ)
    (b : x ∈ Set.Icc ((2:ℝ)^n) (2^n*3)) (c : y ∈ Set.Icc ((2:ℝ)^n) (2^n*3)) :
    window F x y (2^n) rate :=
  window_of_budget (by positivity) rate_pos.le
    (iterate w rate_pos.le (by norm_num) h n x b y c)

theorem wider (w : Trace F) (h : control F 1 3 (budget rate 1)) (n j : ℕ)
    (a : (9:ℝ)^j ≤ exp ((rate/2) * (2:ℝ)^n))
    (b : x ∈ Set.Icc ((2:ℝ)^n) (2^j*(2^n*3)))
    (c : y ∈ Set.Icc ((2:ℝ)^n) (2^j*(2^n*3))) :
    window F x y (2^n) (rate/2) := by
  have e := iterate w rate_pos.le (by norm_num) h n
  have d : 2 * (2:ℝ)^n ≤ 2^n * 3 := by linarith [pow_pos (by norm_num : (0:ℝ) < 2) n]
  have l := expand_square w (by positivity) d (by unfold budget; positivity) e j x b y c
  apply window_of_budget (by positivity) (half_pos rate_pos).le
  refine l.trans ((mul_le_mul_of_nonneg_right a (by unfold budget; positivity)).trans ?_)
  unfold budget
  rw [← mul_div_assoc,← exp_add,show rate/2*2^n + -rate*2^n = -(rate/2)*2^n by ring]

theorem five_window (hg : 0 < g) (w : Candidate g k P) (hR : 0 < R)
    (a : delta (box P R) ≤ 1/51200) (b : exp (logB (box P R)) ≤ 5/4) (z : ℝ) :
    control (box (slide P z) R) 1 3 (budget rate 1) := by
  apply one_count_input (actual_trace hg w hR z) (square_continuous w hR z)
  · rwa [(pressure_cancel P R z).1]
  rwa [(pressure_cancel P R z).2]

theorem raw_window (k : ℤ) (hg : 0 < g) (hS : 0 < S) (hR : 0 < R)
    (he : ε ≤ 1/102400) (h : Witness g k S R ε 1) :
    ∃ P, Candidate g k P ∧ TrueLimit g k P ∧ ∀ z : ℝ, ∀ n : ℕ,
      ∀ x ∈ Set.Icc ((2:ℝ)^n) (2^n*3), ∀ y ∈ Set.Icc ((2:ℝ)^n) (2^n*3),
      window (box (slide P z) R) x y (2^n) rate := by
  obtain ⟨P,w,u,_⟩ := Descent.common_profile k hg
  obtain ⟨s,b⟩ := h.small hg w hS hR (by norm_num; linarith)
  have d := s.2
  norm_num at d
  exact ⟨P,w,u,fun z n _ i _ j => rank_one (actual_trace hg w hR z)
    (five_window hg w hR (by linarith) (by linarith) z) n i j⟩

end Exterior
end YMCS.Five
end
