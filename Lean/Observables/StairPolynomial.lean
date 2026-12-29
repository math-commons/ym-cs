import StairBudget

/-!
# An explicit aspect bound polynomial in the reciprocal tolerance
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime.Window
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}
variable {Q : Period → ℝ} {r m j N : ℕ} {τ : ℝ}
variable {H : ℝ} {W : Spectrum (Stress.rect Q)} {o : Mesh S}

variable {M i j₀ : ℕ} {e h D α₀ β ρ : ℝ}

def steps (r : ℕ) := 2*(r-1)+1

def priceBound (r : ℕ) (τ : ℝ) :=
  (6+2048*((r:ℝ)+1)*cap r/τ) * ((3/τ) ^ 7) ^ steps r

lemma first_gain (p : 0 < τ) (u : τ ≤ 1) :
    ∃ M : ℕ, 1 < (5/3)^M*τ ∧ (5/3)^M*τ ≤ 5/3 := by
  have a : ∃ M : ℕ, 1 < (5/3)^M*τ :=
    (((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1:ℝ) < 5/3)).atTop_mul_const p).eventually (eventually_gt_atTop 1)).exists
  refine ⟨Nat.find a,Nat.find_spec a,?_⟩
  cases e : Nat.find a with
  | zero => rw [pow_zero,one_mul];linarith
  | succ i =>
    have t : i < Nat.find a := by omega
    have v := le_of_not_gt (Nat.find_min a t)
    rw [pow_succ]
    linarith only [v]

lemma geometric_budget (p : 0 < τ) (v : (5/3)^M*τ ≤ 5/3) (r : ℕ) :
    (27:ℝ)^(span r M) ≤ ((3/τ)^7)^steps r := by
  have a : (5/3)^(M+1) ≤ 3/τ := by
    rw [le_div_iff₀ p,pow_succ]
    linarith only [v]
  rw [show span r M = (M+1)*steps r by unfold span steps;ring,pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) a 7)
  rw [← pow_mul,mul_comm,pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem polynomial (q : 0 < r) (p : 0 < τ) (a : cap r + τ ≤ log ((r:ℝ)+1/4))
    (b : 128*τ*((r:ℝ)+1) ≤ 1) (w : ready r 1 (3440*τ))
    (y : priceBound r τ ≤ K) : ∃ M, Shorter r K τ M := by
  have u : τ ≤ 1 := by
    linarith only [b,mul_nonneg p.le (Nat.cast_nonneg (α:=ℝ) r)]
  obtain ⟨M,h,v⟩ := first_gain p u
  have i := cap_pos q
  have e : (6+2048*((r:ℝ)+1)*cap r/τ) * 27^(span r M) ≤ K :=
    (mul_le_mul_of_nonneg_left (geometric_budget p v r) (by positivity)).trans y
  refine ⟨M,p,a,b,w,h,?_,?_⟩
  · refine le_trans ?_ e
    gcongr
    · exact le_add_of_nonneg_right (by positivity)
    norm_num
  have t : 2048*((r:ℝ)+1)*cap r/τ * 27^(span r M) ≤ K :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (by positivity)).trans e
  rw [div_mul_eq_mul_div,div_le_iff₀ p] at t
  linarith only [t]

#print axioms first_gain
#print axioms geometric_budget
#print axioms polynomial

end YMCS.Five.Exterior.Slab.AlongTime.Window
