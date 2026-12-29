import RateChoice
/-!
# An elementary conversion from inverse purity to the binary parameter
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Rectangle.Quant
open Torus Torus.ShortTrace Torus.ObservationGrid
open Five Five.Exterior Five.Exterior.LimitRank Five.Exterior.Slab InfiniteBox
open Stress.Time (share scale_list tail_power)
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
variable {l d : ℕ} {S : ℝ}
variable {a b c h p q r u v w : ℝ}

variable {m d₀ A B C H D E G U : ℝ}
def trial (δ x : ℝ) := (1+δ)*x/2
def margin (δ x : ℝ) := log (2/x)-1-8*δ

lemma trial_pos (p : 0 < δ) (j : 0 < x) : 0 < trial δ x := by unfold trial; positivity

lemma trial_le (u : δ < 1) (j : 0 < x) : trial δ x ≤ x := by
  unfold trial
  nlinarith

lemma trial_power (p : 0 < δ) (u : δ < 1) (j : 0 < x) (k : x ≤ δ) :
    powerPair 2 (trial δ x) ≤ 1/(1+x) := by
  have w := trial_pos p j
  have e := (trial_le u j).trans k
  have v : Valid (trial δ x) := ⟨w.le,e.trans_lt u⟩
  have z : trial δ x ^ 2 ≤ δ := by nlinarith
  rw [pair_two v,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right z j.le,show 2*trial δ x = (1+δ)*x by unfold trial; ring]

lemma margin_le (p : 0 < δ) (u : δ < 1) (j : 0 < x) :
    (1+δ)^3 + margin δ x ≤ -log (trial δ x) := by
  unfold trial margin
  rw [log_div (by norm_num) j.ne',log_div (by positivity) (by norm_num),
    log_mul (by positivity) j.ne']
  have v := log_le_sub_one_of_pos (by linarith : 0 < 1+δ)
  have b : δ^2 ≤ δ := by nlinarith
  have c : δ^3 ≤ δ^2 := by nlinarith
  linarith

#print axioms trial_pos
#print axioms trial_le
#print axioms trial_power
#print axioms margin_le
end YMCS.Marked.FiniteLevel.Rectangle.Quant
