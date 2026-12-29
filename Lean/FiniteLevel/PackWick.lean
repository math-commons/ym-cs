import PackGap
/-!
# Three-color Wick contractions for two collinear mixed pairs
-/
set_option autoImplicit false
noncomputable section
open Filter Real Finset
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Packing
variable {α : Type} {U : Filter α} {P C K : ℝ} {D : α → ℝ} {H Y : ℕ → α → ℝ}

/-- The matching weights for positions 0, 1, M, M+1. Each component has
three choices of color. Two different matchings leave just one component. -/
def matchWeight (b c : ℝ) (i : Fin 3) := ![1,b,c] i

def fourth (b c : ℝ) :=
  (∑ i : Fin 3, ∑ j : Fin 3, (if i=j then (9:ℝ) else 3) *
    matchWeight b c i * matchWeight b c j) / 9

lemma fourth_eq (b c : ℝ) :
    fourth b c = 1+b^2+c^2+2/3*(b+c+b*c) := by
  simp [fourth,matchWeight,Fin.sum_univ_succ]
  ring

theorem fourth_bound {b c w : ℝ} (a : 0 ≤ b) (e : 0 ≤ c)
    (p : b ≤ w) (q : c ≤ w) (r : w ≤ 1) :
    1 ≤ fourth b c ∧ fourth b c ≤ 1+4*w := by
  rw [fourth_eq]
  have x := mul_le_of_le_one_right a (p.trans r)
  have y := mul_le_of_le_one_right e (q.trans r)
  have z := mul_le_of_le_one_right a (q.trans r)
  constructor
  · nlinarith [mul_nonneg a e]
  nlinarith

def wick (m : ℕ) :=
  let M : ℝ := m+2
  fourth ((1/M)^6) ((1/(M^2-1))^3)

theorem wick_bound (m : ℕ) :
    1 ≤ wick m ∧ wick m ≤ 1 + 4*(1/((m:ℝ)+1))^6 := by
  have p : 0 < ((m:ℝ)+2)^2-1 := by nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  apply fourth_bound (by positivity) (by positivity)
  · exact pow_le_pow_left₀ (by positivity)
      (one_div_le_one_div_of_le (by positivity) (by linarith)) _
  · rw [show (6:ℕ)=2*3 by decide,pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    rw [div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α:=ℝ) m])
  exact pow_le_one₀ (by positivity) (by simpa using
    (one_div_le_one_div_of_le zero_lt_one (show (1:ℝ) ≤ m+1 by simp)))

theorem wick_limit : Tendsto wick atTop (𝓝 1) := by
  have t : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun m => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have u := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop t
  have v := ((u.pow 6).const_mul 4).const_add 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
    (fun m => (wick_bound m).1) (fun m => (wick_bound m).2)
  simpa using v

#print axioms fourth_eq
#print axioms fourth_bound
#print axioms wick_bound
#print axioms wick_limit
end YMCS.Marked.FiniteLevel.Packing
