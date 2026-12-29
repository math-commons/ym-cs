import ThreeProfiles
open Finset MeasureTheory
open scoped Classical
namespace YMCS.PhysicalRows
open CountableRows Vertices
noncomputable section

variable {ι α E : Type} [LinearOrder ι] [Fintype ι] [NormedAddCommGroup E]
  [MeasurableSpace E] {P Q : Parameters} {V : Input ι α E ℂ} {src : α → Bool} {q : ℝ}

def factor (r C : ℝ) := r^2 / (2097152*C)

lemma pos {r C : ℝ} (a : 0 < r) (c : 0 < C) : 0 < factor r C := by
  unfold factor
  positivity

theorem setup (d : P.C*P.δ/P.r ≤ 1/1048576) (e : P.t ≤ P.δ/2)
    {B : ℝ} (k : B * P.t^2 = 1) :
    ∃ Q, Setup P Q (factor P.r P.C * B) := by
  have r := P.rp
  have a := P.tp
  have c := zero_lt_one.trans_le P.hc
  have δ := a.trans_le P.td
  have l : 2 * P.C * P.t / P.r ≤ 1/1048576 := by
    rw [div_le_iff₀ r] at d ⊢
    linarith only [d,mul_le_mul_of_nonneg_left e c.le]
  have w : 2 * P.C * P.δ / P.r ≤ 1/4 := by
    rw [div_le_iff₀ r] at d ⊢
    linarith only [d,r]
  let Q : Parameters := ⟨P.t,P.r,P.t,P.δ,2*P.C,a,r,le_rfl,P.td,
    by linarith only [P.hc],l,w⟩
  have j : SourceRows.cost Q (factor P.r P.C * B) = 1/1048576 := by
    change 2 * P.C * (P.r^2 / (2097152*P.C) * B) * (P.t / P.r)^2 = _
    field_simp
    linarith only [k]
  have g : 1 ≤ factor P.r P.C * B := by
    have x : 2 * P.C * P.t ≤ 1/1048576 * P.r := (div_le_iff₀ r).mp l
    have y : P.t ≤ P.r := by linarith only [x,r,a,le_mul_of_one_le_left a.le P.hc]
    rw [← mul_le_mul_iff_left₀ (pow_pos a 2),one_mul,mul_assoc,k,mul_one,
      factor,le_div_iff₀ (by positivity : 0 < 2097152 * P.C)]
    linarith only [mul_le_mul x y a.le (by positivity)]
  refine ⟨Q,rfl,rfl,rfl,rfl,g,?_,?_,rfl⟩
  · rw [j,← mul_div_assoc]
    change 2 * P.C * P.δ / P.r + 1/1048576 ≤ 1/4
    rw [show 2 * P.C * P.δ / P.r = 2 * (P.C*P.δ/P.r) by ring]
    linarith only [d]
  · rw [j,← mul_div_assoc]
    change 2 * P.C * P.t / P.r + 1/1048576 ≤ 1/524288
    linarith only [l]

end
end YMCS.PhysicalRows
