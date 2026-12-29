import NewtonReach
import NewtonRate
import NewtonRestore
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section
variable {n m q u k i j r : ℕ} {x : ℝ} {f g : ℕ → ℝ} {A B : ℝ}
variable {L R F C ε δ c w y : ℝ}

def advance (R L C F : ℝ) (r : ℕ) (g : ℕ → ℝ) (n : ℕ) :=
  let k := degreeAt R F r
  if (n:ℝ) ≤ L*F then g n else predict g (C/F) (n-3*k*r) r k

def Accurate (R L F c : ℝ) (f g : ℕ → ℝ) :=
  ∀ j, bandIndex R L F j → |exp (f j) - g j| ≤ exp (-(c*F))

lemma step_works (a : 0 < R) (b : 2*R ≤ L) (e : 0 < F) (t : 0 < C)
    (h : R*F/32 ≤ (degreeAt R F r:ℝ)*r) (w : (degreeAt R F r:ℝ)*r ≤ R*F/16)
    (m : δ ≤ c)
    (y : exp ((L+R/32)*C) *
        ((1/2)^degreeAt R F r + exp (-(c*F))*32^degreeAt R F r) ≤ exp (-(δ*F)))
    (v : AxisTrace f) (s : ∀ j, bandIndex R L F j → f j < R*C)
    (z : Accurate R L F c f g) :
    Accurate R (L+R/32) F δ f (advance R L C F r g) := by
  intro n j
  by_cases d : (n:ℝ) ≤ L*F
  · simp only [advance,if_pos d]
    exact (z _ ⟨j.1,d⟩).trans (exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right m e.le)))
  obtain ⟨u,q,p,l,o,i,x⟩ := locate a b e h w (lt_of_not_ge d) j.2
  have u₀ : f u < u*(C/F) := (s _ l).trans_le (by
    rw [← mul_div_assoc,le_div_iff₀ e]
    linarith only [mul_le_mul_of_nonneg_right l.1 t.le])
  have t₀ := v.predict (div_nonneg t.le e.le) p u₀ o (exp_pos _).le
    (fun j r => z _ (x j r))
  rw [i] at t₀
  simp only [advance,if_neg d,show n-3*degreeAt R F r*r = q by omega]
  apply t₀.trans
  apply le_trans _ y
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [exp_le_exp,← mul_div_assoc,div_le_iff₀ e]
  linarith only [mul_le_mul_of_nonneg_right j.2 t.le]

end
end YMCS.Torus.ShortTrace
