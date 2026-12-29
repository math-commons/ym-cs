import ShellArc
/-!
# A uniform correction estimate retaining one inverse coupling
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV.Shell

variable {d l x y α F H A B K L R ε : ℝ} {n i j : ℕ}


variable {w b m : ℕ → ℝ}

def light (l F B : ℝ) (b m : ℕ → ℝ) (n : ℕ) :=
  ∀ j, j < n → m j ≤ B*b (j+1)/grid l F j

lemma correction (e : 1 ≤ l) (p : 0 < F) (a : 0 ≤ B) (k : 0 ≤ K)
    (o : ∀ j, 0 < w j) (g : ∀ j, w (j+1) ≤ l^3*w j)
    (u : ∀ j, j ≤ n → b j ≤ K*w j) (v : light l F B b m n) (i : ℕ) :
    transports l m n i ≤ (2*B*l^3 / grid l F i) * K * w i := by
  have el : 0 < l := by linarith
  have h (j) := p.trans_le (floor p e j)
  have u₁ (j) (q : j < n) : m j ≤ (B*K*l^3) * scaled l F w j := by
    have y := (u (j+1) q).trans (mul_le_mul_of_nonneg_left (g j) k)
    refine (v j q).trans ?_
    rw [scaled,← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left y a).trans_eq (by ring)) (h j).le
  refine (arc_bound (scale_growth p e g) el (by positivity : 0 ≤ B*K*l^3)
    (div_nonneg (o i).le (h i).le) u₁).trans_eq ?_
  rw [scaled]
  ring

lemma small_rate (e : 1 ≤ l) (p : 0 < F) (f : 4*B*l^3 ≤ F) (i : ℕ) :
    2*B*l^3 / grid l F i ≤ 1/2 := by
  have g := floor p e i
  rw [div_le_iff₀ (p.trans_le g)]
  linarith only [f,g]

lemma maximum (n : ℕ) (o : ∀ j, 0 < w j) (y : ∀ j, 0 ≤ b j) :
    ∃ (K : ℝ) (i : ℕ), 0 ≤ K ∧ i ≤ n ∧ b i = K*w i ∧ ∀ j, j ≤ n → b j ≤ K*w j := by
  obtain ⟨i,hi,h⟩ := exists_max_image (range (n+1)) (fun j => b j / w j)
    ⟨0,by simp⟩
  exact ⟨_,i,div_nonneg (y i) (o i).le,Nat.le_of_lt_succ (mem_range.mp hi),
    (div_mul_cancel₀ _ (o i).ne').symm, fun j u =>
      (div_le_iff₀ (o j)).mp (h j (mem_range.mpr (Nat.lt_succ_of_le u)))⟩

#print axioms correction
#print axioms small_rate
#print axioms maximum

end YMCS.Marked.FiniteLevel.MixedUV.Shell
