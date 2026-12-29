import GibbsUncap
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Function Conditioned
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {R : ℝ}
    {P h : (I → E) → ℝ}
open Conditioning
variable {N b : ℝ} {A : Cover I J N} {a : I → ℝ} {H : I → I → ℝ}

omit [Fintype I] [Fintype J] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] in
lemma Pairing.slope {proj : I → J} (s : Pairing proj) (b : Lip R P (fun _ => R/32)) :
    Lip R (lower proj P) (fun _ => R/32) := by
  intro y hy j z hz
  obtain ⟨i,rfl⟩ := s.onto j
  have hx := pull_in hy proj
  have a := b _ hx i z hz
  have w := b _ (inside hx i hz) (s.swap i) z hz
  rw [update_of_ne (s.other i),show pull proj y (s.swap i) = y (proj i) by simp [pull,s.same]] at w
  unfold lower
  rw [s.both,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_div_of_nonneg_right ((abs_sub_le _ _ _).trans (add_le_add w a))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by unfold pull; ring)

def Controlled (A : Cover I J N) (b R : ℝ) (P : (I → E) → ℝ) (H : I → I → ℝ) : Prop :=
  ∀ z, 1 ≤ z → z ≤ R → Tame A b z P H

/-- The single-site proof of (9H) for the degree-two cover. The
normalization is per base triple, with the physical cutoff on both sides. -/
theorem comparison (t : Controlled A b R P H) (zero : ∀ i, A.d i i = 0)
    (s : Pairing A.proj) (symm : s.Symmetric R P)
    (size : (Fintype.card I : ℝ) = 2*(Fintype.card J : ℝ))
    (μ : Measure E) [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3)
    (r : 1 ≤ R) (hb : 0 ≤ b) (n : 0 ≤ N) :
    |free μ R (lower A.proj P) - free μ R P/2| ≤
      Fintype.card J * (288*exp (-(b*N/4))) := by
  let W := exp (b*N/8)
  let Q := min R W
  let D := exp (-(b*N/4))
  have y : 1 ≤ W := one_le_exp (by positivity)
  have u : 1 ≤ Q := le_min r y
  have h : Q ≤ R := min_le_left _ _
  have p := zero_lt_one.trans_le u
  have e : W^2 = exp (b*N/4) := by
    unfold W
    rw [sq,← Real.exp_add]
    congr 1
    ring
  have j : Q^2 ≤ exp (b*N/4) :=
    (pow_le_pow_left₀ p.le (min_le_right R W) 2).trans_eq e
  have a : Q^2 ≤ exp (b*N/2) := j.trans (exp_le_exp.mpr
    (by linarith only [mul_nonneg hb n]))
  have g := (t Q u h).capped zero s (fun x hx => symm x (grow hx h)) μ dim p hb a
  have w : Q^2*exp (-(b*N/2)) ≤ D := by
    refine (mul_le_mul_of_nonneg_right j (exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    unfold D
    congr 1
    ring
  have cost (L : Type) [Fintype L] [DecidableEq L] (f : (L → E) → ℝ)
      (c : Continuous f) (m : ∀ z, 1 ≤ z → z ≤ R → Lip z f (fun _ => z/32)) :
      |free μ R f-free μ Q f| ≤ (Fintype.card L : ℝ)*(128*D) := by
    rcases le_total R W with z|z
    · rw [show Q = R from min_eq_left z,sub_self,abs_zero]
      unfold D
      positivity
    · rw [show Q = W from min_eq_right z]
      have k := uncap μ dim c m y z
      unfold D
      rwa [e,div_eq_mul_inv,← Real.exp_neg] at k
  have c := (t R r le_rfl).cont
  have i := cost I P c (fun _ g l => (t _ g l).slope)
  have l := cost J _ (lower_cont A.proj c) (fun _ g l => s.slope (t _ g l).slope)
  have x := mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
  rw [size] at g i x
  change |free μ R (lower A.proj P) - free μ R P/2| ≤ _*(288*D)
  rw [abs_le] at g i l ⊢
  constructor <;> linarith only [g.1,g.2,i.1,i.2,l.1,l.2,x]

end YMCS.Gibbs
end
