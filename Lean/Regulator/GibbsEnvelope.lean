import GibbsMask
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Conditioning Function
variable {I J E : Type} [DecidableEq I] [NormedAddCommGroup E] {R b N : ℝ}
    {P h : (I → E) → ℝ} {H : I → I → ℝ} {a : I → ℝ}

variable [Fintype I] {δ : ℝ}
def Admissible (W : Cell I J δ) (R : ℝ) (d : ((I → E) → ℝ) → ℝ) (D : ℝ) : Prop :=
  0 ≤ D ∧ ∀ h, Continuous h → ∀ a, (∀ i, 0 ≤ a i) → Lip R h a → d h ≤ D*cost W a

variable {W : Cell I J δ} {d : ((I → E) → ℝ) → ℝ}

lemma least {D : ℝ} (u : Admissible W R d D) :
    ∃ L, Admissible W R d L ∧ ∀ B, Admissible W R d B → L ≤ B := by
  let S := {B | Admissible W R d B}
  have l : ∀ x ∈ S, 0 ≤ x := fun _ b => b.1
  have b : BddBelow S := ⟨0,l⟩
  have p : S.Nonempty := ⟨D,u⟩
  refine ⟨sInf S,⟨le_csInf p l,?_⟩,fun _ h => csInf_le b h⟩
  intro f c a q k
  rcases (cost_nn W q).eq_or_lt with e|e
  · have r := u.2 f c a q k
    rwa [← e,mul_zero] at r ⊢
  apply (div_le_iff₀ e).mp (le_csInf p _)
  exact fun _ v => (div_le_iff₀ e).mpr (v.2 f c a q k)

/-- Improve the optimal bound on the compact product by averaging
the individual update inequalities. No mixing-time estimate is required. -/
theorem close [Nonempty I] {D C : ℝ} (u : Admissible W R d D) (c : 0 ≤ C)
    (step : ∀ L, Admissible W R d L → ∀ h, Continuous h → ∀ a,
      (∀ i, 0 ≤ a i) → Lip R h a →
      ∃ e : I → ℝ, (∀ i, W.near i → e i ≤ C*(δ*a i+other W a i)) ∧
        (∀ i, ¬W.near i → e i ≤ C*a i) ∧
        ∀ i, d h ≤ e i + L*(cost W a - W.weight i*a i/2)) :
    Admissible W R d (4*C*δ) := by
  obtain ⟨L,v,m⟩ := least u
  let n : ℝ := Fintype.card I
  have y : 1 ≤ n := by
    unfold n
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := I))
  have z : 0 < n := zero_lt_one.trans_le y
  have j := W.small
  have k := v.1
  let B := ((n-1/2)*L+2*C*δ)/n
  have t : Admissible W R d B := by
    refine ⟨div_nonneg (add_nonneg (mul_nonneg (by linarith only [y]) k)
      (by positivity)) z.le,?_⟩
    intro f r a p q
    obtain ⟨e,l,h₀,g⟩ := step L v f r a p q
    have s := sum_le_sum (s := univ) fun i _ => g i
    rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,← mul_sum,sum_sub_distrib,
      sum_const,card_univ,nsmul_eq_mul,← sum_div] at s
    change n*d f ≤ (∑ i, e i)+L*(n*cost W a-cost W a/2) at s
    unfold B
    rw [div_mul_eq_mul_div,le_div_iff₀ z]
    linarith only [s,local_charge W p c l h₀]
  have g := (le_div_iff₀ z).mp (show L ≤ ((n-1/2)*L+2*C*δ)/n from m B t)
  have t₀ : L ≤ 4*C*δ := by linarith only [g]
  exact ⟨by positivity,fun h r a p q => (v.2 h r a p q).trans
    (mul_le_mul_of_nonneg_right t₀ (cost_nn W p))⟩

end YMCS.Gibbs
end
