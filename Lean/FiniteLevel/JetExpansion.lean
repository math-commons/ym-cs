import JetChosenBands
import JetChosenScale
/-!
# Gaussian terms and the first correction over the whole history

The two coefficient sums use only Gaussian integrals of the indicated
input pieces. Their absolute sums are bounded separately, before the
imaginary part is taken. The same choice of rows works at every order.
-/
set_option autoImplicit false
noncomputable section
open Finset Real
namespace YMCS.Marked.XJ.Match.Compatible.Cluster.History
open PairStep PairStep.Inherited PairStep.Inherited.Transport
variable {k : ℤ} {p : Controls} {z : ℝ} {start : Sample} (h : History k p z start)

abbrev Charts := ∀ i, Resolution (h.A i)

def principal (v : h.Charts) := ∑ i, (v i).gaussianTerm
def response (v : h.Charts) := ∑ i, (v i).interactionTerm

def estimate (p : Controls) (r : ℕ) :=
  PairStep.budget p.c p.K p.δ r + Inherited.budget p.c p.B p.δ r

lemma estimate_nn (p : Controls) (r : ℕ) : 0 ≤ estimate p r :=
  add_nonneg (PairStep.budget_nonneg p.hc p.hd _) (Inherited.budget_nonneg p.hc p.hd p.hb _)

theorem available : Nonempty h.Charts := by
  choose L a _ using fun i => (h.T i).expansion
  choose M b _ using fun i => (h.A i).expansion (a i)
  choose v _ _ using fun i => (b i).resolve
  exact ⟨v⟩

variable (v : h.Charts)

theorem expansion (hz : 0 < z) :
      (∑ i, ‖h.increment i‖) ≤ estimate p 0 ∧
      (∑ i, ‖h.increment i - (v i).gaussianTerm‖) ≤ estimate p 1 * z ∧
      (∑ i, ‖h.increment i - ((v i).gaussianTerm + (v i).interactionTerm)‖) ≤ p.high*z^2 := by
  let H (i) := (v i).meanPrefix
  let L (i) := (v i).pairPrefix
  have pay (r : ℕ) (hr : r ≤ 2) : (∑ i, ‖h.increment i -
      (H i (2*(1+r)) + L i (2*(2+r)))‖) ≤ estimate p r * z^r := by
    rw [estimate,add_mul,add_comm (PairStep.budget .. * _)]
    have hh := add_le_add (h.mean_sum v hz.le r hr) (h.pair_sum v hz.le r (by omega))
    rw [← sum_add_distrib] at hh
    refine le_trans (sum_le_sum fun i _ => ?_) hh
    rw [increment,add_sub_add_comm]
    exact norm_add_le _ _
  have first (i) : H i 2 + L i 4 = 0 := (v i).identify_prefixes.1
  have second (i) : H i 4 + L i 6 = (v i).gaussianTerm := (v i).identify_prefixes.2.1
  have third (i) : H i 6 + L i 8 = (v i).gaussianTerm + (v i).interactionTerm :=
    (v i).identify_prefixes.2.2
  refine ⟨?_,?_,?_⟩
  · have y := pay 0 (by decide)
    norm_num only [Nat.reduceAdd,Nat.reduceMul,pow_zero,mul_one,first,sub_zero] at y
    exact y
  · have y := pay 1 (by decide)
    norm_num only [Nat.reduceAdd,Nat.reduceMul,pow_one,second] at y
    exact y
  have y := pay 2 le_rfl
  norm_num only [Nat.reduceAdd,Nat.reduceMul,third] at y
  exact y

lemma difference {J : Type} [Fintype J] (U W : J → ℂ) :
    (∑ i, ‖W i‖) ≤ (∑ i, ‖U i‖) + (∑ i, ‖U i - W i‖) := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simpa only [sub_sub_cancel] using norm_sub_le (U i) (U i - W i)

theorem comparison (hz : 0 < z) :
      (∑ i, ‖(v i).gaussianTerm‖) ≤ estimate p 0 + estimate p 1*z ∧
      (∑ i, ‖(v i).interactionTerm‖) ≤ estimate p 1*z + p.high*z^2 ∧
      ‖start.read - (h.principal v + h.response v)‖ ≤ p.high*z^2 + p.rough*z^3 := by
  obtain ⟨b,c,d⟩ := h.expansion v hz
  refine ⟨(difference _ _).trans (add_le_add b c),?_,?_⟩
  · have u := difference (fun i => h.increment i - (v i).gaussianTerm)
      (fun i => (v i).interactionTerm)
    simp only [sub_sub] at u
    exact u.trans (add_le_add c d)
  rw [add_comm _ (p.rough*_)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ i, h.increment i) _).trans
    (add_le_add (h.transfer hz) ?_)
  rw [principal,response,← sum_add_distrib,← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans d

#print axioms expansion
#print axioms comparison
end YMCS.Marked.XJ.Match.Compatible.Cluster.History
end
