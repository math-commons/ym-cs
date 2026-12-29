import InnerDerivative

open Filter Finset Topology
open scoped Classical
namespace YMCS.SeriesGradient
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution MeanSeries Evaluation
variable {J : Type} [Fintype J] (F : Series J) (m : J →₀ ℕ) (i : J)
  (u : J → ℝ)


abbrev Positions (J : Type) := Finset (Σ _ : J, ℕ)
def basis (s : Positions J) : J →₀ ℕ := ∑ k ∈ s, Finsupp.single k.1 1
def word (s : Positions J) (c : ℂ) : Series J := atom (basis s) ((1/4:ℂ)^s.card * c)
def piece (z : Σ _ : J, ℕ) :=
  if z.1 = i then word ((slots m).erase z) (entry m F) else 0
def partialTerm := ∑ z ∈ slots m, piece F m i z
def partialRow := ∑' m, partialTerm F m i

section
omit [Fintype J]
lemma basis_value (s : Positions J) (h : ∀ i, |u i| ≤ 1) :
    (unitPoint u h).atM (basis s) = ∏ k ∈ s, (u k.1:ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp [basis,Value.zero]
  | @insert a s ha ih =>
    rw [prod_insert ha,basis,sum_insert ha,Value.prod,← ih]
    rw [unitPoint,Occurrence.point]
    rfl

lemma word_eval (s : Positions J) (h : ∀ i, |u i| ≤ 1) (c : ℂ) :
    evaluate (unitPoint u h) (word s c) = (∏ k ∈ s, (((1/4:ℝ) • u) k.1:ℂ)) * c := by
  change test _ (atom _ _) = _
  rw [basis_eval,basis_value]
  simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_ofNat,prod_mul_distrib,prod_const]
  ring

end
omit [Fintype J] in
lemma partial_eval (h : ∀ i, |u i| ≤ 1) :
    evaluate (unitPoint u h) (partialTerm F m i) =
      slope F m ((1/4:ℝ) • u) (Pi.single i 1) := by
  simp only [partialTerm,slope,map_sum,smul_apply,smul_eq_mul,
    _root_.sum_apply,mul_sum]
  refine sum_congr rfl (fun z _ => ?_)
  change _ = _ * (_ * Complex.ofReal ((Pi.single i 1 : J → ℝ) z.1))
  by_cases d : z.1 = i
  · rw [piece,if_pos d,word_eval,d,Pi.single_eq_same,Complex.ofReal_one,mul_one,mul_comm]
  simp [piece,d]

end
end YMCS.SeriesGradient
