import CompatibleScale

open Filter Finset Topology
open scoped Classical
namespace YMCS.Jacobian
open SeriesGradient
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution MeanSeries Evaluation
variable {J : Type} [Fintype J] (F : Series J) (m : J →₀ ℕ) (i : J)
  (u : J → ℝ)


def halfWord (s : Positions J) (c : ℂ) : Series J := atom (basis s) ((1/2:ℂ)^s.card * c)
def halfPiece (z : Σ _ : J, ℕ) :=
  if z.1 = i then halfWord ((slots m).erase z) (entry m F) else 0
def halfTerm := ∑ z ∈ slots m, halfPiece F m i z
def row := ∑' m, halfTerm F m i

omit [Fintype J] in
lemma halfWord_eval (s : Positions J) (h : ∀ i, |u i| ≤ 1) (c : ℂ) :
    evaluate (unitPoint u h) (halfWord s c) = (∏ k ∈ s, (((1/2:ℝ) • u) k.1:ℂ)) * c := by
  change test _ (atom _ _) = _
  rw [basis_eval,basis_value]
  simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_ofNat,prod_mul_distrib,prod_const]
  ring

omit [Fintype J] in
lemma half_eval (h : ∀ i, |u i| ≤ 1) :
    evaluate (unitPoint u h) (halfTerm F m i) =
      slope F m ((1/2:ℝ) • u) (Pi.single i 1) := by
  simp only [halfTerm,SeriesGradient.slope,map_sum,smul_apply,smul_eq_mul,
    _root_.sum_apply,mul_sum]
  refine sum_congr rfl (fun z _ => ?_)
  change _ = _ * (_ * Complex.ofReal ((Pi.single i 1 : J → ℝ) z.1))
  by_cases d : z.1 = i
  · rw [halfPiece,if_pos d,halfWord_eval,d,Pi.single_eq_same,Complex.ofReal_one,mul_one,mul_comm]
  simp [halfPiece,d]

end
end YMCS.Jacobian
