import WilsonEvaluation

open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree
noncomputable section
variable {N : Shape}

open YMCS.Ward.Path YMCS.RootCount YMCS.AbsoluteSeries YMCS.KernelRows
open YMCS.SpectralRows YMCS.SpatialCost Real
open YMCS.RowSubstitution YMCS.Evaluation YMCS.AbsoluteComposition
open YMCS.MeanSeries
variable {J : Type} {r ρ : ℝ}

section
variable {M : Type*} [AddCommMonoid M]

def reflected (F : A M) := ∑' m, atom m (star (entry m F))

lemma reflected_sum (F : A M) : HasSum (fun m => atom m (star (entry m F))) (reflected F) :=
  (Summable.of_norm_bounded (absolute F).1 (fun m => by
    rw [norm_atom,norm_star])).hasSum

lemma reflect_entry (F : A M) (n : M) : entry n (reflected F) = star (entry n F) := by
  have h := (projection n).hasSum (reflected_sum F)
  change HasSum (fun m => entry n (atom m (star (entry m F)))) (entry n (reflected F)) at h
  rw [← h.tsum_eq,tsum_eq_single n]
  · simp [readAtom]
  · intro m h
    simp [readAtom,h]

lemma reflect_cost (t : Weight M) (F : A M) : cost t (reflected F) = cost t F := by
  simp only [cost,reflect_entry,norm_star]

lemma reflect_sub (F G : A M) : reflected (F-G) = reflected F - reflected G := by
  apply (reconstruct _).unique
  have h := reconstruct (reflected F - reflected G)
  have e (m : M) (U V : A M) : entry m (U - V) = entry m U - entry m V :=
    map_sub (projection m) U V
  simp only [e,reflect_entry,star_sub] at h ⊢
  exact h

def level (k : ℤ) (F : A M) := (k.natAbs:ℝ) • (if k < 0 then reflected F else F)

lemma level_cost (t : Weight M) (k : ℤ) (F : A M) :
    cost t (level k F) = (k.natAbs:ℝ) * cost t F := by
  rw [level,scaleCost,abs_of_nonneg (by positivity)]
  split
  · rw [reflect_cost]
  · rfl

lemma level_sub (k : ℤ) (F G : A M) : level k (F-G) = level k F - level k G := by
  unfold level
  split <;> simp only [reflect_sub,smul_sub]

end

def RealPoint (v : Value (J →₀ ℕ)) := ∀ m, star (v.atM m) = v.atM m

lemma unit_real (x : J → ℝ) (hx : ∀ i, |x i| ≤ 1) : RealPoint (unitPoint x hx) := by
  intro m
  simp [unitPoint,Occurrence.character,Occurrence.power,Finsupp.prod]

lemma reflect_eval (v : Value (J →₀ ℕ)) (h : RealPoint v) (F : A (J →₀ ℕ)) :
    evaluate v (reflected F) = star (evaluate v F) := by
  change Evaluation.value v _ = star (Evaluation.value v F)
  rw [Evaluation.value,Evaluation.value,tsum_star]
  exact tsum_congr fun m => by rw [reflect_entry,star_mul,h,mul_comm]

lemma level_exp {I : Type*} [Fintype I] (k : ℤ) (v : Value (J →₀ ℕ)) (h : RealPoint v) (F : I → A (J →₀ ℕ)) :
    Complex.exp (∑ i, evaluate v (level k (F i))) =
      (if k < 0 then star (Complex.exp (∑ i, evaluate v (F i))) else
        Complex.exp (∑ i, evaluate v (F i))) ^ k.natAbs := by
  simp only [level,map_smul,Complex.real_smul,Complex.ofReal_natCast,← Finset.mul_sum,
    Complex.exp_nat_mul]
  split
  · simp only [reflect_eval v h,← star_sum]
    rw [Complex.star_def,Complex.exp_conj]
  · rfl


end
end YMCS.Torus.WilsonFree
