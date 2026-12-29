import OrderProduct

open Filter Finset Topology
open scoped Classical
namespace YMCS.Degrees
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution MeanSeries Evaluation SeriesGradient
variable {J : Type}

variable {I : Type} {d e : ℕ} {F : Series I} {G : I → Series J}

lemma order_cut (F : Series J) (n : ℕ) : Starts n (fromDegree n F) :=
  fun _ h => low_zero n F h

lemma Starts.block_order (a : Starts d F) (b : ∀ i, Starts e (G i)) (m : I →₀ ℕ) :
    Starts (d*e) (block F G m) := by
  by_cases z : entry m F = 0
  · intro n _
    rw [block,z,atom,AddMonoidAlgebra.single_zero,UniformSpace.Completion.coe_zero,zero_mul]
    exact map_zero (projection n)
  have f := starts_product (slots m) (T := fun z => G z.1) (fun z _ => b z.1)
  exact ((starts_atom (0 : J →₀ ℕ) (entry m F)).product f).smaller
    (le_add_left (Nat.mul_le_mul_right e (show d ≤ deg m from le_of_not_gt fun u => z (a m u))))

theorem Starts.compose (a : Starts d F) (b : ∀ i, Starts e (G i)) :
    Starts (d*e) (subst F G) := by
  by_cases t : Summable (block F G)
  · exact starts_limit t.hasSum (a.block_order b)
  rw [subst,tsum_eq_zero_of_not_summable t]
  exact fun m _ => map_zero (projection m)

theorem Starts.substitute (a : Starts d F) (b : ∀ i, Starts 1 (G i)) :
    Starts d (subst F G) := by
  simpa only [mul_one] using a.compose b

end
end YMCS.Degrees
