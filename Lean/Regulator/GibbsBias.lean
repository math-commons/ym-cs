import GibbsError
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

/-- Uniform comparison of expectations on a double cover. The only
dependence on the (temporarily capped) radius is linear in R. -/
theorem Tame.conditioning (t : Tame A b R P H)
    (s : Pairing A.proj) (symm : s.Symmetric R P)
    (μ : Measure E) [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3)
    (r : 0 < R) (o : I) (hb : 0 ≤ b) (cap : R^2 ≤ exp (b*N/2))
    (d : Continuous h) (p : ∀ i, 0 ≤ a i) (l : Lip R h a) :
    discrepancy μ R A.proj P h ≤
      4*(8*R)*exp (-(b*N/2))*cost (A.cell o hb) a := by
  haveI : Nonempty I := ⟨o⟩
  refine (close (initial μ r t.cont (A.cell o hb)) (by positivity : 0 ≤ 8*R) ?_).2 h d a p l
  intro L u g e v y q
  refine ⟨penalty μ R A.proj P g,
    t.penalty_fine s symm μ r o hb cap e y q,
    fun i _ => penalty_coarse μ r t.cont _ e y q i,?_⟩
  intro i
  have j := (u.2 _ (K_cont μ r t.cont e i) _ (shift_nn t.pos y i)
    (t.update_lip μ dim r e y q i)).trans
      (mul_le_mul_of_nonneg_left (t.charge o hb y i) u.1)
  unfold discrepancy at j
  rw [stationary μ r t.cont e i] at j
  exact (abs_sub_le _ _ _).trans (add_le_add le_rfl j)

end YMCS.Gibbs
end
