import SheetCondition
import SheetMeans
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Function Conditioned Conditioning
namespace Sheets

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {R : ℝ}
    {P h : (I → E) → ℝ}
variable {N b : ℝ} {A : Cover I J N} {a : I → ℝ} {H : I → I → ℝ}
    {m : ℕ}

theorem penalty_fine (t : Tame A b R P H)
    (deg : Degree A.proj m) (symm : Exchange A.proj R P)
    (μ : Measure E) [μ.IsAddHaarMeasure] (r : 0 < R)
    (o : I) (hb : 0 ≤ b) (cap : R^2 ≤ exp (b*N/2))
    (d : Continuous h) (p : ∀ i, 0 ≤ a i) (l : Lip R h a)
    (i : I) (n : (A.cell o hb).near i) :
    penalty m μ R A.proj P h i ≤
      8*R*(exp (-(b*N/2))*a i + other (A.cell o hb) a i) := by
  letI := prob_cube J μ r
  have f := lower_cont m A.proj t.cont
  have g := trace_cont A.proj d
  unfold penalty repeatMean
  rw [← stationary μ r f g (A.proj i)]
  apply (cube μ r).diff f (K_cont μ r f g _) (trace_cont _ (K_cont μ r t.cont d _))
  intro y hy
  refine (conditioned t deg symm μ r hb cap d p l i hy).trans ?_
  have q := siblings_cost (a := a) o i hb n
  rw [q]
  have c : 0 ≤ other (A.cell o hb) a i := by
    rw [← q]
    exact sum_nonneg (fun j _ => p j)
  linarith only [mul_nonneg r.le c]

/-- Uniform comparison of expectations on a finite regular cover. The only
dependence on the (temporarily capped) radius is linear in R. -/
theorem conditioning (t : Tame A b R P H)
    (deg : Degree A.proj m) (symm : Exchange A.proj R P)
    (μ : Measure E) [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3)
    (r : 0 < R) (o : I) (hb : 0 ≤ b) (cap : R^2 ≤ exp (b*N/2))
    (d : Continuous h) (p : ∀ i, 0 ≤ a i) (l : Lip R h a) :
    discrepancy m μ R A.proj P h ≤
      4*(8*R)*exp (-(b*N/2))*cost (A.cell o hb) a := by
  haveI : Nonempty I := ⟨o⟩
  refine (close (initial (m := m) μ r t.cont (A.cell o hb)) (by positivity : 0 ≤ 8*R) ?_).2 h d a p l
  intro L u g e v y q
  refine ⟨penalty m μ R A.proj P g,
    penalty_fine t deg symm μ r o hb cap e y q,
    fun i _ => penalty_coarse μ r t.cont _ e y q i,?_⟩
  intro i
  have j := (u.2 _ (K_cont μ r t.cont e i) _ (shift_nn t.pos y i)
    (t.update_lip μ dim r e y q i)).trans
      (mul_le_mul_of_nonneg_left (t.charge o hb y i) u.1)
  unfold discrepancy at j
  rw [stationary μ r t.cont e i] at j
  exact (abs_sub_le _ _ _).trans (add_le_add le_rfl j)

end Sheets
end YMCS.Gibbs
end
