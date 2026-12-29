import GibbsDensity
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


def integralMean (μ : Measure E) (R : ℝ) (g h : (I → E) → ℝ) :=
  (∫ x, h x * g x ∂product μ R) / (∫ x, g x ∂product μ R)

omit [DecidableEq I] in
lemma integralMean_eq (μ : Measure E) [μ.IsAddHaarMeasure] (r : 0 < R)
    {g : (I → E) → ℝ} {c : ℝ} (p : 0 < c)
    (e : ∀ x ∈ box I R, g x = c*exp (P x)) (h : (I → E) → ℝ) :
    integralMean μ R g h = avg (product μ R) P h := by
  have a : g =ᵐ[product μ R] fun x => c*exp (P x) := (cube μ r).full.mono e
  have w : (fun x => h x * g x) =ᵐ[product μ R] fun x => c * (h x * exp (P x)) := by
    filter_upwards [a] with x hx
    simp only [hx,mul_left_comm (h x) c]
  rw [integralMean,integral_congr_ae w,integral_congr_ae a,integral_const_mul,
    integral_const_mul,mul_div_mul_left _ _ p.ne']
  rfl

theorem Density.test {g : (I → E) → ℝ} (w : Density A b R g)
    (s : Pairing A.proj) (symm : s.Symmetric R g)
    (μ : Measure E) [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3)
    (r : 1 ≤ R) (hb : 0 ≤ b) (n : 0 ≤ N) (o : I)
    (d : Continuous h) (p : ∀ i, 0 ≤ a i) (l : Lip R h a) :
    |integralMean μ R (folded A.proj g) (traceTest A.proj h) - integralMean μ R g h| ≤
      4128*exp (-(b*N/4))*cost (A.cell o hb) a := by
  obtain ⟨P,H,t,k,c,y,e⟩ := w
  have f : s.Symmetric R P := by
    intro x hx
    apply Real.exp_injective
    apply mul_left_cancel₀ y.ne'
    rw [← e _ (show x ∘ s.swap ∈ box I R from fun j => hx (s.swap j)),← e _ hx]
    exact symm x hx
  have m (v : J → E) (hv : v ∈ box J R) :
      folded A.proj g v = √c * exp (lower A.proj P v) := by
    rw [folded,e _ (pull_in hv _),Real.sqrt_mul y.le,lower]
    congr 1
    rw [Real.sqrt_eq_iff_eq_sq (exp_pos _).le (exp_pos _).le,sq,← exp_add]
    congr 1
    ring
  have z := zero_lt_one.trans_le r
  rw [integralMean_eq μ z y e,integralMean_eq μ z (Real.sqrt_pos.mpr y) m]
  exact observation t k s f μ dim r hb n o d p l

end YMCS.Gibbs
end
