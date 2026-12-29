import GibbsSharper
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

def Density (A : Cover I J N) (b R : ℝ) (h : (I → E) → ℝ) : Prop :=
  ∃ P H, Controlled A b R P H ∧ (∀ z, 1 ≤ z → z ≤ R → Tight z P) ∧ ∃ c : ℝ, 0 < c ∧
    ∀ x ∈ box I R, h x = c*exp (P x)

def folded (proj : I → J) (h : (I → E) → ℝ) (y : J → E) :=
  √(h (pull proj y))

omit [DecidableEq I] in
lemma log_value (μ : Measure E) [μ.IsAddHaarMeasure] (r : 0 < R)
    (d : Continuous P) {c : ℝ} (p : 0 < c)
    (e : ∀ x ∈ box I R, h x = c*exp (P x)) :
    Integrable h (product μ R) ∧ 0 < (∫ x, h x ∂product μ R) ∧
      log (∫ x, h x ∂product μ R) = log c + free μ R P := by
  letI := prob_cube I μ r
  have w := cube (I := I) μ r
  have g : h =ᵐ[product μ R] fun x => c*exp (P x) := w.full.mono e
  have f : (∫ x, h x ∂product μ R) = c*part (product μ R) P := by
    rw [integral_congr_ae g,integral_const_mul]; rfl
  exact ⟨((w.int d.rexp).const_mul c).congr g.symm, f.symm ▸ mul_pos p (w.pos d),
    f ▸ Real.log_mul p.ne' (w.pos d).ne'⟩

omit [Fintype J] [DecidableEq J] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ E] in
lemma Density.pos (w : Density A b R h) {x : I → E} (hx : x ∈ box I R) :
    0 < h x := by
  obtain ⟨_,_,_,_,_,p,e⟩ := w
  rw [e x hx]
  exact mul_pos p (exp_pos _)

theorem Density.bound (w : Density A b R h) (zero : ∀ i, A.d i i = 0)
    (s : Pairing A.proj) (symm : s.Symmetric R h)
    (size : (Fintype.card I : ℝ) = 2*(Fintype.card J : ℝ))
    (μ : Measure E) [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3)
    (r : 1 ≤ R) (hb : 0 ≤ b) (n : 0 ≤ N) :
    let g := folded A.proj h
    Integrable g (product μ R) ∧ 0 < (∫ y, g y ∂product μ R) ∧
    Integrable h (product μ R) ∧ 0 < (∫ x, h x ∂product μ R) ∧
    |log (∫ y, g y ∂product μ R) - log (∫ x, h x ∂product μ R)/2| ≤
      Fintype.card J * (288*exp (-(b*N/4))) := by
  obtain ⟨P,H,t,_,c,p,e⟩ := w
  have f : s.Symmetric R P := by
    intro x hx
    apply Real.exp_injective
    apply mul_left_cancel₀ p.ne'
    rw [← e _ (show x ∘ s.swap ∈ box I R from fun j => hx (s.swap j)),← e _ hx]
    exact symm x hx
  have d := (t R r le_rfl).cont
  have l := zero_lt_one.trans_le r
  have m (y : J → E) (hy : y ∈ box J R) :
      folded A.proj h y = √c * exp (lower A.proj P y) := by
    rw [folded,e _ (pull_in hy _),Real.sqrt_mul p.le,lower]
    congr 1
    rw [Real.sqrt_eq_iff_eq_sq (exp_pos _).le (exp_pos _).le,sq,← exp_add]
    congr 1
    ring
  obtain ⟨i,j,k⟩ := log_value μ l d p e
  obtain ⟨u,v,z⟩ := log_value μ l (lower_cont _ d) (Real.sqrt_pos.mpr p) m
  refine ⟨u,v,i,j,?_⟩
  rw [k,z,Real.log_sqrt p.le,add_div,add_sub_add_left_eq_sub]
  exact comparison t zero s f size μ dim r hb n

end YMCS.Gibbs
end
