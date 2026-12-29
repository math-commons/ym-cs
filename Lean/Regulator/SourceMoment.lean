import StepRatio
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
The first source coefficient equals the expectation with insertion in
the ordinary source-free integral. The last coefficient includes every
order from two on, so summing the three is exact at physical coupling.
-/

namespace YMCS.SourceMoment
open ThreeTerms Counters Coefficients NormedSpace MeasureTheory Finset

noncomputable section

theorem powers (x : R) (n : ℕ) :
    base (x^n) = (base x)^n ∧ total (x^n) = (total x)^n ∧
    first (x^(n+1)) = (n+1 : ℂ) * first x * (base x)^n := by
  induction n with
  | zero => simp [read_one.1,read_one.2.2.2]
  | succ n ih =>
    have b : base (x^(n+1)) = (base x)^(n+1) := by
      rw [pow_succ,(multiply _ _).1,ih.1,pow_succ]
    refine ⟨b,?_,?_⟩
    · rw [pow_succ,(multiply _ _).2.2,ih.2.1,pow_succ]
    · rw [pow_succ x (n+1),(multiply _ _).2.1,ih.2.2,b,pow_succ (base x),Nat.cast_succ]
      ring

variable [Weight (Counter 2)]

theorem lift_scalar (L : R →ₗ[ℝ] ℂ) (x : R)
    (p : ∀ n : ℕ, L (x^n) = (L x)^n) :
    L (exp x) = Complex.exp (L x) := by
  have h := (exp_series_hasSum_exp' (𝕂 := ℝ) x).map L L.continuous_of_finiteDimensional
  simp only [Function.comp_def,map_smul,p] at h
  rw [Complex.exp_eq_exp_ℂ]
  exact h.unique (exp_series_hasSum_exp' (𝕂 := ℝ) _)

theorem exponential (x : R) :
    base (exp x) = Complex.exp (base x) ∧
    total (exp x) = Complex.exp (total x) ∧
    first (exp x) = Complex.exp (base x) * first x := by
  refine ⟨lift_scalar base x (fun n => (powers x n).1),
    lift_scalar total x (fun n => (powers x n).2.1),?_⟩
  have h := (OrderedExp.shifted x).map first first.continuous_of_finiteDimensional
  simp only [Function.comp_def,map_sub,read_one.2.1,sub_zero,map_smul,(powers x _).2.2] at h
  rw [Complex.exp_eq_exp_ℂ]
  apply h.unique
  apply ((expSeries_div_hasSum_exp (base x)).mul_right (first x)).congr_fun
  intro n
  rw [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast,Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_succ]
  have nz : (n:ℂ)+1 ≠ 0 := Nat.cast_add_one_ne_zero _
  field_simp

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

def Z (ν : Measure Ω) (P : Ω → ℝ) (F : Ω → ℂ) :=
  ∫ X, Complex.exp (P X + F X) ∂ν

def mass (ν : Measure Ω) (P : Ω → ℝ) := ∫ X, Real.exp (P X) ∂ν

def insertTerm (P : Ω → ℝ) (F : Ω → ℂ) (X : Ω) : ℂ := Real.exp (P X) * F X

def average (ν : Measure Ω) (P : Ω → ℝ) (F : Ω → ℂ) :=
  (∫ X, insertTerm P F X ∂ν) / (mass ν P : ℂ)

structure Control (ν : Measure Ω) (P : Ω → ℝ) (F : Ω → ℂ) (N q : ℝ) : Prop where
  pos : mass ν P ≠ 0
  unit : Z ν P F ≠ 0
  int : Integrable (insertTerm P F) ν
  first_le : ‖average ν P F‖ ≤ N/(2*q)
  linear : |Real.log ‖Z ν P F‖ - Real.log ‖(mass ν P : ℂ)‖ - (average ν P F).re| ≤ N/q^2

theorem read_integral (X : Ω → R) (P : Ω → ℝ) (F : Ω → ℂ)
    (b : ∀ x, base (X x) = P x)
    (f : ∀ x, first (X x) = F x)
    (e : ∀ x, total (X x) = P x + F x)
    (nonzero : base (∫ x, exp (X x) ∂ν) ≠ 0) :
    let I := ∫ x, exp (X x) ∂ν
    base I = (mass ν P : ℂ) ∧ total I = Z ν P F ∧
    first I = (∫ x, insertTerm P F x ∂ν) ∧ Integrable (insertTerm P F) ν := by
  have int : Integrable (fun x => exp (X x)) ν := by
    by_contra bad
    exact nonzero (by rw [integral_undef bad,map_zero])
  have g (L : R →ₗ[ℝ] ℂ) :
      L (∫ x, exp (X x) ∂ν) = ∫ x, L (exp (X x)) ∂ν :=
    (L.toContinuousLinearMap.integral_comp_comm int).symm
  have bb (x : Ω) : base (exp (X x)) = ↑(Real.exp (P x)) := by
    rw [(exponential _).1,b,Complex.ofReal_exp]
  have ee (x : Ω) : total (exp (X x)) = Complex.exp (P x + F x) := by
    rw [(exponential _).2.1,e]
  have ff (x : Ω) : first (exp (X x)) = insertTerm P F x := by
    rw [(exponential _).2.2,b,f,← Complex.ofReal_exp]
    rfl
  refine ⟨?_,?_,?_,?_⟩
  · simp only [g,bb,mass]
    exact integral_ofReal (𝕜 := ℂ)
  · simp only [g,ee,Z]
  · simp only [g,ff]
  · have a : Integrable (fun x => first (exp (X x))) ν :=
      first.toContinuousLinearMap.integrable_comp int
    simpa only [ff] using a

open Monomials
attribute [local instance] ArrayLog.meas ArrayLog.borelSpace
variable {ι α E : Type*} [LinearOrder ι] [Fintype ι] [Countable α]
  [NormedAddCommGroup E] [MeasurableSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E]

omit [Weight (Counter 2)] in
theorem control {q : ℝ} (hq : 1 ≤ q) (μ : Measure E) [μ.IsAddHaarMeasure]
    {r : ℝ} (hr : 0 < r) (dim : Module.finrank ℝ E = 3)
    (P : (ι → E) → ℝ) (F : (ι → E) → ℂ) :
    letI := ThreeTerms.weight q hq
    ∀ (V : Data ι α E R), Thermal.Mix V →
    (∀ x ∈ Metric.closedBall (0:E) r, V.Q x = max 1 ‖x‖) →
    (∀ x, base (V.sum univ x) = P x) →
    (∀ x, first (V.sum univ x) = F x) →
    (∀ x, total (V.sum univ x) = P x + F x) →
    Control (Conditioned.product μ r) P F (Fintype.card ι) q := by
  letI := ThreeTerms.weight q hq
  intro V T same b f e
  obtain ⟨p,t,s,a⟩ := StepRatio.all_links hq V T μ hr dim same
  obtain ⟨u,v,w,i⟩ := read_integral _ P F b f e p
  unfold ThreeTerms.error ThreeTerms.slope at a
  unfold ThreeTerms.slope at s
  rw [u] at p
  rw [v] at t
  rw [w,u] at s
  rw [u,v,w] at a
  exact ⟨fun h => p (by rw [h,Complex.ofReal_zero]),t,i,s,a⟩

end
end YMCS.SourceMoment
