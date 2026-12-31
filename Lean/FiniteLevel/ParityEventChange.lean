import ParityEventMoment
/-!
# A common relative error scale for products of moments
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace YMCS.Conditioned
variable {Ω : Type} [MeasurableSpace Ω] {μ ν : Measure Ω} {f : Ω → ℝ}

structure Cutoff (μ ν : Measure Ω) (ε : ℝ) : Prop where
  pos : 0 ≤ ε
  small : ε ≤ 1
  event : ∃ s : Set Ω, MeasurableSet s ∧ μ.restrict s = (μ s) • ν ∧ μ.real sᶜ ≤ (ε/2)^2

structure Moment (μ : Measure Ω) (f : Ω → ℝ) (A : ℝ) : Prop where
  pos : 0 ≤ A
  first : Integrable f μ
  second : Integrable (fun x => f x^2) μ
  cost : (∫ x, f x^2 ∂μ) ≤ A^2

structure Change (ε A a b : ℝ) : Prop where
  keep : |a| ≤ 2*A
  free : |b| ≤ A
  diff : |a-b| ≤ ε*A

variable {ε A B C a b c d e u : ℝ}

theorem Cutoff.compare [IsProbabilityMeasure μ] (p : Cutoff μ ν ε) (m : Moment μ f A) :
    Change ε A (∫ x, f x ∂ν) (∫ x, f x ∂μ) := by
  obtain ⟨s,hs,t,h⟩ := p.event
  have a := small_square Set.univ m.first m.second
  rw [setIntegral_univ,probReal_univ,one_mul] at a
  have b := abs_le_of_sq_le_sq (a.trans m.cost) m.pos
  have z := event_square hs t m.first m.second
  have l : (1:ℝ)/2 ≤ μ.real s := by
    rw [probReal_compl_eq_one_sub hs] at h
    nlinarith [p.pos,p.small]
  have q := z.trans (mul_le_mul h m.cost (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _))
  rw [← mul_pow] at q
  have g := abs_le_of_sq_le_sq q (mul_nonneg (div_nonneg p.pos (by norm_num : (0:ℝ) ≤ 2))
    m.pos)
  rw [abs_mul,abs_of_nonneg measureReal_nonneg] at g
  have k := (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans g
  have w : |(∫ x, f x ∂ν) - ∫ x, f x ∂μ| ≤ ε*A := by linarith
  refine ⟨?_,b,w⟩
  have o := abs_sub_abs_le_abs_sub (∫ x, f x ∂ν) (∫ x, f x ∂μ)
  linarith [mul_le_mul_of_nonneg_right p.small m.pos]

lemma Change.pos (p : Change ε A a b) : 0 ≤ A := (abs_nonneg _).trans p.free

lemma Change.two (p : Change ε A a b) (q : Change ε B c d) :
    |a*c - b*d| ≤ 3*ε*(A*B) := by
  rw [show a*c-b*d = (a-b)*c + b*(c-d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul p.diff q.keep (abs_nonneg _) ((abs_nonneg _).trans p.diff))
    (mul_le_mul p.free q.diff (abs_nonneg _) p.pos)).trans_eq (by ring)

lemma Change.three (p : Change ε A a b) (q : Change ε B c d) (r : Change ε C e u) :
    |a*c*e - b*d*u| ≤ 7*ε*(A*B*C) := by
  rw [show a*c*e - b*d*u = (a*c-b*d)*e + b*d*(e-u) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul b d]
  have first := p.two q
  exact (add_le_add (mul_le_mul first r.keep (abs_nonneg _) ((abs_nonneg _).trans first))
    (mul_le_mul (mul_le_mul p.free q.free (abs_nonneg _) p.pos) r.diff (abs_nonneg _)
      (mul_nonneg p.pos q.pos))).trans_eq (by ring)

#print axioms Cutoff.compare
#print axioms Change.two
#print axioms Change.three
end YMCS.Conditioned
end
