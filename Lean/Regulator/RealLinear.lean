import PhysicalScalar
namespace YMCS.PhysicalScalar
open MeasureTheory SourceMoment
open scoped Topology
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {G : Ω → ℝ}
  {A E B T : Ω → ℂ} {N q K J : ℝ}

def delta (A E B : Ω → ℂ) (x : Ω) :=
  (A x).re - ((E x).re+(B x).re)/2

theorem mass_pos (a : Control ν G A N q) : 0 < mass ν G :=
  lt_of_le_of_ne (integral_nonneg (fun _ => (Real.exp_pos _).le)) a.pos.symm

theorem integrable_base (a : Control ν G A N q) :
    Integrable (fun x => Real.exp (G x)) ν := by
  by_contra h
  exact a.pos (integral_undef h)

theorem real_linear (a : Control ν G A N q) (e : Control ν G E N q)
    (b : Control ν G B N q) (t : Control ν G T N q)
    (h : ∀ᵐ x ∂ν, |q * delta A E B x| ≤ K*(T x).re + J) :
    |q * ((average ν G A).re - ((average ν G E).re + (average ν G B).re)/2)| ≤
      K*(average ν G T).re + J := by
  have ia : Integrable (variation G A) ν := a.int.re
  have ie : Integrable (variation G E) ν := e.int.re
  have ib : Integrable (variation G B) ν := b.int.re
  have it : Integrable (variation G T) ν := t.int.re
  have k : Integrable (fun x => (variation G E x + variation G B x)/2) ν := (ie.add ib).div_const 2
  let f (x : Ω) := q * (variation G A x - (variation G E x + variation G B x)/2)
  have iv : Integrable f ν := (ia.sub k).const_mul _
  have eq (x : Ω) : f x = Real.exp (G x) * (q * delta A E B x) := by
    simp only [f,variation,insertTerm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,delta]
    ring
  have v : ∀ᵐ x ∂ν, |f x| ≤ K*variation G T x + J*Real.exp (G x) := by
    filter_upwards [h] with x hx
    rw [eq,abs_mul,abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le).trans_eq ?_
    simp only [variation,insertTerm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    ring
  have d := (abs_integral_le_integral_abs (μ := ν) (f := f)).trans
    (integral_mono_ae iv.abs ((it.const_mul K).add ((integrable_base a).const_mul J)) v)
  simp only [Pi.add_apply,f] at d
  rw [integral_add (it.const_mul _) ((integrable_base a).const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_sub ia k,
    integral_div,integral_add ie ib] at d
  rw [numerator a,numerator e,numerator b,numerator t]
  refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right d (mass_pos a).le).trans_eq ?_)
  · rw [← abs_of_pos (mass_pos a)] -- combine terms over the positive denominator
    rw [← abs_div]
    congr 1
    rw [abs_of_pos (mass_pos a)]
    ring
  · change (_ + J * mass ν G) / mass ν G = _
    field_simp [a.pos]

end
end YMCS.PhysicalScalar
