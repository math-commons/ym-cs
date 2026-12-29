import EvenBareMark
/-!
# A dense maximizing pattern controls all paired readings
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut

open Torus MeasureTheory Filter Real
open scoped Topology ComplexOrder
variable {N : Shape}


theorem paired_read (β : ℝ) (k : ℤ) (p : Bool) (a : ℝ → ℝ) (s : Pattern N) :
    pairedAmp k (weighted β p a s) =
       ((∫ U, paired β k U * product p a s U ∂prior N : ℝ):ℂ) := by
  rw [pairedAmp,← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only [pairFactor_norm,weighted,paired,Complex.ofReal_mul]
  ring

lemma paired_empty (β : ℝ) (k : ℤ) (p : Bool) (a : ℝ → ℝ) :
    pairedScore β k p a (fun _ : Place N => false) = Mirror.positive N β k := by
  rw [pairedScore,paired_read,Complex.norm_real]
  simp only [product,atMark,Bool.false_eq_true,↓reduceIte,prod_const_one,mul_one]
  exact Real.norm_of_nonneg (integral_nonneg fun U => paired_nonneg β k U)

theorem paired_dense (l : EvenBox N) (β : ℝ) (k : ℤ) {a : ℝ → ℝ} (ha : Continuous a)
    (lo : ∀ x, 0 ≤ a x)
    (h : ∀ t : Pattern N, Fintype.card (Site N) ≤ 2 * count t → pairedScore β k true a t ≤ Mirror.positive N β k)
    (s : Pattern N) : pairedScore β k true a s ≤ Mirror.positive N β k := by
  obtain ⟨t,m,_⟩ := least_max (pairedScore (N:=N) β k true a)
  by_cases u : ∃ e, t e = true
  · obtain ⟨e,q⟩ := u
    obtain ⟨v,f,g⟩ := dense (Q:=Maximal (pairedScore β k true a)) l
      (fun c _ p => pairedCopy c ha lo p) m q
    exact (f s).trans (h v g)
  · have p : t = fun _ => false := by funext e; exact Bool.eq_false_iff.mpr (fun w => u ⟨e,w⟩)
    simpa only [p,paired_empty] using m s

lemma paired_scaled (β : ℝ) (k : ℤ) (t : ℝ) (a : ℝ → ℝ) (s : Pattern N) :
    pairedScore β k true (boost t a) s = exp (t * count s) * pairedScore β k true a s := by
  have u : pairedAmp k (weighted β true (boost t a) s) =
      (exp (t * count s) : ℂ) * pairedAmp k (weighted β true a s) := by
    unfold pairedAmp
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun U => ?_)
    simp only [weighted,scaling,Complex.ofReal_mul]
    ring
  rw [pairedScore,u,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  rfl

#print axioms paired_read
#print axioms paired_empty
#print axioms paired_dense
#print axioms paired_scaled

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
