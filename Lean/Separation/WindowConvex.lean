import WindowHankel
/-! The full matrix has nonnegative second differences, including odd offsets. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked

variable {N : Shape} {β : ℝ} {l r n : ℕ} {R h : ℤ} {ι : Type}
    {K : ℤ → ι → ι → ℂ}

variable [Fintype ι]

theorem Hankel.positive (p : Hankel R K) {t : ℤ} (q : |t| ≤ R) :
    LinkRP.formPositive (K t) := by
  rw [abs_le] at q
  have y := p (fun i : ι => i) (fun _ => t/2) (fun _ => abs_le.mpr (by omega))
    (t%2) (by omega)
  simpa only [show t/2+t/2+t%2=t by omega] using y

theorem Hankel.mid (p : Hankel R K) (z : ι → ℂ) {t d : ℤ}
    (a : |t| ≤ R) (b : |t+d+d| ≤ R) :
    2 • quad (K (t+d)) z ≤ quad (K t) z + quad (K (t+d+d)) z := by
  rw [abs_le] at a b
  let m := t/2
  let x : ι ⊕ ι → ℤ := Sum.elim (fun _ => m) (fun _ => m+d)
  have q (i) : |x i| ≤ R := by
    cases i <;> apply abs_le.mpr <;> simp only [x,Sum.elim_inl,Sum.elim_inr,m] <;> omega
  have y := p (Sum.elim id id) x q (t%2) (by omega) (Sum.elim z (-z))
  simp only [Fintype.sum_sum_type,x,Sum.elim_inl,Sum.elim_inr,id_eq,Pi.neg_apply,
    map_neg,neg_mul,mul_neg,show m+m+t%2=t by dsimp [m]; omega,
    show m+(m+d)+t%2=t+d by dsimp [m]; omega,
    show m+d+m+t%2=t+d by dsimp [m]; omega,
    show m+d+(m+d)+t%2=t+d+d by dsimp [m]; omega,
    sum_neg_distrib,sum_add_distrib] at y
  rw [← sub_nonneg]
  refine y.trans_eq ?_
  unfold quad
  rw [two_smul]
  abel

#print axioms Hankel.positive
#print axioms Hankel.mid

end YMCS.Torus.WilsonLoop.Time.Separation

