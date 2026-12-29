import TorusMarkAxes
/-! Both cube subtraction and intrinsic centering preserve the single-mark bound at every integer level. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Stencil
open Torus Torus.Rigid Cyclic
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}


open scoped ComplexOrder

theorem target_range (g : 0 ≤ β) (k : ℤ) (h : ∀ i, 4 ≤ (N i).val) (p : Label) (x : Site N) :
    0 ≤ (target β k p x).re ∧ (target β k p x).re ≤ β := by
  by_cases e : p.val.1 = p.val.2
  · have q : p = diag p.val.1 := Subtype.ext (Prod.ext rfl e.symm)
    rw [target_const β k p x 0,q]
    exact axis_bound g k h p.val.1
  rw [Half.off_diag _ _ _ _ e,Complex.zero_re]
  exact ⟨le_rfl,g⟩

lemma diag_difference (g : 0 ≤ β) (k : ℤ) (h : ∀ i, 4 ≤ (M i).val)
    (U : Field N) (i : Axis) (x : Site N) (y : Site M) :
    ‖Y β U x (diag i) - target β k (diag i) y‖ ≤ β := by
  have t := (Complex.nonneg_iff.mp (diagonal_positive g U x i)).1
  have u := (Complex.re_le_norm (Y β U x (diag i))).trans (Y_bound g _ _ _)
  obtain ⟨l,r⟩ := target_range g k h (diag i) y
  have e := Complex.conj_eq_iff_re.mp (Y_real β U x (diag i))
  have f := Complex.conj_eq_iff_re.mp (Reversal.target_real β k (diag i) y)
  have w : |(Y β U x (diag i)).re - (target β k (diag i) y).re| ≤ β :=
    abs_le.mpr ⟨by linarith only [r,t],by linarith only [l,u]⟩
  rwa [← e,← f,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

theorem subtract_bound (g : 0 ≤ β) (k : ℤ) (h : ∀ i, 4 ≤ (M i).val)
    (U : Field N) (p : Label) (x : Site N) (y : Site M) :
    ‖Y β U x p - target β k p y‖ ≤ β := by
  by_cases e : p.val.1 = p.val.2
  · have q : p = diag p.val.1 := Subtype.ext (Prod.ext rfl e.symm)
    rw [q]
    exact diag_difference g k h _ _ _ _
  rw [Half.off_diag _ _ _ _ e,sub_zero]
  exact Y_bound g _ _ _

end YMCS.Marked.Stencil
end
