import CellGrid
import CellRelative
import CellRotate
set_option autoImplicit false
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Torus.Bridge.Chart
open Strip Plane Vacuum.Forest.Coupling Vacuum.Comparison
open YMCS.StripPrice.Cut
noncomputable section
variable {β : ℝ} {r j a b s : ℕ} {N : Shape}

/-- Real part of the unpaired polynomial trace, with no change of
normalization when the direction used for time changes. -/
def signedSum (β : ℝ) (r j : ℕ) (N : Shape) :=
  (∫ U : Field N, charge β j r U ∂prior N).re

lemma signed_pos (p : 0 ≤ β) (r j : ℕ) (N : Shape) : 0 < signedSum β r j N := by
  obtain ⟨z,e,h⟩ := trace_lower p j r N
  rw [signedSum,e,Complex.ofReal_re]
  exact (pow_pos (slice_pos β N) _).trans_le h

lemma signed_limit (p : 0 ≤ β) (k : ℤ) (N : Shape) :
    Tendsto (fun j => signedSum β k.natAbs j N) atTop (𝓝 (Z N β k).re) := by
  have u := Complex.continuous_re.continuousAt.tendsto.comp (charge_limit p k.natAbs N)
  rw [charge_sign]
  split
  · rw [Complex.conj_re]
    exact u
  exact u

lemma signed_order (p : Rigid.Order) : signedSum β r j (N ∘ p) = signedSum β r j N := by
  obtain ⟨b,h⟩ := Rigid.partner_order (N := N) p
  have law := Rigid.axis_law (N := N) p
  have t : Continuous (charge β j r (N := N ∘ p)) := by
    unfold charge
    exact (Complex.continuous_ofReal.comp (polynomial_cont _ _)).mul
      (dirac_continuous.matrix_det.pow _)
  have g := t.integrable_of_hasCompactSupport (μ := prior (N ∘ p)) (.of_compactSpace _)
  rw [signedSum,signedSum,← law.map_eq, integral_map law.measurable.aemeasurable]
  · cases b
    · simp only [charge,Rigid.polynomial_order,h,Rigid.partner,Bool.false_eq_true,if_false]
    have e : (fun U : Field N => charge β j r (Rigid.axisMap p U)) =
        fun U => conj (charge β j r U) := by
      funext U
      simp [charge,Rigid.polynomial_order,h,Rigid.partner]
    rw [e,integral_conj,Complex.conj_re]
  · rw [law.map_eq]
    exact g.aestronglyMeasurable

set_option maxHeartbeats 500000 in
theorem signed_panel (p : 0 ≤ β) (j r a b : ℕ) :
    ∃ H : Heat, ∀ s : ℕ, 0 < s →
      trace (H.T ^ s) = (signedSum β r j (dim s a b) : ℂ) := by
  let D := dim 1 a b
  obtain ⟨J,f,d,b₀,F,h,_⟩ := unpaired (filled (Row D)) r
  obtain ⟨I,u,⟨T⟩⟩ := choose_gate (model (N := D) p j h)
  refine ⟨⟨I,u,inferInstance,T.heat (sides D),T.positive⟩,?_⟩
  rintro (_|n) q
  · omega
  obtain ⟨z,w,_⟩ := trace_lower p j r (dim (n+1) a b)
  rw [signedSum,w,Complex.ofReal_re,← w,charged (height a b q) p j h]
  exact T.trace_powers n

end
end YMCS.Torus.Bridge.Chart
