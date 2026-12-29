import TorusMarkMask
/-! Positivity and the upper bound in the actual signed expectation, with no absolute phase ratio. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Stencil
open Torus Torus.Rigid Cyclic
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open Bridge Bridge.Plane Bridge.Chart
open YMCS.Five.Exterior.Strip.Cutoff
open YMCS.Five.Exterior.Strip.Cutoff.Words
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson.Dispersion.Twist
open Thermal Conditional
variable {A B m l : ℕ}

lemma marked_unit (g : 0 ≤ β) (k : ℤ) (f : SliceTest A B) (m l : ℕ) :
    0 ≤ marked β k f m l ∧ marked β k f m l ≤ 1 := by
  obtain ⟨x,y,z⟩ := sandwich g k f m l
  have h := x.trans (y.trans z)
  constructor
  · exact (sq_nonneg _).trans h
  nlinarith only [h,sq_nonneg (marked β k f m l - 1)]

theorem normal_read (β : ℝ) (k : ℤ) (A B m l : ℕ) :
    (target β k (diag 2) (corner A B m l)).re =
      β * marked β k (normalMask A B m l) m l := by
  have r : target β k (diag 2) (corner A B m l) =
      (β:ℂ)*entryWord β k (YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.single A B (normalMask A B m l)) (Band.Event.blank A B 0) m l := by
    unfold target entryWord expected
    simp_rw [component_eq]
    rw [Half.factor_out,expectation]
    congr 2
    refine integral_congr_ae (.of_forall fun U => ?_)
    dsimp only
    rw [single_read,Complex.real_smul,mul_comm]
    exact congrArg (fun c : ℝ => (c:ℂ)*density β k U) (mask_read U).symm
  rw [r,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rfl

lemma normal_range (g : 0 ≤ β) (k : ℤ) (A B m l : ℕ) :
    0 ≤ (target β k (diag 2) (corner A B m l)).re ∧
    (target β k (diag 2) (corner A B m l)).re ≤ β := by
  rw [normal_read]
  obtain ⟨a,b⟩ := marked_unit g k (normalMask A B m l) m l
  exact ⟨mul_nonneg g a,mul_le_of_le_one_right g b⟩

end YMCS.Marked.Stencil
end
