import TorusMarkFlux
import TorusMarkExcess
import TorusMarkUniform
/-! Clover estimates on the retained region, including mixed labels and transported leaves. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Stencil
open Torus Torus.Rigid Cyclic
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open Torus.Vacuum.Forest
variable {s c α P : ℝ} {m : ℕ}
variable {I : Type*} {F : Filter I} {r : I → Mesh 1} {L : Period}
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (half_conj)
open YMCS.MarkedIntegral

lemma blade_cap {U : Field N} (h : U ∉ outside N s)
    (x : Site N) (i : Axis) (q : Corners) :
    loss (blades U x i q) ≤ s := by
  simp only [blades,leaf,loss,half_conj]
  let z := back (back x (i+2) q.2) (i+1) q.1
  exact le_of_not_gt fun b => h (Set.mem_iUnion.mpr ⟨(z,i),b⟩)

theorem local_cap (A B : Corners → SU) (f : ∀ t, loss (A t) ≤ s) (g : ∀ t, loss (B t) ≤ s) :
    |component A B| ≤ 2*s := by
  have h (u v : Corners) :
      |halfTrace (A u) * halfTrace (B v) - halfTrace ((A u)⁻¹ * B v)| ≤ 2*s := by
    have w := trace_pair (A u) (B v)
    have x := (abs_le.mp (half_bounds (A u*B v))).2
    have y := (abs_le.mp (half_bounds ((A u)⁻¹*B v))).2
    have l := mul_nonneg (loss_range (A u)).1 (loss_range (B v)).1
    have p := f u
    have q := g v
    unfold loss at l p q
    exact abs_le.mpr ⟨by linarith only [l,p,q,y],by linarith only [l,p,q,w,x]⟩
  have v := Finset.abs_sum_le_sum_abs
    (fun u => ∑ t, (halfTrace (A u) * halfTrace (B t) - halfTrace ((A u)⁻¹*B t))) univ
  have u := v.trans (sum_le_sum fun z _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun t _ => h z t))
  rw [joined,abs_mul] at u
  norm_num [Corners] at u
  linarith

theorem retained_bound (b : 0 ≤ β) {U : Field N} (h : U ∉ outside N s)
    (x : Site N) (p : Label) : ‖Y β U x p‖ ≤ β * (2*s) := by
  rw [component_eq,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg b,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (local_cap _ _ (blade_cap h x _) (blade_cap h x _)) b

end YMCS.Marked.Stencil
end
