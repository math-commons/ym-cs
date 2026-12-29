import AttachRows
import LocalTag

/-!
# The single-field fluctuation, including its constant term
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Rows
open YMCS.Vertices YMCS.CountableRows Real Torus Torus.Vacuum
variable {ι α η Y : Type} {n : ℕ}
variable (V : Input ι α Colour.Triple ℂ) (W : Input ι η Colour.Triple ℂ)
    (g : η → Fin n) (P : Parameters)

variable [LinearOrder ι] [Fintype ι] [Countable α]
    (e : Fin n ↪ ι) (tag : α → Option (Fin n)) (v : α → ℂ)
    (row : Row V P) (slack : P.t < P.u)
    (hit : TagMoment.Support V e tag) (hv : ∀ a, ‖v a‖ ≤ 1)
open TagMoment

include row slack hit hv

theorem first_moment (i : Fin n) :
    ‖LocalTag.moment V P tag volume i v‖ ≤ (P.t/P.u)^2 := by
  have z := LocalTag.update V P e tag volume Slice.triple_dim row slack hit i
    (p:=fun _ => (0:ℝ)) (L:=fun _ => {(0:ℝ)}) (D:=fun _ => 0) (v:=v)
    (σ:=0) le_rfl (fun _ => le_rfl) (by simp) (by simp) (by simpa using hv)
  simp only [zero_mul,Real.exp_zero,mul_one] at z
  exact (z.1.norm_le_of_bounded z.2.1.hasSum (fun _ => le_rfl)).trans z.2.2

theorem mass :
    let ν := Conditioned.product (ι:=ι) volume (P.δ/P.t)
    (∫ X, density V P tag v X ∂ν) ≠ 0 := by
  have u : ∀ a, ‖marked tag v (fun _ => 0) a‖ ≤ 1 := by
    intro a
    unfold marked
    split
    · exact hv a
    · simp
  have h := TagStep.nz e V P volume Slice.triple_dim row slack _ u ∅
  rw [generate V P e tag v row hv volume hit] at h
  simpa [TiltProduct.gen,MarkedIntegral.tilt] using h

theorem shifted_moment (i : Fin n) (c : ℂ) :
    let ν := Conditioned.product (ι:=ι) volume (P.δ/P.t)
    let Z := TiltProduct.law ν (density V P tag v)
    ‖(∫ X, Z X * (TagMoment.F V P tag v i X + c) ∂ν) - c‖ ≤ (P.t/P.u)^2 := by
  intro ν Z
  have a : (∫ X, density V P tag v X ∂ν) ≠ 0 := mass V P e tag v row slack hit hv
  have h : Integrable (density V P tag v) ν := by
    by_contra k
    exact a (integral_undef k)
  have z : Integrable Z ν := h.div_const _
  have eq : (∫ X, Z X ∂ν) = 1 := by
    unfold Z TiltProduct.law
    rw [integral_div,div_self a]
  have f : Integrable (fun X => Z X * TagMoment.F V P tag v i X) ν :=
    MarkedIntegral.times z (TagMoment.finite V P tag v row hv (some i))
  simp only [mul_add]
  rw [integral_add f (z.mul_const c),integral_mul_const,eq,one_mul,add_sub_cancel_right]
  exact first_moment V P e tag v row slack hit hv i

#print axioms first_moment
#print axioms mass
#print axioms shifted_moment

end YMCS.Marked.Rows
