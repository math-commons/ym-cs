import CellGram
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

open Vacuum.Forest.Coupling

lemma su_entries : Expansion (fun x y : SU => (y*x⁻¹).val.trace) := by
  refine ⟨Color × Color,inferInstance,fun i x => x.val i.1 i.2,
    fun i => continuous_subtype_val.matrix_elem i.1 i.2,?_⟩
  intro x y
  change (y.val * x.valᴴ).trace = ∑ i : Color × Color, conj (x.val i.1 i.2)* y.val i.1 i.2
  rw [Fintype.sum_prod_type]
  simp only [trace,diag_apply,mul_apply,conjTranspose_apply,Complex.star_def]
  simp only [mul_comm]

lemma su_cyclic (x y : SU) : (x*y).val.trace = (y*x).val.trace :=
  Matrix.trace_mul_comm x.val y.val

lemma su_inverse (x : SU) : (x⁻¹).val.trace = conj x.val.trace :=
  Matrix.trace_conjTranspose x.val

lemma su_real : Expansion (fun x y : SU => (↑(shiftCost (y*x⁻¹)) : ℂ)) := by
  have h := Expansion.one (X := SU)
  have t := Expansion.const (X := SU) (by norm_num : (0:ℝ) ≤ 1/4)
  convert h.add (t.mul (su_entries.add su_entries.conjugate)) using 1
  funext x y
  simp only [shiftCost,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_ofNat,Complex.add_conj,Complex.ofReal_mul]
  ring

theorem su_plaquette {β : ℝ} (h : 0 ≤ β) (n : ℕ) :
    Expansion (fun x y : SU => (↑(plaquette β n (y*x⁻¹)) : ℂ)) := by
  have q := Expansion.const (X := SU) (show 0 ≤ β/n by positivity)
  have t := (Expansion.one.add (q.mul su_real)).pow n
  convert (Expansion.const (Real.exp_pos (-(2*β))).le).mul t using 1
  funext x y
  simp only [plaquette,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_add,
    Complex.ofReal_div,Complex.ofReal_one]
  ring

end
end YMCS.Torus
