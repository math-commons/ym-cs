import CellQuadratic
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

open WilsonSlice TimeCycle
open scoped Kronecker

open Strip
variable {A : Type} [MeasurableSpace A] {c : ℝ}

def shiftMask (p : 0 < c) {f : A → ℝ} (m : Measurable f) (h : ∀ x, |f x| ≤ c) :
    Mask A where
  f x := (f x + c) / (2*c)
  meas := (m.add_const _).div_const _
  pos x := div_nonneg (by linarith [(abs_le.mp (h x)).1]) (by positivity)
  hi x := (div_le_one (by positivity)).mpr (by linarith [(abs_le.mp (h x)).2])

lemma separate (p : 0 < c) {f : A → ℂ} (m : Measurable f) (h : ∀ x, ‖f x‖ ≤ c) :
    ∃ (a : Fin 3 → Mask A) (z : Fin 3 → ℂ), f = mixture a z := by
  let R := shiftMask p (Complex.continuous_re.measurable.comp m) (fun x => (Complex.abs_re_le_norm _).trans (h x))
  let I := shiftMask p (Complex.continuous_im.measurable.comp m) (fun x => (Complex.abs_im_le_norm _).trans (h x))
  refine ⟨![R,I,.empty],![2*c,2*c*Complex.I,-(c:ℂ)-c*Complex.I],?_⟩
  funext x
  simp [mixture,Fin.sum_univ_succ,R,I,shiftMask,Mask.empty]
  have v : (c:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  conv_lhs => rw [← Complex.re_add_im (f x)]
  field_simp
  ring

end Bridge

end
end YMCS.Torus
