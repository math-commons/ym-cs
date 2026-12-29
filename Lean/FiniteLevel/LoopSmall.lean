import LoopWall
/-!
# An admissibility estimate for any contractible contour and its wall restriction
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop
open LatticePaths Vacuum
variable {N : Shape}

open Bridge
open YMCS.Marked.FiniteLevel.FiveBox
open SiteCut Wall

variable {d : ℕ} (e : (N 2).val = twice d + 1) (l : ℕ) (β r : ℝ)


def Contour.balanced (C : Contour N) :=
  (links (1:Field N)).balanced C.word

lemma Contour.norm_error (C : Contour N) (U : Field N) :
    ‖C.value U - 1‖ = 1 - (C.value U).re := by
  have q : ((C.value U).re : ℂ) = C.value U := Complex.conj_eq_iff_re.mp (C.real U)
  have h : (C.value U).re ≤ 1 := (Complex.re_le_norm _).trans (C.bound _)
  calc
    _ = ‖(((C.value U).re - 1 : ℝ) : ℂ)‖ := by rw [Complex.ofReal_sub,Complex.ofReal_one,q]
    _ = _ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]

theorem Contour.small (C : Contour N) (b : C.balanced) (U : Field N)
    (p : 0 < r) (a : admitted r U ≠ 0) :
    ‖C.value U - 1‖ ≤ (C.word.length : ℝ)^4 * (2*r) := by
  have c : (links U).balanced (C.word ++ (links U).backward []) := by
    rw [show (links U).backward [] = [] from rfl,List.append_nil]
    exact b
  have q := Torus.comparison U C.point C.word [] (by positivity : 0 ≤ 2*r)
    (by rw [C.closes]; simp [Links.endAt]) c
    (fun _ _ _ => face_defect p a _ _ _)
  simp only [List.length_nil,Nat.cast_zero,add_zero] at q
  change ‖(C.hol U).val - 1‖^2 ≤ _ at q
  rw [wilson_norm] at q
  rw [C.norm_error,C.half]
  linarith only [q]

lemma support (x : Plane.Links N) (h : fixed e l β r x ≠ 0) :
    ∃ U : Field N, admitted r U ≠ 0 ∧ Plane.links e U 0 = x := by
  by_contra! q
  apply h
  rw [fixed]
  have z (U : Field N) : admitted r (hold e x U) = 0 := by
    by_contra t
    exact q _ t (by rw [hold_rows,if_pos rfl])
  simp only [z,Complex.ofReal_zero,mul_zero,integral_zero]

theorem Spatial.small (C : Spatial N) (b : C.balanced) (p : 0 < r) (x : Plane.Links N)
    (h : fixed e l β r x ≠ 0) :
    ‖C.eval x - 1‖ ≤ (C.word.length : ℝ)^4 * (2*r) := by
  obtain ⟨U,a,rfl⟩ := support e l β r x h
  rw [C.actual]
  exact Contour.small r C.toContour b U p a

#print axioms Contour.norm_error
#print axioms Contour.small
#print axioms support
#print axioms Spatial.small

end YMCS.Torus.WilsonLoop
