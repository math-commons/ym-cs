import PrincipalMode
import DiskInverse

open Finset
open scoped ComplexConjugate Classical
namespace YMCS.Torus.Schur.Window
open YMCS.Torus.Cells AliasStrip IntervalSymbol Aliases MeshCauchy
noncomputable section
variable {M : Shape} {l : ℕ+} {q : Mode M} {k i : Axis} {m : Index} {z : ℂ}

def eps (k i : Axis) (z : ℂ) := if k = i then z else 0

lemma eps_le (k i : Axis) (z : ℂ) : ‖eps k i z‖ ≤ ‖z‖ := by
  unfold eps; split <;> simp

lemma eps_diff (k i : Axis) (z : ℂ) : DifferentiableAt ℂ (eps k i) z := by
  unfold eps
  by_cases h : k = i <;> simp only [h,↓reduceIte] <;> fun_prop

def line (l : ℕ+) (q : Mode M) (k : Axis) (m : Index) (z : ℂ) : Modes :=
  fun i => lifted l q m i + eps k i z / l.val

theorem line_real (l : ℕ+) (q : Mode M) (k : Axis) (m : Index) (z : ℂ) (i : Axis) :
    (l.val:ℝ)*(line l q k m z i).re - 2*Real.pi*idx m i = freq q i + (eps k i z).re := by
  simp only [line,lifted,Complex.add_re,Complex.ofReal_re,div_eq_mul_inv,Complex.mul_re,
    ← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.ofReal_im]
  have p : (l.val:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem line_im (l : ℕ+) (q : Mode M) (k : Axis) (m : Index) (z : ℂ) (i : Axis) :
    (l.val:ℝ)*(line l q k m z i).im = (eps k i z).im := by
  simp only [line,lifted,Complex.add_im,Complex.ofReal_im,div_eq_mul_inv,Complex.mul_im,
    ← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.ofReal_re]
  have p : (l.val:ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma line_zero (l : ℕ+) (q : Mode M) (k : Axis) (m : Index) :
    line l q k m 0 = (actual l q).lifts m := by
  funext i
  simp [line,eps,actual]

theorem shifted_chart (l : ℕ+) (q : Mode M) (k : Axis) (hz : ‖z‖ ≤ 1/16)
    (hm : m ∈ (actual l q).labels) :
    Chart l.val m (line l q k m z) := by
  rcases (actual l q).valid m hm with g|g
  · exact Or.inl g
  right
  intro i
  refine ⟨(g i).size,(g i).index,?_,?_⟩
  · rw [line_real]
    refine (abs_add_le _ _).trans ?_
    have a : |freq q i| ≤ Real.pi := Complex.abs_arg_le_pi _
    have b := (Complex.abs_re_le_norm _).trans ((eps_le k i z).trans hz)
    linarith [Real.pi_gt_three]
  · rw [← abs_of_nonneg (Nat.cast_nonneg l.val : (0:ℝ) ≤ l.val),← abs_mul,line_im]
    exact (Complex.abs_im_le_norm _).trans ((eps_le k i z).trans hz)

def moved (l : ℕ+) (q : Mode M) (k : Axis) (z : ℂ) (hz : ‖z‖ ≤ 1/16) : Fiber l.val :=
  ⟨(actual l q).labels,fun m => line l q k m z,fun _ h => shifted_chart l q k hz h⟩

end
end YMCS.Torus.Schur.Window
