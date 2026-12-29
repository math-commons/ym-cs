import LoopTimeBarConvex
/-!
# The signed one-plaquette cost seeds both reflection recurrences
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Bar
variable {i j k : Axis} {c : Cut N} {m n l : ℕ} {β : ℝ}

open Vacuum.Forest
lemma zero (d : EvenBox N) (b : 1 ≤ β) (l : ℕ) (i j : Axis) :
    row β l i j N 0 = 1 := by
  obtain ⟨_,e⟩ := even_time d
  have z : Z N β l ≠ 0 := by
    rw [total_real e,Ne,Complex.ofReal_eq_zero]
    exact (total_pos e l β d b).ne'
  have h (U : Field N) : closed i j 0 0 U = 1 := by
    rw [closed,staple.eq_1,mul_inv_cancel,trace]
    change Matrix.trace (1:Block)/2 = 1
    simp
  simp only [row,expectation,h,mul_one]
  exact congrArg Complex.re (div_self z)

lemma single (U : Field N) (x : Site N) :
    closed i j x 1 U = trace (face U x i j) := rfl

lemma trace_defect (g : SU) : 1 - trace g = (Vacuum.defect g : ℂ) := by
  have p := Complex.conj_eq_iff_re.mp (real_trace g)
  simp only [trace,Vacuum.defect,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_div,Complex.ofReal_ofNat,p]

lemma as_face (y : i ≠ j) (x : Site N) :
    ∃ e : Place N, ∀ U, 1 - closed i j x 1 U = (SiteCut.mark true e U : ℂ) := by
  obtain ⟨k,p⟩ := (by decide : ∀ i j : Axis, i ≠ j →
    ∃ k : Axis, (k+1=i ∧ k+2=j) ∨ (k+1=j ∧ k+2=i)) i j y
  refine ⟨(x,k),fun U => ?_⟩
  rw [single,trace_defect]
  simp only [SiteCut.mark,if_true]
  rcases p with ⟨q,t⟩|⟨q,t⟩
  · rw [q,t]
  rw [q,t,← Decimation.face_inv U x i j]
  unfold Vacuum.defect
  rw [show ((face U x i j)⁻¹).val = (face U x i j).valᴴ from rfl,
    trace_conjTranspose,real_trace]

lemma initial {D cost : ℝ} (d : EvenBox N) (b : 4 ≤ β) (g : Prices 1 D)
    (w : Mirror.Funded N β l D cost) (y : i ≠ j) :
    1 - row β l i j N 1 ≤ 2*Real.exp cost / β := by
  obtain ⟨e,h⟩ := as_face y (0:Site N)
  have q := Mirror.mean_defect d g b w ([] : List (Layer N 2)) e
  rw [← zero d (by linarith : 1 ≤ β) l i j,row,row,← Complex.sub_re,
    minus_mean β l (closed_cont _ _ _ _) (closed_cont _ _ _ _)]
  refine (Complex.re_le_norm _).trans (le_trans (le_of_eq ?_) q)
  refine congrArg Norm.norm (congrArg (expectation β (l:ℤ)) (funext fun U => ?_))
  have a : closed i j 0 0 U = 1 := by
    rw [closed,staple.eq_1,mul_inv_cancel,trace]
    change Matrix.trace (1:Block)/2 = 1
    simp
  rw [a,h,Layer.nil,one_mul]

end Bar

#print axioms Bar.zero
#print axioms Bar.single
#print axioms Bar.trace_defect
#print axioms Bar.as_face
#print axioms Bar.initial

end YMCS.Torus.WilsonLoop.Time
