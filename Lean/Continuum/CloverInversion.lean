import CloverAdjoint
import CellRotate

/-! Full inversion preserves the clover bilinear and exchanges signed levels. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace YMCS.Marked
open Torus
variable {n : ℕ} {R S g h c : ℝ} {k : ℤ}
open Torus.Rigid
variable {N : Shape} {β : ℝ}
open Matrix WilsonFree Half
open scoped ComplexConjugate
namespace Reversal

lemma rev_back (x : Site N) (i : Axis) : rev (x-Pi.single i 1) = step (rev x) i := by
  have e := advance_rev (x-Pi.single i 1) i
  rw [step,sub_add_cancel,start] at e
  exact sub_eq_iff_eq_add.mp e.symm

lemma rev_move (x : Site N) (i : Axis) (s : Bool) :
    rev (moveTo x i s) = moveTo (rev x) i (!s) := by
  cases s
  · exact advance_rev x i
  exact rev_back x i

lemma rev_link (U : Field N) (x : Site N) (i : Axis) (s : Bool) :
    link (pull U) x i s = link U (rev x) i (!s) := by
  have a : start (x-Pi.single i 1) i = rev x := by
    rw [← advance_rev,step,sub_add_cancel]
  cases s
  · rfl
  simp [link,pull,rearrange,a]

lemma rev_leaf (U : Field N) (x : Site N) (i j : Axis) (s t : Bool) :
    leaf (pull U) x i j s t = leaf U (rev x) i j (!s) (!t) := by
  simp only [oriented,loopAt,rev_link,rev_move]
  cases s <;> cases t <;> rfl

lemma rev_clover (U : Field N) (x : Site N) (i : Axis) :
    clover (pull U) x i = clover U (rev x) i := by
  let b : Bool ≃ Bool := ⟨(!·),(!·),Bool.not_not,Bool.not_not⟩
  unfold clover
  apply congrArg (fun z : Block => (8*Complex.I)⁻¹ • z)
  refine Fintype.sum_equiv b _ _ fun s => ?_
  exact Fintype.sum_equiv b _ _ fun t => congrArg leafSine (rev_leaf U x _ _ s t)

theorem energy_rev (U : Field N) : energy (pull U) = energy U := by
  unfold energy
  rw [Finset.sum_comm,Finset.sum_comm (s := (univ : Finset (Site N))) (t := univ)]
  refine sum_congr rfl fun i _ => ?_
  let e := ((sitesRev (N := N)).trans (backEquiv N (i+2) true)).trans (backEquiv N (i+1) true)
  refine Fintype.sum_equiv e _ _ fun x => ?_
  have l := congrArg (fun z : SU => z.val.trace) (rev_leaf U x (i+1) (i+2) false false)
  simp only [leaf_trace] at l
  exact congrArg (fun z : ℂ => 1-z.re/2) l

theorem density_rev (U : Field N) (β : ℝ) (k : ℤ) :
    density β (-k) (pull U) = density β k U := by
  rw [density,density]
  simp only [Torus.gauge,energy_rev,determinant,dirac_rev,det_submatrix_equiv_self,
    det_conjTranspose]
  exact congrArg (fun z : ℂ => (Torus.gauge β U : ℂ)*z) (conjugate_level k (dirac U).det)

theorem Y_rev (U : Field N) (x : Site N) (p : Label) (β : ℝ) :
    Y β (pull U) x p = Y β U (rev x) p := by
  simp only [Y,rev_clover]

lemma conjugate_expectation (β : ℝ) (k : ℤ) (f : Field N → ℂ) :
    star (expectation β k f) = expectation β (-k) (fun U => star (f U)) := by
  rw [expectation,expectation,Z_reversal,star_div₀]
  simp only [reversal,Complex.star_def]
  rw [← integral_conj]
  simp only [map_mul]

theorem target_neg (β : ℝ) (k : ℤ) (p : Label) (x : Site N) :
    target β (-k) p x = target β k p x := by
  conv_lhs =>
    unfold target
    rw [same_expectation law (fun U => density_rev U β k) _ (Y_continuous β x p)]
  simp only [Y_rev]
  exact target_const _ _ _ _ _

theorem target_real (β : ℝ) (k : ℤ) (p : Label) (x : Site N) :
    star (target β k p x) = target β k p x := by
  conv_lhs =>
    unfold target
    rw [conjugate_expectation]
  simp only [Y_real]
  exact target_neg _ _ _ _

theorem single_real (a β : ℝ) (k : ℤ) (m : ℕ+) (p : Label) (x : Site N) :
    star (single a β k m p x) = single a β k m p x := by
  have h : star (center β k m p) = center β k m p := target_real β k p (0 : Site (cube m))
  rw [single,star_div₀,star_sub,h,target_real,star_pow]
  simp

theorem Q_star (a β : ℝ) (k : ℤ) (m : ℕ+) (p : Label) (x : Site N) (U : Field N) :
    star (Q a β k m p x U) = Q a β (-k) m p x U := by
  have h : star (center β k m p) = center β (-k) m p := by
    exact (target_real β k p (0 : Site (cube m))).trans (target_neg _ _ _ _).symm
  rw [Q,Q,star_div₀,star_sub,Y_real,h,star_pow]
  simp

end Reversal

end YMCS.Marked
end
