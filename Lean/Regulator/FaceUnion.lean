import UncutExterior
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
variable {M : Shape}

open Colour
open scoped ENNReal


open Real Comparison
variable {F : Field M → ℝ} {B r C c d u D t : ℝ}

variable {N : Shape} {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}

def Faces (W : Laws N) (X : Laws M) (r A : ℝ) :=
  ∀ e, (badFace r e).rare W X A

theorem face_union (hr : 0 ≤ r) (p : ∀ U, 0 ≤ F U) (k : Integrable F (prior M))
    (y : 0 < z) (h : ∀ e : Site M × Axis, (∫ U, F U * (badFace r e).w U ∂prior M)/z ≤ exp (-A)) :
    (∫ U, F U * (exterior M r).w U ∂prior M)/z ≤ 3*count M * exp (-A) := by
  let J := fun e : Site M × Axis => fun U => F U * (badFace r e).w U
  have m (U) : F U*(exterior M r).w U ≤ ∑ e : Site M × Axis, J e U := by
    have q : ∀ e, 0 ≤ J e U := fun e => mul_nonneg (p U) (Test.lo _ _)
    by_cases d : ∀ e : Site M × Axis, defect (face U e.1 (e.2+1) (e.2+2)) ≤ r
    · have c := flat_cyclic U hr d
      simpa [exterior,Test.restrict,Set.indicator,c] using
        (show 0 ≤ ∑ e, J e U from sum_nonneg fun e _ => q e)
    push Not at d
    obtain ⟨e,b⟩ := d
    refine le_trans ?_ (single_le_sum (f := fun i => J i U) (fun i _ => q i) (mem_univ e))
    have t : (badFace r e).w U = 1 := by simp [badFace,Test.restrict,Test.sure,Set.indicator,b]
    unfold J
    rw [t,mul_one]
    exact mul_le_of_le_one_right (p U) (Test.hi _ _)
  have g (e) (_ : e ∈ (univ : Finset (Site M × Axis))) : Integrable (J e) (prior M) :=
    Test.weight _ k
  have a := integral_mono ((exterior M r).weight k) (integrable_finsetSum _ g) m
  refine (div_le_div_of_nonneg_right a y.le).trans ?_
  rw [integral_finsetSum _ g,sum_div]
  refine le_trans (sum_le_sum (s := univ) (fun e _ => h e)) ?_
  rw [sum_const,card_univ,nsmul_eq_mul,count_link]

theorem Faces.all (h : Faces W X r A) (x : X.good) (w : W.positive) (hr : 0 ≤ r)
    (a : 3*count M * exp (-A) ≤ exp (-R)) : (exterior M r).rare W X R :=
  ⟨(face_union hr (fun U => (x U).left) X.ie w.1 (fun e => (h e).1)).trans a,
    (face_union hr (fun U => (x U).right) X.ip w.2 (fun e => (h e).2)).trans a⟩

end
end YMCS.Torus.Vacuum.Forest
