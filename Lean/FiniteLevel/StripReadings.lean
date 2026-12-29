import SeamPowers
/-!
# Pairing arbitrary complex tests on unequal transfer strips
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.FiniteLevel.Flow.Strips
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S R : Type} [Fintype I] [Fintype J] [Fintype S] [Fintype R]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

lemma mix {D A B : Type} [MeasurableSpace D] [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure D} {H : D → ℂ} {u : D → A} {v : D → B}
    (h : Integrable H μ) (a : Measurable u) (d : Measurable v)
    (f : S → Mask A) (z : S → ℂ) (g : R → Mask B) (w : R → ℂ) :
    (∫ x, H x * mixture f z (u x) * conj (mixture g w (v x)) ∂μ) =
      ∑ i, ∑ j, z i * conj (w j) *
        ∫ x, H x * ↑((f i).f (u x)) * ↑((g j).f (v x)) ∂μ := by
  let piece := fun i j x => z i * conj (w j) * (H x * ↑((f i).f (u x)) * ↑((g j).f (v x)))
  have t (i : S) (j : R) : Integrable (piece i j) μ :=
    (integrates (integrates h a (f i)) d (g j)).const_mul _
  have e (x : D) : H x * mixture f z (u x) * conj (mixture g w (v x)) =
      ∑ i, ∑ j, piece i j x := by
    simp only [mixture,map_sum,map_mul,Complex.conj_ofReal,Finset.mul_sum,Finset.sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold piece; ring
  simp_rw [e]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => t i j)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => t i j)]
  exact sum_congr rfl fun _ _ => integral_const_mul _ _

lemma gram_mix (A : S → Mat I) (z : S → ℂ) (B : R → Mat I) (w : R → ℂ) :
    gram (∑ i, z i • A i) (∑ j, w j • B j) =
      ∑ i, ∑ j, z i * conj (w j) * gram (A i) (B j) := by
  rw [gram_add]
  simp only [LengthChange.gram,conjTranspose_sum,conjTranspose_smul,Complex.star_def,
    Matrix.sum_mul,trace_sum,smul_mul_assoc,trace_smul,smul_eq_mul,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma back_meas (e : (N 2).val = r+1+s+1) : Measurable (back e) := by
  have t := (slices_cont e).measurable
  exact mirror_meas.comp ((show Measurable (fun a : Ribbon N (r+1+s) =>
    right (m:=r) (n:=s) rfl (openAt a)) by unfold right openAt; fun_prop).comp t)

def couple (e : (N 2).val = r+1+s+1) (β : ℝ) (j l : ℕ)
    (f : Interior N r → ℂ) (g : Interior N s → ℂ) :=
  ∫ U, charge β j l U * f (front e U) * conj (g (back e U)) ∂prior N

lemma coupled (e : (N 2).val = r+1+s+1) (T : Gate (model p j h) I)
    (f : S → Mask (Interior N r)) (z : S → ℂ)
    (g : R → Mask (Interior N s)) (w : R → ℂ) :
    gram (testMatrix T f z) (testMatrix T g w) =
      couple e β j l (mixture f z) (mixture g w) := by
  unfold testMatrix couple
  rw [gram_mix,mix (charge_int _ _ _ _) (front_meas e) (back_meas e)]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg _ (two_lengths e T _ _)

#print axioms mix
#print axioms gram_mix
#print axioms back_meas
#print axioms coupled

end YMCS.Marked.FiniteLevel.Flow.Strips
