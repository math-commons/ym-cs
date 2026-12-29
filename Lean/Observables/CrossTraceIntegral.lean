import CrossTraceStrip

/-!
# Mixed correlations of two strips at one polynomial regulator
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.CrossTrace
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Padding
variable {u v w c d : ℕ}

variable {D A : Type} [MeasurableSpace D] [MeasurableSpace A] {μ : Measure D}
  {H : D → ℂ} {u₀ v₀ : D → A}

lemma both_integral (h : Integrable H μ) (a : Measurable u₀) (b : Measurable v₀)
    (f : S → Mask A) (z : S → ℂ) (g : I → Mask A) (y : I → ℂ) :
    (∫ x, H x * mixture f z (u₀ x) * conj (mixture g y (v₀ x)) ∂μ) =
      ∑ i, ∑ j, z i * conj (y j) * ∫ x, H x * (f i).f (u₀ x) * (g j).f (v₀ x) ∂μ := by
  let R (i : S) (j : I) (x : D) :=
    (z i * conj (y j)) * (H x * (f i).f (u₀ x) * (g j).f (v₀ x))
  have e (x) : H x * mixture f z (u₀ x) * conj (mixture g y (v₀ x)) =
      ∑ i, ∑ j, R i j x := by
    simp only [mixture,map_sum,map_mul,Complex.conj_ofReal]
    simp only [Finset.mul_sum]
    simp only [Finset.sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by unfold R;ring
  have p (i j) : Integrable (R i j) μ :=
    (integrates (integrates h a (f i)) b (g j)).const_mul _
  simp_rw [e]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => p i j)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => p i j)]
  exact sum_congr rfl fun j _ => integral_const_mul _ _

def mixedEntry (e : (N 2).val = r+1+r+1) (β : ℝ) (j l : ℕ)
    (f g : Interior N r → ℂ) :=
  ∫ U, charge β j l U * f (early e U) * conj (g (late e U)) ∂prior N

lemma gram_mix (X : S → Mat I) (z : S → ℂ) (Y : J → Mat I) (y : J → ℂ) :
    gram (∑ i, z i • X i) (∑ j, y j • Y j) =
      ∑ i, ∑ j, z i * conj (y j) * gram (X i) (Y j) := by
  rw [gram_add]
  simp only [LengthChange.gram,conjTranspose_sum,conjTranspose_smul,Complex.star_def,
    Matrix.sum_mul,trace_sum,smul_mul_assoc,trace_smul,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem Rep.read {T : Gate (model p j h) I} {f g : Interior N r → ℂ} {U V : Mat I}
    (a : Rep T f U) (b : Rep T g V) (e : (N 2).val = r+1+r+1) :
    gram U V = mixedEntry e β j l f g := by
  obtain ⟨S,i,M,z,rfl,rfl⟩ := a
  obtain ⟨R,k,W,y,rfl,rfl⟩ := b
  unfold testMatrix mixedEntry
  rw [gram_mix,both_integral (charge_int _ _ _ _) (early_meas e) (late_meas e)]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg _ (mixed e T _ _)

#print axioms both_integral
#print axioms gram_mix
#print axioms Rep.read

end YMCS.Marked.CrossTrace
