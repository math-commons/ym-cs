import SlabRankRows

/-!
# A unit coefficient vector selected by a finite-dimensional trace bound
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Padding
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open scoped Matrix.Norms.Frobenius InnerProductSpace

def combine (A : Fin m → Mat I) (z : Fin m → ℂ) := ∑ i, z i • A i

omit [Fintype I] in
lemma combine_flat (A : Fin m → Mat I) (z : Fin m → ℂ) :
    flat (combine A z) = ∑ i, z i • flat (A i) := by
  ext p
  simp only [combine,flat,WithLp.ofLp_toLp,Matrix.sum_apply,Matrix.smul_apply,
    WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_smul,Pi.smul_apply]

omit [Fintype I] in
lemma combine_smul (A : Fin m → Mat I) (z : Fin m → ℂ) (c : ℂ) :
    combine A (c • z) = c • combine A z := by
  simp only [combine,Finset.smul_sum,Pi.smul_apply,smul_smul,smul_eq_mul]

lemma combine_push (A : Fin m → Mat I) (z : Fin m → ℂ) (U : Mat I) :
    combine (fun i => U*A i*U) z = U*combine A z*U := by
  simp only [combine,Matrix.mul_sum,Matrix.sum_mul,mul_smul_comm,smul_mul_assoc]

lemma light_vector (h : 0 < m) (A : Fin m → Mat I) (U : Mat I) :
    ∃ z : Fin m → ℂ, z ≠ 0 ∧
      m*‖U*combine A z*U‖^2 ≤ (‖U‖^2)^2 * ‖combine A z‖^2 := by
  let v := fun i => flat (A i)
  by_cases o : LinearIndependent ℂ v
  · let B := Submodule.span ℂ (Set.range v)
    have q : Module.finrank ℂ B = m := (finrank_span_eq_card o).trans (Fintype.card_fin _)
    let w := (stdOrthonormalBasis ℂ B).reindex (finCongr q)
    have g (i) : ∃ z : Fin m → ℂ, flat (combine A z) = (w i : EuclideanSpace ℂ (I × I)) := by
      obtain ⟨z,p⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (w i).property
      exact ⟨z,(combine_flat A z).trans p⟩
    choose z e using g
    have a : Orthonormal ℂ (fun i => flat (combine A (z i))) := by
      simp_rw [e]
      exact ⟨fun i => w.orthonormal.1 i,fun {i j} b => w.orthonormal.2 b⟩
    have j (i) : ‖combine A (z i)‖^2 = 1 := by rw [← flat_norm,a.1 i,one_pow]
    have u := double_bessel U _ a
    haveI : Nonempty (Fin m) := ⟨⟨0,h⟩⟩
    by_contra! p
    have r := sum_lt_sum_of_nonempty (univ_nonempty (α:=Fin m)) (fun i _ => p (z i)
      (by intro y;have k := j i;simp [y,combine] at k))
    simp only [j,mul_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] at r
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg m))) r
  obtain ⟨z,e,i,g⟩ := Fintype.not_linearIndependent_iff.mp o
  refine ⟨z,fun p => g (congrFun p i),?_⟩
  have u : ‖combine A z‖^2 = 0 := by rw [← flat_norm,combine_flat,e,norm_zero];norm_num
  have y : combine A z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp u)
  simp [y]

theorem unit_light (h : 0 < m) (A : Fin m → Mat I) (U : Mat I) :
    ∃ z : Fin m → ℂ, ‖z‖ = 1 ∧
      m*‖U*combine A z*U‖^2 ≤ (‖U‖^2)^2 * ‖combine A z‖^2 := by
  obtain ⟨z,b,y⟩ := light_vector h A U
  let c := (↑‖z‖ : ℂ)⁻¹
  refine ⟨c • z,norm_smul_inv_norm (𝕜:=ℂ) b,?_⟩
  simp only [combine_smul,Matrix.mul_smul,Matrix.smul_mul,norm_smul,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left y (sq_nonneg ‖c‖)]

#print axioms combine_flat
#print axioms combine_smul
#print axioms combine_push
#print axioms light_vector
#print axioms unit_light

end YMCS.Marked.Padding
