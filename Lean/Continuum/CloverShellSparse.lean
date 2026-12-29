import CloverShellOrbitRow
/-! A projection residual has an exactly sparse Wilson covariance row whenever the two original observables are local. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum.Forest
variable {f h D : Field N → ℂ} {S T : Set (Site N)} {B C : ℝ}
variable {u v x : Site N} {L : Period} {o : Mesh 1}

lemma push_pair_bound (g : 0 ≤ β) (b : Continuous f) (v : Site N) :
    ‖pairing β (push v f) f‖ ≤ power β f := by
  have t := Replicas.schwarz β (push_cont v b)
    (show Continuous (fun U => conj (f U)) from b.star)
  rw [conj_power,power_push g b,← sq] at t
  exact le_of_sq_le_sq t (power_nn β f)

lemma absent (c : Projects S β f h)
    (q : Detached S (push v (fun U => f U-h U))) :
    pairing β (push v (fun U => f U-h U)) (fun U => f U-h U) = 0 := by
  let d := push v (fun U => f U-h U)
  have b : Continuous (fun U => conj (d U)) := (push_cont v (c.src.sub c.dst)).star
  have z := against_residual c b (conjugate_detached q)
  simp only [mul_comm (conj (d _))] at z
  rw [← pairing_star]
  exact (congrArg (fun x : ℂ => conj x) z).trans (map_zero _)

def Few (S : Set (Site N)) (D : Finset (Site N)) (f : Field N → ℂ) :=
  ∀ v, v ∉ D → Detached S (push v f)

theorem sparse (g : 0 ≤ β) (c : Projects S β f h) {A : Finset (Site N)}
    (hA : Few S A (fun U => f U-h U)) :
    power β (orbitSum (fun U => f U-h U)) ≤
      Fintype.card (Site N) * (A.card * power β f) := by
  let d := fun U => f U-h U
  have b : Continuous d := c.src.sub c.dst
  rw [orbit_row β b,← sum_subset (subset_univ A) (fun i _ j => absent c (hA i j))]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have l : power β d ≤ power β f :=
    (projection_power c g).le.trans (sub_le_self _ (power_nn _ _))
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ =>
    (push_pair_bound g b i).trans l).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul]

end YMCS.Marked.Shell
end
