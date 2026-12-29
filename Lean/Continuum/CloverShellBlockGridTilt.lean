import CloverShellBlockGridReject
/-! Split the full insertion between the positive gauge and paired laws in any continuous factorization. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}
variable {A : Channel N M} {t : ℝ} {u v : Field N → ℝ}

def tilted (β : ℝ) (k : ℤ) (h : Continuous T) (i : Continuous u) (j : Continuous v) :
    Laws N :=
  ⟨fun U => density β k U * T U, fun U => gauge β U * u U, fun U => paired β k U * v U,
    ((density_continuous β k).mul h).integrable_of_hasCompactSupport (.of_compactSpace _),
    int_real ((gauge_continuous _).mul i),int_real ((paired_cont _ _).mul j)⟩

lemma tilted_good (β : ℝ) (k : ℤ) (h : Continuous T) (i : Continuous u) (j : Continuous v)
    (hu : ∀ U, 0 ≤ u U) (hv : ∀ U, 0 ≤ v U) (q : ∀ U, ‖T U‖^2 ≤ u U * v U) :
    (tilted β k h i j).good := by
  intro U
  have x := Laws.initial N β k U
  refine Pair.make (mul_nonneg x.left (hu U)) (mul_nonneg x.right (hv U)) ?_
  simp only [tilted,norm_mul,mul_pow]
  rw [mul_mul_mul_comm (gauge β U)]
  exact mul_le_mul x.bound (q U) (sq_nonneg _) (mul_nonneg x.left x.right)

theorem split_loss (A : Channel N M) (t β : ℝ) (k : ℤ)
    (h : Continuous T) (i : Continuous u) (j : Continuous v)
    (hu : ∀ U, 0 ≤ u U) (hv : ∀ U, 0 ≤ v U) (q : ∀ U, ‖T U‖^2 ≤ u U * v U) :
    ‖(∫ U, density β k U * T U ∂prior N) -
      capture A t (fun U => density β k U * T U)‖^2 ≤
      rejected A t (fun U => gauge β U * u U) * rejected A t (fun U => paired β k U * v U) :=
  loss_squared A (tilted_good β k h i j hu hv q) t
end MarkFlow

end YMCS.Marked.Shell
end
