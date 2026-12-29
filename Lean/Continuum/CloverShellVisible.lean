import CloverShellClusterBound
/-! All global determinant prices can be replaced by squared norms on the exact visible region. -/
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
variable {A D₀ : Finset (Site N)}
variable {P Q W J : Finset (Site N)} {z : Site N} {m d : ℕ}

def visibleCost (P : Finset (Site N)) (β : ℝ) (k : ℤ) :=
  massAt (P : Set (Site N))ᶜ β k

lemma visible_lower (g : 0 ≤ β) (k : ℤ) (P : Finset (Site N)) :
    1 ≤ visibleCost P β k := mass_lower g k _

lemma visible_upper (g : 0 ≤ β) (k : ℤ) (P : Finset (Site N)) :
    visibleCost P β k ≤ ratio N β k ^ 2 := mass_upper g _ _

lemma visible_mono (e : P ⊆ Q) (β : ℝ) (k : ℤ) :
    visibleCost P β k ≤ visibleCost Q β k :=
  mass_mono (Set.compl_subset_compl.mpr (coe_subset.mpr e)) β k

lemma visible_square (g : 0 ≤ β) (k : ℤ) (b : Continuous f) (c : confined P f) :
    ‖expectation β k f‖^2 ≤ visibleCost P β k * power β f := by
  rw [signed_test g k b (confined_iff.mp c)]
  exact Replicas.schwarz β (marginal_cont _ _ _) b

theorem visible_change (g : 0 ≤ β) (k : ℤ) (b : Continuous f) (c : confined P f) :
    ‖expectation β k f - expectation β 0 f‖^2 ≤ (visibleCost P β k - 1) * power β f := by
  let T := (P : Set (Site N))ᶜ
  have t := Replicas.schwarz β (f:=fun U => marginal T β k U - 1)
    ((marginal_cont T β k).sub continuous_const) b
  rw [marginal_residual g] at t
  simp only [sub_mul,one_mul] at t
  rw [avg_sub (f:=fun U => marginal T β k U * f U) ((marginal_cont T β k).mul b) b,
    ← signed_test g k b (confined_iff.mp c)] at t
  simpa only [visibleCost,T,sub_mul,one_mul] using t

end YMCS.Marked.Shell
end
