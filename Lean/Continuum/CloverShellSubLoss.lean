import CloverShellSubTest
/-! Replace the full signed normalization cost by the determinant mass lost in this particular translated patch. -/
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

def sliceLoss (A : Finset (Site N)) (S T : Set (Site N)) (β : ℝ) (k : ℤ) :=
  massAt T β k - massAt (spreadSites A S ∪ T) β k

lemma slice_nn (A : Finset (Site N)) (S T : Set (Site N)) (β : ℝ) (k : ℤ) :
    0 ≤ sliceLoss A S T β k :=
  sub_nonneg.mpr (mass_mono Set.subset_union_right β k)

lemma slice_identity (g : 0 ≤ β) (k : ℤ) (c : Projects S β f h)
    (j : Detached T (windowSum A (fun U => f U-h U))) :
    let l := windowSum A (fun U => f U-h U)
    expectation β k l =
      expectation β 0 (fun U =>
        (marginal T β k U - marginal (spreadSites A S ∪ T) β k U) * l U) := by
  intro l
  have y : Continuous l := window_cont _ (c.src.sub c.dst)
  have b : Detached (spreadSites A S) (marginal (spreadSites A S ∪ T) β k) :=
    nested Set.subset_union_left (relax_fixed _ _ _)
  rw [signed_test g k y j]
  simp only [sub_mul]
  rw [avg_sub (f:=fun U => marginal T β k U * l U)
    (h:=fun U => marginal (spreadSites A S ∪ T) β k U * l U)
    ((marginal_cont _ _ _).mul y) ((marginal_cont _ _ _).mul y)]
  exact (congrArg (expectation β 0 (fun U => marginal T β k U * l U) - ·)
    (against_window c (marginal_cont _ _ _) b) |>.trans (sub_zero _)).symm

theorem window_loss (g : 0 ≤ β) (k : ℤ) (c : Projects S β f h)
    (w : A.Nonempty) (d : Few S D₀ (fun U => f U-h U))
    (j : Detached T (windowSum A (fun U => f U-h U))) :
    A.card * ‖expectation β k f - expectation β k h‖^2 ≤
      sliceLoss A S T β k * (D₀.card * (power β f - power β h)) := by
  apply window_cancel g k c w
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (window_power g c d A) (slice_nn A S T β k))
  rw [slice_identity g k c j,sliceLoss,← mass_loss Set.subset_union_right g]
  exact Replicas.schwarz β
    (f:=fun U => marginal T β k U - marginal (spreadSites A S ∪ T) β k U)
    ((marginal_cont _ _ _).sub (marginal_cont _ _ _)) (window_cont _ (c.src.sub c.dst))

end YMCS.Marked.Shell
end
