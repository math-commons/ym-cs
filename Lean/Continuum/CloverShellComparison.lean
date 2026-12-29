import CloverShellCommute
/-! The signed cost after integrating exterior spectators is bounded by the corresponding global loss of determinant energy. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}
variable {J A : Set (Site N)} {C E : ℝ}
variable {ε : ℝ} {c : Fin n → Site N}

theorem localized_loss (i : J ⊆ S) (j : J ⊆ T) (u : Isolated (T \ S) S)
    (p : 0 ≤ β) (k : ℤ) :
    massAt T β k - massAt (S ∪ T) β k ≤ massAt J β k - massAt S β k := by
  let w := weight N β k
  let d := relax (T \ S) β (marginal S β k)
  have m : Projects (S ∪ T) β w d := by
    rw [show S ∪ T = S ∪ (T \ S) by tauto_set]
    exact project_union u β (weight_cont _ _ _)
  have t : Projects T β (marginal S β k) d := by
    refine ⟨marginal_cont _ _ _,m.dst,nested Set.subset_union_right m.fixed,?_⟩
    exact fun _ a b => test_against (T \ S) β (marginal_cont _ _ _) a
      (nested Set.sdiff_subset b)
  have b := projects_tower j (projects_relax J β (weight_cont N β k))
    (projects_relax T β (weight_cont N β k))
  have a := project_sub b t
  have q := projects_tower Set.subset_union_left (projects_relax T β (weight_cont N β k))
    (show Projects (T ∪ S) β w d by rw [Set.union_comm]; exact m)
  have h : power β d = massAt (S ∪ T) β k :=
    same_power p m (projects_relax _ β (weight_cont _ _ _))
  have r : power β (fun U => marginal T β k U - d U) ≤
      power β (fun U => marginal J β k U - marginal S β k U) :=
    sub_nonneg.mp ((projection_power a p) ▸ power_nn _ _)
  change Projects (T ∪ S) β (marginal T β k) d at q
  rw [projection_power q p,h,mass_loss i p k] at r
  exact r

end YMCS.Marked.Shell
end
