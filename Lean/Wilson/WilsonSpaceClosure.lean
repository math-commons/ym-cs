import WilsonSpaceCore
/-!
# Graph density of the regularized states for the self-adjoint generator
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked
variable {W : ℕ → ℕ → ℝ → ℂ}
  {g : JointPositive W} {c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1)}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : Point → E} (u : Represents W g c φ)

variable [CompleteSpace E]

open scoped Interval
variable {x y a b : E}


lemma adjoint_detects_closure {A D : Submodule ℂ (E × E)} (h : A.adjoint = D.adjoint) :
    D ≤ A.topologicalClosure := by
  let M := WithLp.linearEquiv 2 ℂ (E × E)
  let L := (LinearEquiv.skewSwap ℂ E E).symm.trans M.symm
  have e : (A.map L.toLinearMap)ᗮ = (D.map L.toLinearMap)ᗮ :=
    Submodule.map_injective_of_injective (f:=M.toLinearMap) M.injective h
  have a : (A.map L.toLinearMap).topologicalClosure =
      (D.map L.toLinearMap).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure,
      ← Submodule.orthogonal_orthogonal_eq_closure (D.map L.toLinearMap),e]
  have m : Set.MapsTo L.symm (A.map L.toLinearMap : Set (WithLp 2 (E × E))) A := by
    rintro _ ⟨x,p,rfl⟩
    exact (show L.symm (L x) ∈ A by rwa [L.symm_apply_apply])
  have c₀ : Continuous L.symm := by
    change Continuous (fun x : WithLp 2 (E × E) => (-x.ofLp.2,x.ofLp.1))
    fun_prop
  intro x d
  have r : L x ∈ (A.map L.toLinearMap).topologicalClosure := by
    rw [a]
    exact Submodule.le_topologicalClosure _ ⟨x,d,rfl⟩
  have z : L.symm (L x) ∈ A.topologicalClosure := m.closure c₀ r
  rwa [L.symm_apply_apply] at z

theorem represents_core : (fragment φ).topologicalClosure = (generator u).graph := by
  apply le_antisymm
  · exact (fragment φ).topologicalClosure_minimal (fragment_le u) (closed u)
  exact adjoint_detects_closure ((fragment_adjoint u).trans (graph_adjoint u).symm)

#print axioms adjoint_detects_closure
#print axioms represents_core
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
