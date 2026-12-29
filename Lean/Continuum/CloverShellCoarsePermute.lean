import CloverShellCoarseCovariant
import CloverShellCoarseTime
/-! Move any chosen set of sparse directions to a cyclically related set without changing physical data. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}
variable {X : Samples n} {Q : ι → Observation 1 n} {J : ι → ℕ} {θ : ℝ} {l : ℕ} {z : ℂ}

lemma rotate_limit (X : Samples n) :
    Tendsto rotateObs (approach fieldNode X) (approach fieldNode (rotateData X)) := by
  have t : Tendsto fieldNode (approach (fieldNode (R:=1)) X) (𝓝 (0,X)) := tendsto_comap
  refine tendsto_comap_iff.mpr (t.fst_nhds.prodMk_nhds
    ((tendsto_pi_nhds.mpr fun d => ?_).prodMk_nhds
      (tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun d => ?_)))
  · exact tendsto_pi_nhds.mp t.snd_nhds.fst_nhds (cyc d)
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp t.snd_nhds.snd_nhds j) (cyc d)

def Restricted (θ : ℝ) (l : ℕ) (D : Finset Axis) :=
  ∀ n : ℕ, 2 ≤ n → ∀ p : Fin n → Label, ∀ X ∈ separated n, ∃ z,
    Tendsto (localRead l p) (sparseNode θ D X) (𝓝 z)

theorem Restricted.rotate {A B : Finset Axis} (v : Restricted θ l A)
    (h : ∀ d ∈ A, cyc d ∈ B) : Restricted θ l B := by
  intro n u p X x
  obtain ⟨z,t⟩ := v n u (backLabel ∘ p) _ (rotate_separated x)
  have y : Tendsto rotateObs (sparseNode θ B X) (sparseNode θ A (rotateData X)) := by
    refine tendsto_inf.mpr ⟨(rotate_limit X).mono_left (sparse_le _ _ _),tendsto_principal.mpr ?_⟩
    filter_upwards [on_sparse (tendsto_id : Tendsto id (sparseNode θ B X) _)] with q a
    exact fun d b => a (cyc d) (h d b)
  exact ⟨z,(t.comp y).congr fun o => rotate_local _ _ o⟩
end Unpaired

end YMCS.Marked.Shell
end
