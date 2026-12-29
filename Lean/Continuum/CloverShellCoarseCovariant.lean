import CloverShellCoarseRotate
/-! The same cyclic relabeling preserves the entire normalized centered product at finite spacing. -/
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

def rotateGrid (q : Mesh 1) : Mesh 1 :=
  {q with sides := q.sides ∘ cyc, counts := fun d => q.counts (cyc d)}

def rotateObs (o : Observation 1 n) : Observation 1 n :=
  ⟨rotateGrid o.grid,fun j => rotateNode (o.node j),fun j d => o.turns j (cyc d)⟩

def rotateData (X : Samples n) : Samples n :=
  (fun d => X.1 (cyc d), fun j d => X.2 j (cyc d))

lemma rotate_separated {X : Samples n} (h : X ∈ separated n) : rotateData X ∈ separated n := by
  refine ⟨fun d => h.1 (cyc d),?_⟩
  intro j k w
  obtain ⟨d,u⟩ := h.2 j k w
  obtain ⟨l,rfl⟩ := cyc.surjective d
  exact ⟨l,u⟩

theorem rotate_local (k : ℤ) (p : Fin n → Label) (o : Observation 1 n) :
    localRead k (backLabel ∘ p) (rotateObs o) = localRead k p o := by
  rw [← array_local,← array_local,array_raw,array_raw,avg_div,avg_div]
  unfold rawArray
  change expectation (beta 1 o.grid.a) k
    (shifted _ (backLabel ∘ p) (fun i => rotateNode (o.node i))
      (fun i => target _ k (backLabel (p i)) (rotateNode (o.node i)))) / (o.grid.a:ℂ)^(3*n) = _
  simp only [mean_rotate]
  rw [same_expectation (axis_law cyc) (fun U => density_cycle U _ k) _ (shifted_cont _ _ _ _)]
  simp only [shifted,Function.comp_apply,Y_rotate]
  rfl
end Unpaired

end YMCS.Marked.Shell
end
