import CloverShellCoarseWordSignal
/-! Recover the individual product from consecutive signed averages on a single system of empty intervals. -/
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

theorem recover_inserted (a : 0 ≤ θ) (b : θ < 1) (x : X ∈ separated n)
    (t : Tendsto Q F (approach fieldNode X)) (y : ∀ q, Site (Q q).grid.sides)
    (p : Fin n → Label) (n₀ : 0 < n) (u : 0 < δ) {v w : ι → Fin n → Index}
    (e : ∀ᶠ q in F, Aligned (2*blocks δ (Q q).grid) (Q q).node (y q) (v q) (w q))
    (d : ∀ j : ℕ, Tendsto (fun q => blockAvg (powerStride θ (Q q).grid)
      (insertedSignal (Q:=Q) l p y q) j) F (𝓝 z)) :
    Tendsto (localRead l p ∘ Q) F (𝓝 z) := by
  obtain ⟨_,g⟩ := any_power a b (3*n)
  have k := path_flat (v:=v) (w:=w) x.1 u l n₀ p ((grid_tends X).comp t) (g X.1)
    (e.mono fun _ h => aligned_room h n₀)
  have r := average_recovery (fun q => (g X.1).pos (Q q).grid) k (z:=z) (by
    intro j
    refine (d j).congr' ?_
    filter_upwards [e] with q m
    exact congrArg (fun H => blockAvg (powerStride θ (Q q).grid) H j)
      (show insertedSignal (Q:=Q) l p y q = pathSignal (Observation.grid ∘ Q) l v w p q from
        funext fun i => inserted_read m i l p)) (near_zero _)
  refine r.congr' ?_
  filter_upwards [e] with q m
  simp only [pathSignal,zero_add]
  exact (aligned_read m l p).symm
end Unpaired

end YMCS.Marked.Shell
end
