import CloverShellCoarseJoint
import CloverShellCoarseAverageLimit
/-! Signed averages of the actual extended observations, with no fixed site coordinates required. -/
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

def insertedSignal (l : ℕ) (p : Fin n → Label) (y : ∀ q, Site (Q q).grid.sides)
    (q : ι) (j : ℕ) := localRead l p (insertRows (Q q) (y q) j)

theorem inserted_near (a : 0 ≤ θ) (b : θ < 1) (x : X ∈ separated n)
    (t : Tendsto Q F (approach fieldNode X)) (y : ∀ q, Site (Q q).grid.sides)
    (p : Fin n → Label) (u : Tendsto (localRead l p) (approach fieldNode X) (𝓝 z))
    (e : NearStride (powerStride θ ∘ (Observation.grid ∘ Q)) J) :
    Tendsto (fun q => insertedSignal (Q:=Q) l p y q (J q)) F (𝓝 z) := by
  obtain ⟨_,v⟩ := any_power a b (3*n)
  exact u.comp (insert_limit x t y (path_small ((grid_tends X).comp t) (v X.1) e))

theorem inserted_averages (a : 0 ≤ θ) (b : θ < 1) (x : X ∈ separated n)
    (t : Tendsto Q F (approach fieldNode X)) (y : ∀ q, Site (Q q).grid.sides)
    (p : Fin n → Label) (u : Tendsto (localRead l p) (approach fieldNode X) (𝓝 z)) (j : ℕ) :
    Tendsto (fun q => blockAvg (powerStride θ (Q q).grid)
      (insertedSignal (Q:=Q) l p y q) j) F (𝓝 z) := by
  refine average_of_near (H:=insertedSignal (Q:=Q) l p y)
    (M:=powerStride θ ∘ (Observation.grid ∘ Q)) (fun _ =>
      lt_of_lt_of_le one_pos (le_max_left _ _)) ?_ j
  exact fun _ e => inserted_near a b x t y p u e
end Unpaired

end YMCS.Marked.Shell
end
