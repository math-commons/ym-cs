import CloverShellTailBare
/-! Each of the two diagonal means can use its own regular integration, with the inverse cube kept at the microscopic spacing. -/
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
open Unpaired
variable {q : Mesh 1} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q R₂ : ι → Mesh 1}
variable {m₀ : ℕ+} {B C E K₀ σ D₀ V ρ : ℝ}
open Torus.ObservationGrid (Recipe)
variable {Z₁ Z₂ : ℂ} {j : ℕ} {s : Mesh 1}
variable {A₁ : Channel q.sides M} {A₂ : Channel s.sides M}
variable {T₁ : Field q.sides → ℂ} {T₂ : Field s.sides → ℂ}
variable {d : ℝ} {u₀ : Comparison.Budget}
variable {θ : ℝ} {o : Mesh 1}
variable {H₀ : ℕ} {P₀ : ℝ}
variable {p₀ : Setup l τ 0} {X : Samples n}

open Torus.Bridge.Chart

def Across (l : ℕ+) (θ : ℝ) (k : ℤ) (H : Reading) :=
  ∀ L ∈ sizes, Resolves id (aligned l θ L) k H

set_option maxHeartbeats 900000 in
lemma along_arm {H : Reading} (u : Across l θ k H)
    (S A E : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))
    (b : rect_size S A E ∈ sizes) (v : MultipleCounts S A E (radixStep l.val θ)) :
    Tendsto (fun q => (armMean S A E k (diag 0) q -
      meanOn H (rectangle S A E q) (diag 0) 0)/(q.a:ℂ)^3)
      (approach thermalNode L) (𝓝 0) := by
  have x : Tendsto id (aligned l θ (rect_size S A E)) (approach thermalNode (rect_size S A E)) :=
    tendsto_id.mono_left inf_le_left
  have y := (u _ b).raw b x (fun _ => diag 0) (fun _ => 0)
  have z := (y.dimension.zero x).comp (aligned_rectangle S A E v)
  refine z.congr (fun q => ?_)
  rfl

variable (S A E U V W : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))

def boxValue (H : Reading) (q : Mesh 1) :=
  (meanOn H (rectangle S A E q) (diag 0) 0 - meanOn H (rectangle U V W q) (diag 0) 0) /
    (q.a:ℂ)^3

lemma pair_transfer {H : Reading} {m : ℕ} (u : Across l θ m H)
    (w : L ∈ sizes) (b : rect_size S A E = L) (f : rect_size U V W = fun _ => 1)
    (x : MultipleCounts S A E (radixStep l.val θ))
    (y : MultipleCounts U V W (radixStep l.val θ)) {z : ℂ} :
    Tendsto (pairValue S A E U V W m) (approach thermalNode L) (𝓝 z) ↔
    Tendsto (boxValue S A E U V W H) (approach thermalNode L) (𝓝 z) := by
  have t := (along_arm u S A E (by rwa [b]) x).sub
    (along_arm u U V W (by rw [f];exact fun _ => one_pos) y)
  rw [sub_zero] at t
  apply agree_limit
  refine t.congr fun q => ?_
  simp only [pairValue,boxValue,← sub_div]
  ring

end MarkFlow

end YMCS.Marked.Shell
end
