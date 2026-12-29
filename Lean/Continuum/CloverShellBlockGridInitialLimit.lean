import CloverShellBlockGridDecay
/-! A conditional transfer of scalar rejection rates to both actual physically normalized first failure terms. -/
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

theorem first_failures (k : ℤ) (w : L ∈ sizes) (h : 0 < n)
    (x : Tendsto Q G (approach thermalNode L)) (y : Tendsto R₂ G (approach thermalNode L))
    (e : ∀ᶠ i in G, (R₂ i).a ≤ (Q i).a) (f : ∀ i, Comparison.Test (R₂ i).sides)
    (a : Tendsto (fun i => scalarFailure (R₂ i) k (f i) 4) G (𝓝 0))
    (b : Tendsto (fun i => scalarFailure (R₂ i) k (f i) (4*n)) G (𝓝 0)) :
    Tendsto (fun i => ratioCost (R₂ i) k (f i) (firstReal k (Q i))
      (diagonalMark k (R₂ i))) G (𝓝 0) ∧
    ∀ (P : Fin n → Label) (o : ι → Observation 1 n), (∀ i, (o i).grid = Q i) →
      ∀ z : ∀ i, Fin n → Site (R₂ i).sides,
      Tendsto (fun i => ratioCost (R₂ i) k (f i) (localRead k P (o i))
        (productMark k (R₂ i) P (z i))) G (𝓝 0) := by
  have v := shifted_failure k w h x y e
  constructor
  · exact negligible (B:=18) (v.mono fun i j => (j (f i)).1) a
  intro P o u z
  exact negligible (B:=17^n+1) (v.mono fun i j => (j (f i)).2 P (o i) (u i) (z i)) b
end MarkFlow

end YMCS.Marked.Shell
end
