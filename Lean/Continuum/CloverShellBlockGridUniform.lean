import CloverShellBlockGridOld
/-! Uniformly bound both failure terms when using the common old shift at the two cutoffs. -/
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

theorem shifted_failure (k : ℤ) (w : L ∈ sizes) (h : 0 < n)
    (x : Tendsto Q G (approach thermalNode L)) (y : Tendsto R₂ G (approach thermalNode L))
    (e : ∀ᶠ i in G, (R₂ i).a ≤ (Q i).a) :
    ∀ᶠ i in G, ∀ f : Comparison.Test (R₂ i).sides,
      (R₂ i).a^4 * firstCost (R₂ i) k f (firstReal k (Q i)) (diagonalMark k (R₂ i)) ≤
        18 * firstVariation (R₂ i) k f ∧
      ∀ (P : Fin n → Label) (o : Observation 1 n), o.grid = Q i →
        ∀ z : Fin n → Site (R₂ i).sides,
        (R₂ i).a^(4*n) * firstCost (R₂ i) k f (localRead k P o) (productMark k (R₂ i) P z) ≤
          (17^n+1) * firstVariation (R₂ i) k f := by
  filter_upwards [old_means k w h x e,y.eventually (early k w)] with i a b f
  have p : 0 ≤ firstVariation (R₂ i) k f :=
    integral_nonneg fun U => mul_nonneg (norm_nonneg _) (f.lo U)
  constructor
  · exact (b f _).1.trans (mul_le_mul_of_nonneg_right (by linarith [a.1]) p)
  intro P o m z
  exact ((b f _).2 n P z).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl (a.2 P o m)) p)
end MarkFlow

end YMCS.Marked.Shell
end
