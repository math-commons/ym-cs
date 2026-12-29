import CloverShellFailRatePhysical
/-! Small volumes. Both physical insertions may be shifted by the exact value at a coarser mesh. -/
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

lemma sub_band {a : ℝ} {c b : ℂ} {d : ℕ} (u : 0 < a)
    (x : a^d * ‖b‖ ≤ C) (y : a^d * ‖c‖ ≤ 1) :
    a^d * ‖b-c‖ ≤ C + 1 := by
  refine (mul_le_mul_of_nonneg_left (norm_sub_le b c) (pow_pos u d).le).trans ?_
  rw [mul_add]
  exact add_le_add x y

theorem Regime.marks {j : ℕ} (r : Regime p m₀ ρ) (w : L ∈ sizes)
    (x : Tendsto Q G (approach thermalNode L)) (y : Tendsto R₂ G (approach thermalNode L))
    (e : ∀ᶠ i in G, (R₂ i).a ≤ (Q i).a) (g : Inside p ρ j L) (h : 0 < n) :
    ∀ᶠ i in G,
      FrontBound p m₀ ρ j (R₂ i)
        (fun U => diagonalMark k (R₂ i) U - firstReal k (Q i)) 18 ∧
      ∀ (P : Fin n → Label) (o : Observation 1 n), o.grid = Q i →
        ∀ z : Fin n → Site (R₂ i).sides, FrontBound p m₀ ρ j (R₂ i)
          (fun U => productMark k (R₂ i) P z U - localRead k P o) (17^n+1) := by
  filter_upwards [r.physical w y g 4,r.physical w y g (4*n),old_means k w h x e,
    y.eventually (global_marks k w)] with i u v b d
  constructor
  · refine u _ (by norm_num) _ ((diagonal_cont k _).sub continuous_const) (fun U => ?_)
    exact (sub_band (R₂ i).pos (d.1 U) b.1).trans (by norm_num)
  intro P o u z
  exact v _ (by positivity) _ ((product_cont k _ P z).sub continuous_const)
    (fun U => sub_band (R₂ i).pos (d.2 _ P z U) (b.2 P o u))

end MarkFlow

end YMCS.Marked.Shell
end
