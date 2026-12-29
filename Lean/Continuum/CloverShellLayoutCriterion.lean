import CloverShellLayoutEstimate
/-! Both fixed-torus conditions reduce to logarithmic levels with no restriction on placement or mesh parity. -/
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

theorem levels_iff (k : ℤ) : SeparatedProducts k ↔
    ∀ n : ℕ, 2 ≤ n → ∀ p : Fin n → Label, Settles (reducedWord k p) := by
  constructor
  · intro h n v p X x
    obtain ⟨z,q⟩ := h n v p X x
    have d := separated_difference k x (by omega) p
    have s := q.sub d
    simp only [sub_sub_cancel,sub_zero] at s
    exact ⟨z,s⟩
  intro h n v p X x
  obtain ⟨z,q⟩ := h n v p X x
  have d := separated_difference k x (by omega) p
  have s := d.add q
  simp only [sub_add_cancel,zero_add] at s
  exact ⟨z,s⟩

theorem fixed_logarithmic (k : ℤ) (hg : 0 < g) (hR : 0 < R) :
    FixedTorusLimit g k R ↔
      (∀ L ∈ sizes, ∃ z : ℝ, Tendsto (reducedFirst k.natAbs) (approach thermalNode L) (𝓝 z)) ∧
      (∀ n : ℕ, 2 ≤ n → ∀ p : Fin n → Label, Settles (reducedWord k.natAbs p)) := by
  rw [reduced_abs k hg hR,cut_iff,levels_iff]

end Unpaired

end YMCS.Marked.Shell
end
