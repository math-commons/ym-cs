import CloverShellOpColumn
/-! For time columns the removal of high total clover levels is harmless in the physical limit along every admissible net. -/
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

theorem column_difference (k : ℤ) (l : L ∈ sizes) (a : 0 < δ) (w : 0 < n)
    {G : Filter (Observation 1 n)} (u : Tendsto (fun q => q.grid) G (approach thermalNode L))
    (v : ∀ᶠ q in G, column (blocks δ q.grid) q.node) (p : Fin n → Label) :
    Tendsto (fun q => localRead k p q - reducedWord k p q) G (𝓝 0) := by
  obtain ⟨D,_,t⟩ := column_estimates k l a w
  have b := ((spacing _).comp u).const_mul D
  rw [mul_zero] at b
  refine squeeze_zero_norm' ?_ b
  filter_upwards [u.eventually t,v] with q d e
  exact (d q rfl e p).2

theorem column_iff (k : ℤ) (l : L ∈ sizes) (a : 0 < δ) (w : 0 < n)
    {G : Filter (Observation 1 n)} (u : Tendsto (fun q => q.grid) G (approach thermalNode L))
    (v : ∀ᶠ q in G, column (blocks δ q.grid) q.node) (p : Fin n → Label) (z : ℂ) :
    Tendsto (localRead k p) G (𝓝 z) ↔ Tendsto (reducedWord k p) G (𝓝 z) := by
  have d := column_difference k l a w u v p
  constructor
  · intro h
    have y := h.sub d
    simp only [sub_sub_cancel,sub_zero] at y
    exact y
  intro h
  have y := d.add h
  simp only [sub_add_cancel,zero_add] at y
  exact y

end Unpaired

end YMCS.Marked.Shell
end
