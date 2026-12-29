import SignedFiveOne
/-! A signed fine-field reformulation of the first fixed-period test. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


variable {l c : ℝ}

def restrictedFirst (k : ℤ) (m : ℕ) (l c : ℝ) (o : Mesh 1) :=
  gatedFirst k m (c * MarkFlow.radius (beta 1 o.a/l)) o

theorem restricted_limit (k : ℤ) (h : L ∈ sizes) (m : ℕ) (p : 0 < l) (d : 0 < c) :
    Tendsto (fun o => restrictedFirst k m l c o - firstReal k o)
      (approach thermalNode L) (𝓝 0) := by
  have t := (spacing L).const_mul 48
  rw [mul_zero] at t
  apply squeeze_zero_norm' _ t
  filter_upwards [diagonal_rate k h m p d 0] with o a
  simpa only [Real.norm_eq_abs,restrictedFirst,zero_add,pow_one] using a _ le_rfl

theorem restricted_iff (k : ℤ) (m : ℕ) (p : 0 < l) (d : 0 < c) :
    FirstEstimate k ↔ ∀ L ∈ sizes, ∃ z : ℝ,
      Tendsto (restrictedFirst k m l c) (approach thermalNode L) (𝓝 z) := by
  constructor
  · intro h L b
    obtain ⟨z,t⟩ := h L b
    have w := (restricted_limit k b m p d).add t
    simp only [sub_add_cancel,zero_add] at w
    exact ⟨z,w⟩
  intro h L b
  obtain ⟨z,t⟩ := h L b
  have w := t.sub (restricted_limit k b m p d)
  simp only [sub_sub_cancel,sub_zero] at w
  exact ⟨z,w⟩

end YMCS.Marked.Shell.LocalPhase
end
