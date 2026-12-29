import SignedFiveWords
/-! Precisely the original target, with hard fine-field windows at all the marks. -/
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


variable {l c g R : ℝ}

theorem words_iff (k : ℤ) (p : 0 < l) (d : 0 < c) :
    SeparatedProducts k ↔
    ∀ n : ℕ, 2 ≤ n → ∀ P : Fin n → Label, Settles (restrictedWord k P l c) := by
  constructor
  · intro h n w P X x
    obtain ⟨z,t⟩ := h n w P X x
    have y := (words_limit k (X:=X) x.1 (by omega) p d P).add t
    simp only [sub_add_cancel,zero_add] at y
    exact ⟨z,y⟩
  intro h n w P X x
  obtain ⟨z,t⟩ := h n w P X x
  have y := t.sub (words_limit k (X:=X) x.1 (by omega) p d P)
  simp only [sub_sub_cancel,sub_zero] at y
  exact ⟨z,y⟩

theorem fixed_windows (k : ℤ) (hg : 0 < g) (hR : 0 < R) (p : 0 < l) (d : 0 < c) :
    FixedTorusLimit g k R ↔
      (∀ L ∈ sizes, ∃ z : ℝ,
        Tendsto (restrictedFirst k.natAbs 6 l c) (approach thermalNode L) (𝓝 z)) ∧
      (∀ n : ℕ, 2 ≤ n → ∀ P : Fin n → Label, Settles (restrictedWord k.natAbs P l c)) := by
  rw [reduced_abs k hg hR,restricted_iff _ 6 p d,words_iff _ p d]

end YMCS.Marked.Shell.LocalPhase
end
