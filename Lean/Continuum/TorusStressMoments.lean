import TorusStressRemainder
/-! Convergence of the integer moments gives convergence of every ordered entry. Zero padding is allowed. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Five.Exterior Real
variable {X : ℕ → ℝ} {i j d : ℕ} {μ c C : ℝ}
variable {A Z : ι → ℕ → ℝ} {F : ℕ → ℝ} {n : ℕ}

structure Moves (l : Filter ι) (A Z : ι → ℕ → ℝ) (X F : ℕ → ℝ) : Prop where
  target : Padded F X
  data : ∀ᶠ i in l, Padded (Z i) (A i)
  sums : ∀ n : ℕ, 0 < n → Tendsto (fun i => Z i n) l (𝓝 (F n))

lemma power_separate (b : 0 ≤ x) (e : x < y) (C : ℝ) :
    ∃ n : ℕ, x^n * C < y^(n+1) := by
  have q : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  obtain ⟨n,_,a⟩ := (q.eventually (dominates b e C)).exists
  rw [add_sub_cancel_right,rpow_natCast,← Nat.cast_add_one,rpow_natCast] at a
  exact ⟨n,a⟩

lemma Moves.residual (w : Moves l A Z X F) (j n : ℕ)
    (m : ∀ r < j, Tendsto (fun i => A i r) l (𝓝 (X r))) :
    Tendsto (fun i => omitHead (A i) j n) l (𝓝 (omitHead X j n)) := by
  rw [omit_eq w.target]
  have a := tendsto_finsetSum (range j) (fun r h => (m r (mem_range.mp h)).pow (n+1))
  exact ((w.sums (n+1) (by omega)).sub a).congr' (w.data.mono fun _ d => (omit_eq d _ _).symm)

end YMCS.Marked.Stress
end
