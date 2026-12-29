import CloverShellSeries
/-! A total variation estimate for arbitrary signed clover products over an arbitrary finite hierarchy of concentric scales. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}
variable {J A : Set (Site N)} {C E : ℝ}
variable {ε : ℝ} {c : Fin n → Site N}
variable {r u₀ : ℕ → ℝ} {m : ℕ}

def reading (ρ β : ℝ) (k : ℤ) (c : Fin n → Site N) (F : Fin n → Field N → ℂ) :=
  expectation β k (surface ρ β c F)

def lengthAt (r : ℕ → ℝ) (m : ℕ) (β : ℝ) (k : ℤ) (c : Fin n → Site N)
    (F : Fin n → Field N → ℂ) :=
  ∑ j ∈ range m, ‖reading (r j) β k c F - reading (r (j+1)) β k c F‖

theorem variation (a : width N ≤ r 0) (h : Monotone r)
    (d : ∀ j ≤ m, Islands (areas (r j) c) F)
    (g : ∀ i, Detached (stencilZone (c i))ᶜ (F i)) (p : 0 ≤ β) (k : ℤ) :
    lengthAt r m β k c F ^ 2 ≤
      (∑ j ∈ range m, toll (r j) (r (j+1)) β k c) *
        (powerAt (r 0) β c F - powerAt (r m) β c F) := by
  rw [← sum_range_sub' (fun j => powerAt (r j) β c F) m]
  refine sum_estimate (fun j _ => toll_nn _ _ _ _ _) ?_ (fun _ _ => norm_nonneg _) ?_
  · intro j v
    rw [← surface_energy (h (Nat.le_succ j)) (d j v.le) (d _ v) p]
    exact power_nn _ _
  intro j v
  exact band_bound (a.trans (h (Nat.zero_le _))) (h (Nat.le_succ j)) (d j v.le) (d _ v) g p k

lemma total_change (r : ℕ → ℝ) (m : ℕ) (β : ℝ) (k : ℤ) (c : Fin n → Site N)
    (F : Fin n → Field N → ℂ) :
    ‖reading (r 0) β k c F - reading (r m) β k c F‖ ≤ lengthAt r m β k c F := by
  rw [← sum_range_sub' (fun j => reading (r j) β k c F) m]
  exact norm_sum_le _ _

end YMCS.Marked.Shell
end
