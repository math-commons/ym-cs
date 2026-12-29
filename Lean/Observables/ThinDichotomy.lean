import ThinRank

/-!
# Uniform thin-box alternative at the cutoff
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Thin
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N V u B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

theorem integer (a : Candidate g₂ k P) (q : 0 < g₂) (i : 0 < S)
    (w : Uniform (Stress.rect P) z (log d)) (o : 0 < d) :
    Tendsto (best g₂ k S) (𝓝[>] 0) (𝓝 (d:ℝ)) := by
  obtain ⟨B,_,h⟩ := pinched a q w o
  have u := cap_limit (d-1) B
  rw [show ((d-1:ℕ):ℝ)+1 = d by exact_mod_cast Nat.sub_add_cancel o] at u
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' u tendsto_const_nhds
    (short.mono fun t p => (h S i t p.1 p.2).1)
    (short.mono fun t p => (h S i t p.1 p.2).2)

theorem unbounded (a : Candidate g₂ k P) (q : 0 < g₂)
    (w : ∀ r, ¬ Stable (Stress.rect P) r) (C : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ S, 0 < S → C ≤ best g₂ k S t := by
  obtain ⟨r,j⟩ := exists_nat_gt C
  obtain ⟨B,h⟩ := (enough (Nat.succ_pos r)).exists
  have d : C < ((r+1:ℕ):ℝ)+1 := by push_cast;linarith
  filter_upwards [short,(cap_limit (r+1) B).eventually (lt_mem_nhds d)] with t p v
  exact fun _ i => lower a q i p.1 fun _ l => v.le.trans
    (floor h a q (w _) l p.1 p.2).le

theorem alternative (l : ℕ) :
    (∃ d : ℕ, 0 < d ∧ (∀ S : ℝ, 0 < S → Tendsto (best 1 l S) (𝓝[>] 0) (𝓝 (d:ℝ))) ∧
      ∀ r, ThermalBound.Scalar l r ↔ d ≤ r) ∨
    (∀ C : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ S : ℝ, 0 < S → C ≤ best 1 l S t) := by
  obtain ⟨P,a,_⟩ := Descent.common_profile (l:ℤ) one_pos
  by_cases h : ∃ r, Stable (Stress.rect P) r
  · obtain ⟨_,z,d,p,_,w⟩ := h
    refine Or.inl ⟨d,p,fun _ i => integer a one_pos i w p,fun r => ?_⟩
    rw [← AlongTime.Window.standard_iff (r:=r) a]
    exact ⟨min_rank w p,fun j => ⟨_,_,p,j,w⟩⟩
  exact Or.inr (unbounded a one_pos (not_exists.mp h))

#print axioms integer
#print axioms unbounded
#print axioms alternative

end YMCS.Five.Exterior.OneSquare.Thin
