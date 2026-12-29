import BroadBand

/-!
# Spending a part of the comparable-box rate on spatial volume
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Broad
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N V B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

open LimitRank (side)
variable {κ K A D μ : ℝ} {σ : Spectrum F}

theorem rates (q : Trace F) (h : Fast F z d (pref d) μ) (j : 0 < d)
    (v : 0 ≤ s) (a : 0 < A) (e : charge d*s + d*A < μ) :
    ∃ R, 0 < R ∧ Estimates F d R s A := by
  have p : 0 < (d:ℝ) := by exact_mod_cast j
  let M := (charge d*s + d*A)/d
  have eq : (d:ℝ)*M = charge d*s + d*A := mul_div_cancel₀ _ p.ne'
  have b : 0 < M := div_pos
    (add_pos_of_nonneg_of_pos (mul_nonneg (charge_nn _) v) (mul_pos p a)) p
  obtain ⟨R,k,l⟩ := family h j b (eq.trans_lt e)
  exact ⟨R,k,estimates q l j k v a (by linarith only [eq])⟩

theorem positive (q : Trace F) (h : Fast F z d (pref d) μ) (i : 0 < μ) (j : 0 < d) :
    ∃ R s A, 0 < R ∧ 0 < s ∧ 0 < A ∧ Estimates F d R s A := by
  have p : 0 < charge d + d := add_pos_of_nonneg_of_pos (charge_nn _) (by positivity)
  let b := μ/2/(charge d + d)
  have v : 0 < b := by unfold b; positivity
  obtain ⟨R,k,w⟩ := rates q h j v.le v (by
    rw [← add_mul,show (charge d+d)*b = μ/2 from mul_div_cancel₀ _ p.ne']
    linarith only [i])
  exact ⟨R,b,b,k,v,v,w⟩

theorem actual (i : 0 < g₂) (a : Candidate g₂ k P) (w : Stable (Stress.rect P) r) :
    ∃ z d R s A, 0 < d ∧ d ≤ r ∧ Uniform (Stress.rect P) z (log d) ∧
      0 < R ∧ 0 < s ∧ 0 < A ∧ Estimates (Stress.rect P) d R s A := by
  obtain ⟨z,d,μ,j,u,b,l,h⟩ := w.fast (Band.raw_trace i a)
  obtain ⟨R,s,A,m,n,t,f⟩ := positive (Band.raw_trace i a) h b j
  exact ⟨z,d,R,s,A,j,u,l,m,n,t,f⟩

theorem physical (a : Candidate 1 l P) (w : ThermalBound.Scalar l r) :
    ∃ z d R s A, 0 < d ∧ d ≤ r ∧ Uniform (Stress.rect P) z (log d) ∧
      0 < R ∧ 0 < s ∧ 0 < A ∧ Estimates (Stress.rect P) d R s A :=
  actual one_pos a ((AlongTime.Window.standard_iff a).mpr w)

#print axioms rates
#print axioms positive
#print axioms actual
#print axioms physical

end YMCS.Five.Exterior.Broad
