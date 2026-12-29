import AspectCeiling

/-!
# The comparison ceiling controls the thermal rank and the clover vacuum dimension
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}

lemma relative_uniform (v : Uniform (Stress.rect P) z (log d)) (S : ℝ) :
    Uniform (Stress.rect (relative P S)) (z-P (refPeriod S)/S^3) (log d) := by
  intro K ε e
  filter_upwards [v K ε e] with L h
  intro t i x j y m
  rw [show LimitRank.excess (Stress.rect (relative P S)) (z-P (refPeriod S)/S^3) t x y =
      LimitRank.excess (Stress.rect P) z t x y by
    unfold LimitRank.excess Stress.rect relative slide
    simp [ObservationGrid.cell,massVol]
    ring]
  exact h _ i _ j _ m

theorem clover_rank (a : Candidate 1 l P) (q : 0 < d)
    (v : Uniform (Stress.rect P) z (log d)) : ∃ α, Ranked l d α := by
  obtain ⟨b,f⟩ := Stress.relative_data a
  obtain ⟨μ,p,w⟩ := (relative_uniform v 1).fast q b.trace
  exact ⟨μ,certify_rank f q p (fun _ _ e => Band.lower_rate w e.le)⟩

theorem Ceiling.clovers (h : Ceiling 1 l S R B) (s : 0 < S) (u : 0 < R) :
    ∃ d α, Ranked l d α ∧ log d ≤ B := by
  obtain ⟨P,a,_⟩ := Descent.common_profile (l:ℤ) one_pos
  obtain ⟨_,d,q,v,b,_⟩ := h.identify one_pos a s u
  obtain ⟨α,h⟩ := clover_rank a q v
  exact ⟨d,α,h,b⟩

#print axioms relative_uniform
#print axioms clover_rank
#print axioms Ceiling.clovers

end YMCS.Five.Exterior.Slab.AlongTime
