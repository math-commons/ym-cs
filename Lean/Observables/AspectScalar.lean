import AspectScreen

/-!
# A bare partition function criterion equivalent to the clover scalar input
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

variable {Q : Period → ℝ} {r : ℕ}

lemma profile_uniform (a : Candidate 1 l P) (f : Replicas.Profile l Q)
    (w : Uniform (Stress.rect Q) z (log d)) :
    Uniform (Stress.rect P) (z+P (refPeriod 1)/1^3) (log d) := by
  have h := (Stress.relative_data a).2
  intro K ε e
  filter_upwards [eventually_gt_atTop 0,w K ε e] with L p b
  intro t i x j y m
  have v := cell_live (p.trans_le i.1) (p.trans_le j.1) (p.trans_le m.1)
  haveI := thermal_samples one_pos _ v
  have u : Stress.rect Q t x y = Stress.rect (relative P 1) t x y :=
    tendsto_nhds_unique (f.2 _ v) (h.2 _ v)
  rw [show LimitRank.excess (Stress.rect P) (z+P (refPeriod 1)/1^3) t x y =
      LimitRank.excess (Stress.rect Q) z t x y by
    rw [LimitRank.excess,LimitRank.excess,u]
    unfold Stress.rect relative slide
    simp [ObservationGrid.cell,massVol]
    ring]
  exact b _ i _ j _ m

theorem screen_scalar (l r : ℕ) (s : 0 < S) (u : 0 < R) :
    Screen 1 l S R (log ((r:ℝ)+1/2)) ↔ ThermalBound.Scalar l r := by
  obtain ⟨P,a,_⟩ := Descent.common_profile (l:ℤ) one_pos
  constructor
  · intro h
    obtain ⟨z,d,q,v,b,_⟩ := h.identify one_pos a s u
    have i : (d:ℝ) ≤ r+1/2 :=
      (Real.log_le_log_iff (by exact_mod_cast q) (by positivity)).mp b
    have j : d ≤ r := by
      by_contra! y
      have t : (r:ℝ)+1 ≤ d := by exact_mod_cast Nat.succ_le_of_lt y
      linarith
    obtain ⟨m,f⟩ := Stress.relative_data a
    obtain ⟨μ,p,w⟩ := (relative_uniform v 1).fast q m.trace
    exact ⟨_,_,_,_,f,q,j,p,w⟩
  rintro ⟨Q,z,d,μ,f,q,j,p,w⟩
  refine screen_of_rank one_pos a s u q
    (profile_uniform a f (Cylinder.uniform_log w q p)) ?_
  exact log_lt_log (by exact_mod_cast q) ((Nat.cast_le.mpr j).trans_lt
    (lt_add_of_pos_right _ (by norm_num)))

#print axioms profile_uniform
#print axioms screen_scalar

end YMCS.Five.Exterior.Slab.AlongTime
