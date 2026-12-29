import GroundTransfer

/-!
# A replication inequality for the top transfer weight suffices at arbitrary finite rank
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

variable {Q : Period → ℝ} {r m j : ℕ} {q : Mesh 1}
variable {U : Spectrum (Stress.rect (relative P 1))} {W : Spectrum (Stress.rect Q)}
open Stencil

def Replication (k : ℤ) (R : ℝ) :=
  ∃ e : ℕ → ℝ, Summable e ∧
    ∀ n, ∃ᶠ q in base 1 (length R n), replicateBound k (e n) q

theorem ground_test (f : Replicas.Profile k Q) (W : Spectrum (Stress.rect Q)) (u : 0 < R) :
    Replication k R ↔ Summable (variation W R) := by
  constructor
  · rintro ⟨e,t,b⟩
    exact Summable.of_nonneg_of_le (variation_nn W u)
      (fun n => le_of_tendsto_of_frequently (ground_cost_limit f W u n)
        ((b n).mono fun q y => (replicate_iff ..).mp y)) t
  intro v
  refine ⟨_,v.add (inv_ratio_sum 1),fun n => ?_⟩
  haveI := base_live one_pos (long u n)
  have h := (ground_cost_limit f W u n).eventually
    (gt_mem_nhds (lt_add_of_pos_right (variation W R n) (one_div_pos.mpr (ratio_pos n))))
  exact (h.mono fun q b => (replicate_iff ..).mpr (le_of_lt b)).frequently

theorem replication_iff (a : Candidate 1 k P) (u : 0 < R) :
    Replication k R ↔ StableRank P := by
  obtain ⟨b,f⟩ := Stress.relative_data a
  obtain ⟨U⟩ := spectra b.trace
  exact (ground_test f U u).trans (normalized_iff a U u)

theorem replication_screen (k : ℤ) (s : 0 < S) (u : 0 < R) :
    Replication k R ↔ ∃ B, Screen 1 k S R B := by
  obtain ⟨P,a,_⟩ := Descent.common_profile k one_pos
  exact (replication_iff a u).trans (screen_iff one_pos a s u).symm

theorem Replication.clovers (h : Replication l R) (u : 0 < R) :
    ∃ d α, Ranked l d α := by
  obtain ⟨_,b⟩ := (replication_screen l one_pos u).mp h
  obtain ⟨d,α,g,_⟩ := b.clovers one_pos u
  exact ⟨d,α,g⟩

#print axioms ground_test
#print axioms replication_iff
#print axioms replication_screen
#print axioms Replication.clovers

end YMCS.Five.Exterior.Slab.AlongTime
