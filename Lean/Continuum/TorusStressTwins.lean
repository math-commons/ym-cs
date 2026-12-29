import TorusStressThreeBack
/-! Take the absolute value after integrating the signed histories. Both masses stay strictly positive on sufficiently fine paired rectangles. -/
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

open Torus.Bridge.Chart
variable {Q : ι → Mesh 1} {N M J : ι → ℕ}
variable {n m j : ℕ}
open Shell Shell.LocalPhase
variable {R : Selection} {o : ℕ+} {θ τ : ℝ}
open Shell.Unpaired Shell.MarkFlow
open Real

open Five.Exterior Five.Exterior.LimitRank
variable {B H K T : ℝ} {r : ℕ}

def retainedSize (k : ℤ) (R : Selection) (q : Mesh 1) (n m j : ℕ) :=
  ‖acceptedMass k R (patch q n m j)‖

lemma positive_size (w : Reliable k R)
    (d : Tendsto (fun i => (Q i).a) l (𝓝 0)) (p : 0 < t) (u : 0 < x) (v : 0 < y)
    (a : tracks (fun i => (Q i).a) l N t)
    (b : tracks (fun i => (Q i).a) l M x)
    (c : tracks (fun i => (Q i).a) l J y) :
    ∀ᶠ i in l, 0 < retainedSize k R (Q i) (N i) (M i) (J i) := by
  filter_upwards [(patch_data d p u v a b c k).1.eventually (w.live (cell_live p u v))]
    with i h
  rw [retainedSize,accepted_factor,norm_mul]
  exact mul_pos (lt_of_lt_of_le (by norm_num) h) (norm_pos_iff.mpr (grid_nz k _))

lemma paired_cancel (q : Mesh 1) (k : ℤ) (R : Selection) (n m j : ℕ)
    (a : 0 < retainedSize k R q n m j) (b : 0 < retainedSize k R q (n+n) m j) :
    doubled (fun i => measured q k R i m j) n =
      retainedSize k R q n m j ^ 2 / retainedSize k R q (n+n) m j := by
  have e : doubled (fun i => measured q k R i m j) n =
      doubled (fun i => log (retainedSize k R q i m j)) n := by
    simp only [doubled,measured,massLog,acceptedLog,retainedSize,Nat.cast_add]
    ring_nf
  rw [e,doubled,exp_sub,two_mul,exp_add,exp_log a,exp_log b,sq]

end YMCS.Marked.Stress
end
