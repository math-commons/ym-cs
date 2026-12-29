import AspectDiagnostics
import LongThermal

/-!
# Two growing signed traces suffice at some finite thermal rank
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

def StableRank (P : Period → ℝ) :=
  ∃ z d, 0 < (d : ℕ) ∧ Uniform (Stress.rect P) z (log d)

theorem series.rank (p : 0 < g) (a : Candidate g k P) (u : 0 < R) (h : series P R) :
    StableRank P := by
  obtain ⟨r,_,t⟩ := h.stable p a u
  obtain ⟨n,i,b⟩ := t.exists
  have y := b 0
  rw [show slide P 0 = P by funext x; simp [slide]] at y
  obtain ⟨z,d,q,_,v⟩ := y
  obtain ⟨μ,e,w⟩ := v.fast q (unpriced p a i)
  exact ⟨_,d,q,Cylinder.uniform_log (ThermalBound.resize i w) q (div_pos e i)⟩

theorem series.clovers (a : Candidate 1 l P) (u : 0 < R) (h : series P R) :
    ∃ d α, Ranked l d α := by
  obtain ⟨r,_,t⟩ := h.stable one_pos a u
  obtain ⟨n,i,b⟩ := t.exists
  let c := -(P (refPeriod 1)/1^3)
  obtain ⟨z,d,q,_,v⟩ := b c
  obtain ⟨μ,e,w⟩ := v.fast q (actual_trace one_pos a i c)
  have y := ThermalBound.resize i w
  exact ⟨d,μ/length R n,certify_rank (Stress.relative_data a).2 q (div_pos e i)
    (fun _ _ m => Band.lower_rate y m.le)⟩

#print axioms series.rank
#print axioms series.clovers

end YMCS.Five.Exterior.Slab.AlongTime
