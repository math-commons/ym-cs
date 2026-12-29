import RegulatedChoice

/-!
# A common cutoff schedule chosen with signed unmarked traces alone
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.Slab.AlongTime (residual residual_anti residual_nn)
variable {β ε δ z : ℝ} {sp : Spectrum (Stress.rect Z₀)}
variable {N₀ : Mesh 1 → ℕ} {Y₀ : ℕ → ℝ}
variable {J : Coordinates m}

def chosen (l : ℕ) (A B : Beam) (d : ℕ) (w : Mesh 1) :=
  BoxControl.full w (pick l A B d w)

lemma chosen_long (f : Replicas.Profile l Z₀) (sp : Spectrum (Stress.rect Z₀))
    (h : Stress.Edge (sp.L A.size B.size) d) :
    LongTime (chosen l A B d) := by
  have a := Orbit.ticks_limit BoxControl.shrinks (by norm_num : (0:ℝ) < 1/3)
  have y := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (pick_grows f sp h)
  have j := (a.const_mul 2).pos_mul_atTop (by norm_num : (0:ℝ) < 2*(1/3)) y
  refine j.congr' ?_
  filter_upwards [pick_passes f sp h] with w t
  rw [chosen,BoxControl.full_eq w t.1]
  change 2*(w.a*BoxControl.unit w)*(pick l A B d w:ℝ) = _
  push_cast
  ring

lemma chosen_keeps (f : Replicas.Profile l Z₀) (sp : Spectrum (Stress.rect Z₀))
    (h : Stress.Edge (sp.L A.size B.size) d) :
    Retains l A B (chosen l A B d) d := by
  have y := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (pick_grows f sp h)
  have j := (((tendsto_const_nhds (x:=log d+1)).div_atTop y).const_sub (log d)).rexp
  rw [sub_zero,exp_log (by exact_mod_cast h.1 : (0:ℝ) < d)] at j
  intro ε e
  filter_upwards [j.eventually (lt_mem_nhds (sub_lt_self _ e)),pick_passes f sp h] with w a b
  exact (le_of_lt a).trans (accept_lower b)

theorem chosen_converges (f : Replicas.Profile l Z₀) (sp : Spectrum (Stress.rect Z₀))
    (h : Stress.Edge (sp.L A.size B.size) d) (p : Forward A.size B.size P) (k : Tracks P J) :
    Tendsto (fun w => rawAt l A B P J w (chosen l A B d w)) BoxControl.fine
      (𝓝 (limit l A.size B.size P)) :=
  joint_forward f sp h (chosen_long f sp h) (chosen_keeps f sp h) p k

#print axioms chosen_long
#print axioms chosen_keeps
#print axioms chosen_converges

end YMCS.Marked.InfiniteBox.Cylinder
