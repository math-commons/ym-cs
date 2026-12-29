import RegulatedChange

/-!
# When a diverging lattice time preserves the limiting thermal multiplicity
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

def Retains (l : ℕ) (A B : Beam) (N₀ : Mesh 1 → ℕ) (d : ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ w in BoxControl.fine, (d:ℝ)-ε ≤ countAt l A B w (N₀ w)

lemma LongTime.one (y : LongTime N₀) (l : ℕ) (A B : Beam) : Retains l A B N₀ 1 := by
  intro ε e
  filter_upwards [y.past (Nat.zero_lt_succ 0)] with w h
  rw [Nat.cast_one]
  exact (sub_le_self _ e.le).trans (pop_one (held w) l _ _ ((BoxControl.full_big w 1).trans h))

lemma count_large (sp : Spectrum (Stress.rect Z₀)) (h : Stress.Edge (sp.L A.size B.size) d) :
    Tendsto (fun n => Stress.heatMass (Stress.slice Z₀ A.size B.size) (sp.L A.size B.size)
      (length n)) atTop (𝓝 (d:ℝ)) :=
  (h.mass_limit (sp.heat _ _ A.pos B.pos)).comp length_top

lemma count_below (f : Replicas.Profile l Z₀) (sp : Spectrum (Stress.rect Z₀))
    (h : Stress.Edge (sp.L A.size B.size) d) (y : LongTime N₀)
    (e : 0 < ε) : ∀ᶠ w in BoxControl.fine, countAt l A B w (N₀ w) < (d:ℝ)+ε := by
  obtain ⟨n,p,c⟩ := ((eventually_gt_atTop 0).and ((count_large sp h).eventually
    (gt_mem_nhds (lt_add_of_pos_right _ e)))).exists
  have i := (count_limit f sp A B (arm p)).eventually (gt_mem_nhds c)
  filter_upwards [i,y.past p] with w a b
  exact (pop_anti (held w) l (A.len w) (B.len w) (BoxControl.full_big w n) b).trans_lt a

theorem retains_iff (f : Replicas.Profile l Z₀) (sp : Spectrum (Stress.rect Z₀))
    (h : Stress.Edge (sp.L A.size B.size) d) (y : LongTime N₀) :
    Retains l A B N₀ d ↔
      Tendsto (fun w => countAt l A B w (N₀ w)) BoxControl.fine (𝓝 (d:ℝ)) := by
  constructor
  · intro r
    refine Metric.tendsto_nhds.mpr fun ε e => ?_
    filter_upwards [r _ (half_pos e),count_below f sp h y e] with w a b
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  intro r ε e
  exact (r.eventually (lt_mem_nhds (sub_lt_self _ e))).mono fun _ c => le_of_lt c

#print axioms LongTime.one
#print axioms count_large
#print axioms count_below
#print axioms retains_iff

end YMCS.Marked.InfiniteBox.Cylinder
