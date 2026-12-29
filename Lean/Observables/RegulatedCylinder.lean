import RegulatedCompare

/-!
# The cutoff and infinite-time limits can be taken together when the low states survive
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

theorem joint_forward (f : Replicas.Profile l Z₀) (sp : Spectrum (Stress.rect Z₀))
    (h : Stress.Edge (sp.L A.size B.size) d) (y : LongTime N₀) (b : Retains l A B N₀ d)
    (p : Forward A.size B.size P) (k : Tracks P J) :
    Tendsto (fun w => rawAt l A B P J w (N₀ w)) BoxControl.fine
      (𝓝 (limit l A.size B.size P)) := by
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  have a := (tends l A.pos B.pos p.1).comp length_top
  have r : ∀ᶠ _n : ℕ in atTop,
      ∀ᶠ w in BoxControl.fine, dist (rawAt l A B P J w (N₀ w)) (limit l A.size B.size P) < ε := by
    filter_upwards [eventually_gt_atTop 0,p.fits,
      length_top.eventually (p.1.clear A.pos B.pos),length_top.eventually ((p.pair p).clear A.pos B.pos),
      (err_vanishes l sp h p).eventually (gt_mem_nhds (pow_pos (by positivity : 0 < ε/3) 2)),
      Metric.tendsto_nhds.mp a (ε/3) (by positivity)] with n q t j i v u
    have z := placed_limit l j (rect_limit (arm q) A B BoxControl.shrinks)
      (fun _ => rfl) (fun _ => rfl) k
    filter_upwards [compare_late f sp h y b t k q i v (by positivity),
      Metric.tendsto_nhds.mp z (ε/3) (by positivity)] with w g o
    have m := dist_triangle (rawAt l A B P J w (N₀ w))
      (placed (rectangle (arm q) A B) l P J w) (torus l A.size B.size P (length n))
    refine lt_of_le_of_lt (dist_triangle _ (torus l A.size B.size P (length n)) _) ?_
    dsimp only [Function.comp_apply] at u
    change dist _ (torus l A.size B.size P (length n)) < ε/3 at o
    linarith only [g,o,u,m]
  exact r.exists.choose_spec

theorem joint_simple (f : Replicas.Profile l Z₀) (sp : Spectrum (Stress.rect Z₀))
    (h : Stress.Edge (sp.L A.size B.size) 1) (y : LongTime N₀) (p : Forward A.size B.size P) (k : Tracks P J) :
    Tendsto (fun w => rawAt l A B P J w (N₀ w)) BoxControl.fine
      (𝓝 (limit l A.size B.size P)) :=
  joint_forward f sp h y (y.one l A B) p k

#print axioms joint_forward
#print axioms joint_simple

end YMCS.Marked.InfiniteBox.Cylinder
