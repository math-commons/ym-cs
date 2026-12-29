import RegulatedRatio

/-!
# Every fixed trial eventually passes as the mesh spacing decreases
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

lemma fixed_accepted (f : Replicas.Profile l Z₀) (sp : Spectrum (Stress.rect Z₀))
    (h : Stress.Edge (sp.L A.size B.size) d) (q : 0 < n) :
    ∀ᶠ w in BoxControl.fine, accepts l A B d w n := by
  have e : 0 < (d:ℝ) := by exact_mod_cast h.1
  have j := h.mass_lower (sp.heat _ _ A.pos B.pos) (BoxControl.positive q)
  have t := ((count_limit f sp A B (arm q)).log (e.trans_le j).ne').const_mul ((n:ℝ)-1)
  have p : 1 ≤ (n:ℝ) := by exact_mod_cast q
  have r := (sub_lt_self (((n:ℝ)-1)*log d) zero_lt_one).trans_le
    (mul_le_mul_of_nonneg_left (log_le_log e j) (sub_nonneg.mpr p))
  filter_upwards [t.eventually (lt_mem_nhds r)] with w b
  refine ⟨q,?_⟩
  rw [multiple_cancel _ _ _ _ q]
  change ((n:ℝ)-1)*log d-1 < ((n:ℝ)-1)*log (atCount l A B w n) at b
  linarith only [b,logs_decrease l A B w q]

def trials (w : Mesh 1) := ⌊w.a⁻¹⌋₊

lemma trials_grow : Tendsto trials BoxControl.fine atTop := by
  have r : Tendsto Mesh.a BoxControl.fine (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨BoxControl.shrinks,.of_forall fun w => w.pos⟩
  exact tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.comp r)

def pick (l : ℕ) (A B : Beam) (d : ℕ) (w : Mesh 1) :=
  Nat.findGreatest (accepts l A B d w) (trials w)

theorem pick_grows (f : Replicas.Profile l Z₀) (sp : Spectrum (Stress.rect Z₀))
    (h : Stress.Edge (sp.L A.size B.size) d) :
    Tendsto (pick l A B d) BoxControl.fine atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [trials_grow.eventually (eventually_ge_atTop (n+1)),
    fixed_accepted f sp h (Nat.succ_pos n)] with w i j
  exact (Nat.le_succ n).trans (Nat.le_findGreatest i j)

lemma pick_passes (f : Replicas.Profile l Z₀) (sp : Spectrum (Stress.rect Z₀))
    (h : Stress.Edge (sp.L A.size B.size) d) :
    ∀ᶠ w in BoxControl.fine, accepts l A B d w (pick l A B d w) := by
  filter_upwards [trials_grow.eventually (eventually_ge_atTop 1),
    fixed_accepted f sp h (Nat.succ_pos 0)] with w i j
  exact Nat.findGreatest_spec i j

#print axioms fixed_accepted
#print axioms trials_grow
#print axioms pick_grows
#print axioms pick_passes

end YMCS.Marked.InfiniteBox.Cylinder
