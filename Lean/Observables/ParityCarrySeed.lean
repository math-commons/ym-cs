import ParityCarryPlan
/-!
# Exact starting sample at every depth of the level-one construction
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ} {N M : Shape}

variable (S : LadderScheme l τ 1) (r : Rule S.setup) (m : ℕ+) (hL : 0 < L)

lemma run_scale (hg : 0 < g) (j : ℕ) :
    distance L (fraction m) / (grid m j hL).a =
      running (L:=L) m g * beta g (grid m j hL).a := by
  unfold running beta
  field_simp

def startingMark (j : ℕ) :
    Frame r (sites L (fraction m)).2 (running (L:=L) m g) → Prop :=
  Bare.origin (grid m j hL).a (distance L (fraction m)) (grid m j hL).ref
    (labels diagonal shear)

theorem at_mesh (hg : 0 < g) (pay : r.B * Bare.factor S.setup ≤ r.D) (j : ℕ)
    (Y : Field (grid m j hL).sides → ℝ) (floor : r.threshold ≤ beta g (grid m j hL).a) :
    ∃ d : Carry.State r (sites L (fraction m)).2 (running (L:=L) m g) Y
      (beta g (grid m j hL).a),
      d.sample (Laws.start _ (beta g (grid m j hL).a) 1) = clusterSample m j hL g ∧
      Front S.rate₀ (Laws.start _ (beta g (grid m j hL).a) 1) d ∧ OddState d ∧
      startingMark (g:=g) S r m hL j d.frame := by
  obtain ⟨d,b,q⟩ := Bare.prepare r (grid m j hL).ref (sites L (fraction m)).2
    (labels diagonal shear) Y (grid m j hL).pos (geom m hL).distance_pos (run_pos m hL hg)
      floor (run_scale m hL hg j) pay S.expense
  refine ⟨d,?_,q⟩
  have eq : d.observable = (fun U => ∏ i, Bare.field (grid m j hL).a (beta g (grid m j hL).a)
      1 (grid m j hL).ref (distance L (fraction m)) (labels diagonal shear i) ((obs m j hL).node i) U) := by
    rw [← positions]
    exact b
  exact congrArg (Cluster.Sample.mk _ (Laws.start (cube (grid m j hL).ref)
    (beta g (grid m j hL).a) 1)) eq

theorem start_seed (hg : 0 < g) (pay : r.B * Bare.factor S.setup ≤ r.D)
    (v : ℕ+) (u w : ℕ) (h : r.threshold ≤ stop L g v) :
    Seed r (sites L (fraction (separationIndex v l u))).2
      (running (L:=L) (separationIndex v l u) g) S.rate₀ (u+w) (cube (topCount v))
      (stop L g v) (clusterSample (separationIndex v l u) (meshIndex l w) hL g)
      (startingMark (g:=g) S r (separationIndex v l u) hL (meshIndex l w)) := by
  let m := separationIndex v l u
  let j := meshIndex l w
  intro N t
  have f : N = (grid m j hL).sides := by
    funext i
    apply Subtype.ext
    exact (t i).trans (mesh_count v l u w).symm
  subst N
  have p := r.floor.trans_le (r.threshold_floor.trans h)
  have k : r.threshold ≤ stop L g v * (l.val:ℝ)^(u+w) := h.trans
    (le_mul_of_one_le_right p.le (one_le_pow₀ (by exact_mod_cast l.pos)))
  have e : beta g (grid m j hL).a = stop L g v * (l.val:ℝ)^(u+w) := by
    change 4 / (L / (count (separationIndex v l u) (meshIndex l w):ℝ) * g) = _
    rw [mesh_count,Nat.cast_mul,Nat.cast_pow]
    unfold stop
    rw [div_mul_eq_div_div,div_div_eq_mul_div,div_div_eq_mul_div]
    ring
  rw [← e] at k ⊢
  exact fun Y => at_mesh S r m hL hg pay j Y k

#print axioms at_mesh
#print axioms start_seed
end YMCS.Torus.ParityClover.Grid
end
