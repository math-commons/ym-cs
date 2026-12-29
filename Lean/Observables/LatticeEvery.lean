import LatticeStrip

/-!
# All rectangular exhaustions at a fixed spacing
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Discrete
open Padding
open Five.Exterior.Slab.AlongTime.Lattice (Ready Charge width height height_step width_height fits allowance allowance_pos budget budget_decay)
open Torus Torus.ShortTrace Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ hiding budget
open XJ.Match.Cross.Gram.Board
open XJ.Match hiding width
open LengthChange (Port rect count side mass)
open XJ.Match.Cross.Gram
open Shell.Unpaired hiding width
open Chart (dim)
open Stress (leafLog bareList bare_valid unitWeight)
variable {β ε α K H L R C η μ S : ℝ} {l : ℕ}
variable {n j m t s a b c u d r i : ℕ}
variable {T : Finset Vertex} {w : Mesh 1} {p : Fin m → Label}
variable {A : Fin m → Site (rect a b r r)} {D : Fin m → Site (rect a b r s)}
variable {ι : Type*} {φ : Filter ι} {G : ι → Mesh 1} {N M J : ι → ℕ}
variable {P : Pattern m} {Q E : Finset Vertex → Prop}

lemma StartBox.turn (h : StartBox w l P r H) : StartBox w l (rotate P) r H :=
  ⟨h.enough,h.early.turn,h.scalar,h.marked.cycle⟩

theorem StartBox.all_boxes (h : StartBox w l P r H) (o : 5 ≤ i)
    (x : scale r i ≤ a) (y : scale r i ≤ b) (z : scale r i ≤ c) :
    dist (valueAt w l P a b c) (onCube w l P r i) ≤ 3*bill H 2 i := by
  by_cases v : a ≤ b ∧ a ≤ c
  · exact h.short o x v.1 v.2
  by_cases u : b ≤ c
  · have d := h.turn.short o y u (by omega : b ≤ a)
    simpa only [onCube,value_turn] using d
  have d := h.turn.turn.short o z (by omega : c ≤ a) (by omega : c ≤ b)
  simpa only [onCube,value_turn] using d

lemma StartBox.every_box (h : StartBox w l P r H) {a b c : ι → ℕ}
    (x : Tendsto a φ atTop) (y : Tendsto b φ atTop) (z : Tendsto c φ atTop) :
    Tendsto (fun j => valueAt w l P (a j) (b j) (c j)) φ (𝓝 (thermodynamic w l P)) := by
  refine Metric.tendsto_nhds.mpr fun ε u => ?_
  have b₀ := (bill_decay (zero_le_one.trans h.enough) 2).const_mul 5
  rw [mul_zero] at b₀
  obtain ⟨i,q,d⟩ := ((eventually_ge_atTop (5:ℕ)).and (b₀.eventually (gt_mem_nhds u))).exists
  have g : Cheap (2*1) i := by rw [mul_one];exact ⟨le_rfl,q,fun n _ => budget_two n⟩
  have t := h.close g
  rw [dist_comm,mul_one] at t
  filter_upwards [x.eventually (eventually_ge_atTop (scale r i)),
    y.eventually (eventually_ge_atTop (scale r i)),z.eventually (eventually_ge_atTop (scale r i))]
    with j v w' e
  apply (dist_triangle _ (onCube w l P r i) _).trans_lt
  change 5*bill H 2 i < ε at d
  linarith only [d,t,h.all_boxes q v w' e]

theorem fixed_lattice_all (h : Ready (beta 1 w.a) l (width r)) (P : Pattern m)
    {a b c : ι → ℕ} (x : Tendsto a φ atTop) (y : Tendsto b φ atTop) (z : Tendsto c φ atTop) :
    Tendsto (fun j => valueAt w l P (a j) (b j) (c j)) φ (𝓝 (thermodynamic w l P)) := by
  obtain ⟨_,_,d⟩ := start_later h P
  simpa only [move_eq,move_infinite] using d.every_box x y z

#print axioms StartBox.turn
#print axioms StartBox.all_boxes
#print axioms StartBox.every_box
#print axioms fixed_lattice_all

end YMCS.Marked.InfiniteBox.Discrete
