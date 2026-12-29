import BoxWordPlace

/-!
# The physical clovers and their copies converge on each fixed box
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}

variable {G : Mesh 1 → Mesh 1}

def positions (G : Mesh 1 → Mesh 1) (P : Plan m) (F : Fin n → Vertex × Fin m)
    (w : Mesh 1) : Observation 1 n :=
  ⟨G w, fun j => Board.site (nodes (G w).sides w P (F j).2) (F j).1,fun _ _ => 0⟩

lemma coordinate (h : Inside P L) (v : Tendsto G BoxControl.fine (approach thermalNode L))
    (q : ∀ w, (G w).a = w.a) (j : Fin m) (i : Axis) :
    Tendsto (fun w => ((nodes (G w).sides w P j i).val:ℝ)/((G w).sides i).val)
      BoxControl.fine (𝓝 (P.pos j i/L i)) := by
  have y := tendsto_pi_nhds.mp (tendsto_comap_iff.mp v).snd_nhds i
  change Tendsto (fun w => (G w).a * (((G w).sides i).val:ℝ)) _ (𝓝 (L i)) at y
  simp only [q] at y
  have a := Shell.block_length (r:=id) BoxControl.shrinks (h.2.2 j i).1
  have z := h.1 i
  refine (a.div y z.ne').congr' ?_
  filter_upwards [a.eventually_lt y (by linarith [(h.2.2 j i).2])] with w t
  have g : Shell.blocks (P.pos j i) w < ((G w).sides i).val := by
    exact_mod_cast (mul_lt_mul_iff_right₀ w.pos).mp t
  simp only [nodes,Pi.div_apply,id_eq,ZMod.val_natCast_of_lt g]
  exact mul_div_mul_left _ _ w.pos.ne'

lemma positions_limit (h : Inside P L) (v : Tendsto G BoxControl.fine (approach thermalNode L))
    (q : ∀ w, (G w).a = w.a) (F : Fin n → Vertex × Fin m) :
    Tendsto (positions G P F) BoxControl.fine (approach fieldNode (stencil P L F)) := by
  have y := tendsto_comap_iff.mp v
  refine tendsto_comap_iff.mpr (y.fst_nhds.prodMk_nhds (y.snd_nhds.prodMk_nhds
    (tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun i => ?_)))
  let x := fun w => nodes (G w).sides w P (F j).2
  have l := coordinate h v q (F j).2 i
  change Tendsto (fun w => ((Board.site (x w) (F j).1 i).val:ℝ) /
    ((G w).sides i).val + ((0:ℤ):ℝ)) _ (𝓝 (posAt P L (F j) i))
  cases c : (F j).1 i
  · simpa only [c,Bool.false_eq_true,if_false,Board.site,Int.cast_zero,add_zero,posAt,x] using l
  have b := ((tendsto_const_nhds (x:=(1:ℝ))).sub l).sub (reciprocal_limit h.1 v i)
  rw [sub_zero] at b
  simp only [c,if_true,Board.site,Int.cast_zero,add_zero,posAt]
  refine b.congr fun w => ?_
  have z := congrArg (Nat.cast : ℕ → ℝ) (mirror_val (x w i))
  push_cast at z
  have f : 0 < (((G w).sides i).val:ℝ) := Nat.cast_pos.mpr ((G w).sides i).pos
  unfold x at *
  field_simp
  linarith

#print axioms coordinate
#print axioms positions_limit

end YMCS.Marked.InfiniteBox
