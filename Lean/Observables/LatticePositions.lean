import LatticeThermal

/-!
# Moving integer patterns with a fixed physical limit on an arbitrary mesh family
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
variable {L₀ : Period} {ξ : Locations m} {X : ι → Fin m → Axis → ℕ} {B₀ : ι → Mesh 1}
variable {F : Fin n → Vertex × Fin m} {U : Plan m}

def TracksNat (G : ι → Mesh 1) (φ : Filter ι) (X : ι → Fin m → Axis → ℕ) (ξ : Locations m) :=
  ∀ j k, Stress.tracks (fun i => (G i).a) φ (fun i => X i j k) (ξ j k)

def aligned (G : ι → Mesh 1) (X : ι → Fin m → Axis → ℕ) (F : Fin n → Vertex × Fin m)
    (i : ι) : Observation 1 n :=
  ⟨G i,fun j => Board.site (fun k => (X i (F j).2 k : ℕ)) (F j).1,fun _ _ => 0⟩

lemma fraction_limit (h : Inside ⟨p,ξ⟩ L₀) (v : Tendsto G φ (approach thermalNode L₀))
    (x : TracksNat G φ X ξ) (j : Fin m) (k : Axis) :
    Tendsto (fun i => (((X i j k : ZMod ((G i).sides k).val)).val:ℝ)/((G i).sides k).val)
      φ (𝓝 (ξ j k/L₀ k)) := by
  have y := tendsto_pi_nhds.mp (tendsto_comap_iff.mp v).snd_nhds k
  change Tendsto (fun i => (G i).a * (((G i).sides k).val:ℝ)) _ (𝓝 (L₀ k)) at y
  have a : Tendsto (fun i => (G i).a*(X i j k:ℝ)) φ (𝓝 (ξ j k)) := x j k
  have z := h.1 k
  have c : ξ j k < L₀ k/2 := (h.2.2 j k).2
  refine (a.div y z.ne').congr' ?_
  filter_upwards [a.eventually_lt y (by linarith)] with i t
  have g : X i j k < ((G i).sides k).val := by
    exact_mod_cast (mul_lt_mul_iff_right₀ (G i).pos).mp t
  rw [ZMod.val_natCast_of_lt g]
  exact mul_div_mul_left _ _ (G i).pos.ne'

lemma aligned_limit (h : Inside ⟨p,ξ⟩ L₀) (v : Tendsto G φ (approach thermalNode L₀))
    (x : TracksNat G φ X ξ) (F : Fin n → Vertex × Fin m) :
    Tendsto (aligned G X F) φ (approach fieldNode (stencil ⟨p,ξ⟩ L₀ F)) := by
  have y := tendsto_comap_iff.mp v
  refine tendsto_comap_iff.mpr (y.fst_nhds.prodMk_nhds (y.snd_nhds.prodMk_nhds
    (tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mpr fun i => ?_)))
  let f (w : ι) : Site (G w).sides := fun k => (X w (F j).2 k : ℕ)
  have t := fraction_limit h v x (F j).2 i
  change Tendsto (fun w => ((Board.site (f w) (F j).1 i).val:ℝ) /
    ((G w).sides i).val + ((0:ℤ):ℝ)) _ (𝓝 (posAt ⟨p,ξ⟩ L₀ (F j) i))
  cases c : (F j).1 i
  · simpa only [c,Bool.false_eq_true,if_false,Board.site,Int.cast_zero,add_zero,posAt,f] using t
  have a := tendsto_pi_nhds.mp y.snd_nhds i
  have u := y.fst_nhds.div a (h.1 i).ne'
  rw [zero_div] at u
  have b := ((tendsto_const_nhds (x:=(1:ℝ))).sub t).sub u
  rw [sub_zero] at b
  simp only [c,if_true,Board.site,Int.cast_zero,add_zero,posAt]
  refine b.congr fun w => ?_
  have z := congrArg (Nat.cast : ℕ → ℝ) (mirror_val (f w i))
  push_cast at z
  have d : 0 < (((G w).sides i).val:ℝ) := Nat.cast_pos.mpr ((G w).sides i).pos
  have g := (G w).pos
  change 1 - ((f w i).val:ℝ) / ((G w).sides i).val -
    (G w).a / ((G w).a * ((G w).sides i).val) = _
  field_simp
  linarith

#print axioms fraction_limit
#print axioms aligned_limit

end YMCS.Marked.InfiniteBox.Discrete
