import JointDiagonal
import MobileBands

/-!
# The two compactness tests occur on exact compatible grids
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}

open GapContinuation
variable {n : ℕ} {X : Samples n} {P : Fin n → Label} {k : ℤ}
variable {l m : ℕ+} {h b F G τ V : ℝ} {D : ℝ → ℂ} {L : Period}
variable {M : Shape} {A : Locations n}

open Cross Cross.Gram Cross.Gram.Board Cross.Gram.Board.Mobile


def seed : Shape := fun _ => 22
lemma seed_big (i : Axis) : 2 ≤ (seed i).val := by change 2 ≤ 22; decide

lemma floor_eighth (m : ℕ) : ⌊(m:ℝ)/8⌋₊ = m/8 := by
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (by omega : m/8*8 ≤ m)
  rw [div_lt_iff₀ (by norm_num)]
  exact_mod_cast (by omega : m < (m/8+1)*8)

lemma vertex_snap (q : ℕ+) (h : q.val % 8 ≠ 0) (b : Bool) :
    snap q (if b then 1-1/8 else 1/8) =
      if b then -(↑(q.val/8) : ZMod q.val) - 1 else ↑(q.val/8) := by
  cases b
  · simp only [Bool.false_eq_true,if_false,snap,Int.fract_eq_self.mpr
      (show (1:ℝ)/8 ∈ Set.Ico 0 1 by constructor <;> norm_num)]
    rw [one_div,inv_mul_eq_div,floor_eighth]
  simp only [if_true,snap,Int.fract_eq_self.mpr
    (show (1:ℝ)-1/8 ∈ Set.Ico 0 1 by constructor <;> norm_num)]
  rw [show ((1:ℝ)-1/8)*q.val = (↑(7*q.val:ℕ):ℝ)/8 by push_cast;ring,floor_eighth]
  apply ZMod.val_injective
  have d := mirror_val (↑(q.val/8) : ZMod q.val)
  rw [ZMod.val_natCast_of_lt (by omega)] at d ⊢
  omega

def corners (e : Fin n ≃ Vertex) : Locations n :=
  fun i a => if e i a then 1-1/8 else 1/8

lemma test_on_grid (o : Odd l.val) (k : ℤ) (p : Label) (e : Fin n ≃ Vertex) (u : ℝ × ℕ) :
    Board.test k p (towerCube l u.2 u.1) =
    gridRead l k (fun _ => p) (corners e) seed_big u := by
  let r := gridMesh l seed_big u
  have a : (towerCube l u.2 u.1).sides = r.sides :=
    funext fun j => Subtype.ext (tower_count o u.2 u.1 j)
  have h (j : Axis) : (r.sides j).val % 8 ≠ 0 := by
    change (22*l.val^u.2) % 8 ≠ 0
    obtain ⟨m,g⟩ := (show Odd (l.val^u.2) from o.pow)
    omega
  have w : (rounded r (corners e)).node = fun i => site (endpoint r) (e i) :=
    funext fun i => funext fun j => vertex_snap _ (h j) (e i j)
  rw [test_same k p (o:=towerCube l u.2 u.1) (y:=r) rfl a,Board.test,full_read k p _ _ e]
  unfold gridRead localRead
  change _ = prodMean (beta 1 r.a) k (fun i => localQ r.a (beta 1 r.a) k p
    ((rounded r (corners e)).node i))
  rw [w]
  rfl

def GridTests (l : ℕ+) (k : ℤ) (P : Fin n → Label) (b : ℝ) :=
  ∀ (M : Shape) (g : ∀ i, 2 ≤ (M i).val), ∀ F : ℝ, 0 < F →
    (∀ i, periods M F i < b) → ∀ A : Locations n,
    (periods M F,A) ∈ separated n → GridValue l k P A g F

def SmallGrids (l : ℕ+) (k : ℤ) :=
  ∀ n : ℕ, 2 ≤ n → ∀ P : Fin n → Label, ∃ b, 0 < b ∧ GridTests l k P b

lemma SmallGrids.tower (o : Odd l.val) (a : SmallGrids l k) (p : Label) :
    ∀ᶠ B : ℝ in atTop, ∃ C : ℝ, ∀ᶠ n in atTop, ∀ F ∈ Set.Icc B (B*l.val),
      ‖Board.test k p (towerCube l n F)‖ ≤ C := by
  let e := (Fintype.equivFin Vertex).symm
  obtain ⟨b,x,y⟩ := a _ (show 2 ≤ Fintype.card Vertex by rw [vertex_count]; decide)
    (fun _ => p)
  filter_upwards [eventually_gt_atTop (88/b),eventually_gt_atTop (0:ℝ)] with B h h₀
  let Z := ℕ × (Set.Icc B (B*l.val) : Set ℝ)
  let f : Z → ℝ := fun i => i.2.val
  let W : Filter Z := comap Prod.fst atTop
  have g : Capped W (fun i => Board.test k p (towerCube l i.1 (f i))) := by
    apply cap_ultra
    intro U u
    have v : Tendsto (fun i : Z => i.1) (U : Filter Z) atTop := tendsto_iff_comap.mpr u
    have m : (Ultrafilter.map f U : Filter ℝ) ≤ 𝓟 (Set.Icc B (B*l.val)) :=
      le_principal_iff.mpr (show ∀ᶠ i in (U : Filter Z), f i ∈ Set.Icc B (B*l.val) from
        Eventually.of_forall fun i => i.2.property)
    obtain ⟨F,z,j⟩ := isCompact_Icc.ultrafilter_le_nhds _ m
    have ft : Tendsto f (U : Filter Z) (𝓝 F) := j
    have pos := h₀.trans_le z.1
    have d (i : Axis) : periods seed F i < b := by
      change 4/F*(22:ℝ) < b
      have c := (div_lt_iff₀ x).mp (h.trans_le z.1)
      field_simp
      linarith
    obtain ⟨c,q⟩ := y seed seed_big F pos d (corners e)
      (vertices_clear (d:=fun _ => 1/8) (periods_pos seed pos) e (fun _ => by norm_num))
    refine ⟨‖c‖+1,?_⟩
    filter_upwards [(q.comp (ft.prodMk v)).norm.eventually (gt_mem_nhds (lt_add_one _))] with i r
    rw [test_on_grid o k p e (f i,i.1)]
    exact r.le
  obtain ⟨C,t⟩ := g
  refine ⟨C,?_⟩
  filter_upwards [eventually_comap.mp t] with n j F v
  exact j (n,⟨F,v⟩) rfl

theorem SmallGrids.control (o : Odd l.val) (h : 1 < l.val) (a : SmallGrids l k) :
    SliceControl k := by
  apply (bounds_iff_control _).mp
  apply (tower_iff k o h).mp
  apply Eventually.frequently
  filter_upwards [a.tower o (Cyclic.diag 0),a.tower o mixed01] with B d e
  obtain ⟨C,c⟩ := d
  obtain ⟨D,f⟩ := e
  refine ⟨max C D,?_⟩
  filter_upwards [c,f] with n z y F b
  exact ⟨le_max_of_le_left (z F b),le_max_of_le_right (y F b)⟩

#print axioms seed_big
#print axioms floor_eighth
#print axioms vertex_snap
#print axioms test_on_grid
#print axioms SmallGrids.tower
#print axioms SmallGrids.control

end YMCS.Marked.XJ.Match.Compatible
