import CrossLocalRate

/-!
# A comparison cube whose side count can follow the refinement

In the three reflection cuts the auxiliary physical radius can move.
Keep the partition estimates on the actual spacings throughout.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross.Gram.Board.Mobile
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Ward Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {j : Axis} {r m n : ℕ}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {ρ σ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label} {x y : Marks w n}

variable {R : α → ℝ}


structure Tracking (H : Filter α) (R : α → ℝ) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  each : ∀ i, 0 < R i
  limit : Tendsto R H (𝓝 ρ)

lemma Tracking.block (d : Tracking H R ρ) (v : Tendsto w H (approach thermalNode L)) :
    Tendsto (fun i => (w i).a * (blocks (R i) (w i) : ℝ)) H (𝓝 ρ) := by
  have e := d.limit.add ((spacing L).comp v)
  rw [add_zero] at e
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le d.limit e (fun i => ?_) (fun i => ?_)
  · rw [mul_comm]
    exact block_inside _ _
  · change _ ≤ R i + (w i).a
    have h := (w i).pos
    have a := (le_div_iff₀ h).mp (Nat.floor_le (div_nonneg (d.each i).le h.le))
    rw [Shell.blocks,Nat.cast_add,Nat.cast_one]
    linarith

def sideArm (h : L ∈ sizes) (v : Tendsto w H (approach thermalNode L)) (i : Axis) :
    Arm w H :=
  ⟨fun u => ((w u).sides i).val,fun u => (w u).counts i,L i,h i,period_at v i⟩

def Tracking.longArm (d : Tracking H R ρ) (v : Tendsto w H (approach thermalNode L)) :
    Arm w H where
  len i := 2 * width (blocks (R i) (w i))
  big i := by unfold width; omega
  size := 4*ρ
  pos := mul_pos (by norm_num) d.pos
  reaches := by
    have a := ((d.block v).const_mul 4).add (((spacing L).comp v).mul_const 18)
    rw [zero_mul,add_zero] at a
    refine a.congr fun i => ?_
    simp only [Function.comp_apply,width,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    ring

def Tracking.shortArm (d : Tracking H R ρ) (v : Tendsto w H (approach thermalNode L)) :
    Arm w H where
  len i := 2 * blocks (R i) (w i)
  big i := by have := blocks_pos (R i) (w i); omega
  size := 2*ρ
  pos := mul_pos (by norm_num) d.pos
  reaches := by
    refine ((d.block v).const_mul 2).congr fun i => ?_
    push_cast
    ring

lemma Tracking.shorter (d : Tracking H R ρ) (h : L ∈ sizes)
    (v : Tendsto w H (approach thermalNode L)) :
    Tendsto (fun i => auxiliary h (d.each i) (w i)) H
      (approach thermalNode (dimensions h d.pos)) :=
  rect_limit (d.longArm v) (sideArm h v 0) (sideArm h v 1) ((spacing L).comp v)

lemma Tracking.pressure (d : Tracking H R ρ) (k : ℤ) (h : L ∈ sizes)
    (v : Tendsto w H (approach thermalNode L)) :
    ∃ P Q : ℝ, 0 ≤ P ∧ 0 ≤ Q ∧ ∀ᶠ i in H,
      Real.exp (penalty (beta 1 (w i).a) k (lengthT (w i)) (2*width (blocks (R i) (w i)))
        (lengthA (w i)) (lengthB (w i))) ≤ P ∧
      Real.exp (2*penalty (beta 1 (w i).a) k (lengthT (w i)) (2*blocks (R i) (w i))
        (lengthA (w i)) (lengthB (w i))) ≤ Q := by
  let S := sideArm h v 2
  let A := sideArm h v 0
  let B := sideArm h v 1
  obtain ⟨x,f⟩ := arm_limit S (d.longArm v) A B ((spacing L).comp v) k
  obtain ⟨y,g⟩ := arm_limit S (d.shortArm v) A B ((spacing L).comp v) k
  refine ⟨Real.exp (x+1),Real.exp (2*(y+1)),(Real.exp_pos _).le,(Real.exp_pos _).le,?_⟩
  filter_upwards [f.eventually (gt_mem_nhds (by linarith : x < x+1)),
    g.eventually (gt_mem_nhds (by linarith : y < y+1))] with i a b
  exact ⟨Real.exp_le_exp.mpr a.le,Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left b.le (by norm_num : (0:ℝ) ≤ 2))⟩

lemma Tracking.fits_limit (d₀ : Tracking H R ρ) (h : IsSplit X ρ) (v : Tendsto w H (approach thermalNode X.1)) :
    ∀ᶠ u in H, YMCS.Marked.XJ.Match.Fits X (R u) (w u) := by
  have l := (d₀.block v).const_mul 2
  have c : Tendsto (fun u => (w u).a * (width (blocks (R u) (w u)):ℝ)) H (𝓝 (2*ρ)) := by
    have z := l.add (((spacing X.1).comp v).mul_const 9)
    rw [zero_mul,add_zero] at z
    exact z.congr fun u => by simp only [Function.comp_apply,width];push_cast;ring
  have b : ∀ᶠ u in H, ∀ t ∈ phases X, 0 < landing (w u) t ∧
      landing (w u) t + width (blocks (R u) (w u)) ≤ lengthT (w u) - 2*blocks (R u) (w u) := by
    rw [eventually_all_finset]
    intro t a
    filter_upwards [(((landing_limit v a).add c).add l).eventually_lt
      (period_at v 2) (by linarith only [h.1 t a])] with u g
    refine ⟨Nat.succ_pos _,Nat.le_sub_of_add_le ?_⟩
    have y : (landing (w u) t:ℝ) + width (blocks (R u) (w u)) + 2*(blocks (R u) (w u):ℝ) ≤
        lengthT (w u) := by
      apply le_of_mul_le_mul_left _ (w u).pos
      unfold lengthT
      linarith only [g]
    exact_mod_cast y
  have d : ∀ᶠ u in H, ∀ t ∈ phases X, ∀ s ∈ phases X, t < s →
      landing (w u) t + width (blocks (R u) (w u)) ≤ landing (w u) s := by
    rw [eventually_all_finset]
    intro t a
    rw [eventually_all_finset]
    intro s j
    by_cases q : t < s
    · filter_upwards [((landing_limit v a).add c).eventually_lt
        (landing_limit v j) (h.2 t a s j q)] with u g _
      have y : (landing (w u) t:ℝ) + width (blocks (R u) (w u)) ≤ landing (w u) s := by
        apply le_of_mul_le_mul_left _ (w u).pos
        linarith only [g]
      exact_mod_cast y
    exact Eventually.of_forall fun _ e => False.elim (q e)
  filter_upwards [b,d] with u g m
  refine ⟨g,fun t a s j e l => ?_⟩
  rcases lt_or_gt_of_ne e with o|o
  · exact m t a s j o
  have z := m s j t a o
  unfold width at *
  omega

open Marks
lemma Tracking.tick_limit (d₀ : Tracking H R ρ) (t : x.Approaches H X) (i : Fin n) :
    Tendsto (fun u => (w u).a * (x.tickShift X (R u) u i:ℝ)) H (𝓝 ρ) := by
  have a := x.thermal t
  have g := ((d₀.block a).add (x.clock_limit t i)).sub
    (YMCS.Marked.XJ.Match.ticks_limit a (show 0 ≤ phaseOf X i from Int.fract_nonneg _))
  rw [add_sub_cancel_right] at g
  exact g.congr fun u => by unfold tickShift; push_cast;ring

lemma Tracking.time_valid (d₀ : Tracking H R ρ) (t : x.Approaches H X) :
    ∀ᶠ u in H, ∀ i, 0 ≤ x.tickShift X (R u) u i ∧
      x.positions X (R u) u i 2 ≤ 2*blocks (R u) (w u) := by
  rw [eventually_all]
  intro i
  have p := d₀.pos
  have a := d₀.tick_limit t i
  filter_upwards [a.eventually (lt_mem_nhds d₀.pos),
    a.eventually_lt ((d₀.block (x.thermal t)).const_mul 2) (by linarith)]
    with u b c
  have v : 0 ≤ (x.tickShift X (R u) u i:ℝ) :=
    nonneg_of_mul_nonneg_right b.le (w u).pos
  have l : (x.tickShift X (R u) u i:ℝ) ≤ 2*(blocks (R u) (w u):ℝ) := by
    apply le_of_mul_le_mul_left _ (w u).pos
    linarith only [c]
  have m : x.tickShift X (R u) u i ≤ 2*(blocks (R u) (w u):ℤ) := by exact_mod_cast l
  rw [time_index]
  exact ⟨by exact_mod_cast v,by omega⟩

lemma Tracking.early_limit (d₀ : Tracking H R ρ) (t : x.Approaches H X) (i : Fin n) :
    Tendsto (fun u => (w u).a * ((x.frontNode X (R u) u i 2).val:ℝ)) H (𝓝 ρ) := by
  have a := (d₀.tick_limit t i).add (((spacing X.1).comp (x.thermal t)).mul_const 3)
  rw [zero_mul,add_zero] at a
  refine a.congr' ?_
  filter_upwards [d₀.time_valid t] with u e
  simp only [frontNode,aux_time _ _ _ (e i).2,time_index,Nat.cast_add,Nat.cast_ofNat,
    Function.comp_apply]
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (e i).1]
  ring

lemma Tracking.late_limit (d₀ : Tracking H R ρ) (h : X.1 ∈ sizes) (t : x.Approaches H X) (i : Fin n) :
    Tendsto (fun u => (w u).a * ((reflectSite (x.frontNode X (R u) u i) 2).val:ℝ)) H (𝓝 (3*ρ)) := by
  have a := (period_at (d₀.shorter h (x.thermal t)) 2).sub
    ((d₀.early_limit t i).add ((spacing X.1).comp (x.thermal t)))
  rw [shorter_time,show 4*ρ-(ρ+0)=3*ρ by ring] at a
  refine a.congr fun u => ?_
  have e := congrArg (Nat.cast : ℕ → ℝ) (reflected_val (x.frontNode X (R u) u i))
  push_cast at e
  change (w u).a * ((shortShape (R u) (w u) 2).val:ℝ) - (_ + (w u).a) = _
  rw [← e]
  ring

lemma Tracking.twin_limit (d₀ : Tracking H R ρ) (h : X.1 ∈ sizes) (t : x.Approaches H X) (c : Bool)
    (i : Fin n) (j : Axis) :
    Tendsto (fun u => (((x.twinMark X (R u) c u i j).val:ℝ) / (shortShape (R u) (w u) j).val +
      x.shortWind u i j)) H (𝓝 (facePhase X c i j)) := by
  by_cases z : j = 2
  · subst j
    have a := period_at (d₀.shorter h (x.thermal t)) 2
    rw [shorter_time] at a
    have p := d₀.pos
    have b : 4*ρ ≠ 0 := by positivity
    cases c
    · have q := (d₀.early_limit t i).div a b
      rw [show ρ/(4*ρ) = 1/4 by field_simp] at q
      refine q.congr fun u => ?_
      simp only [twinMark,shortWind,if_true,Bool.false_eq_true,if_false,Int.cast_zero,add_zero]
      exact mul_div_mul_left _ _ (w u).pos.ne'
    have q := (d₀.late_limit h t i).div a b
    rw [show 3*ρ/(4*ρ) = 3/4 by field_simp] at q
    refine q.congr fun u => ?_
    simp only [twinMark,shortWind,if_true,Int.cast_zero,add_zero]
    exact mul_div_mul_left _ _ (w u).pos.ne'
  unfold facePhase
  rw [if_neg z]
  refine (x.sample_at t i j).congr fun u => ?_
  cases c <;> simp only [twinMark,frontNode,positions,if_true,Bool.false_eq_true,if_false,
    reflected_space _ z,aux_space _ _ _ _ z,shortWind,if_neg z,full_width _ _ z]

theorem Tracking.joined_limit (d₀ : Tracking H R ρ) (h : X.1 ∈ sizes) (e : Fin m ≃ Bool × S)
    (a : x.Approaches H X) (b : y.Approaches H X) :
    Tendsto (fun u => joined x y h (d₀.each u) e u) H
      (approach fieldNode (doubled (dimensions h d₀.pos) (projection X S) e)) := by
  have z := tendsto_comap_iff.mp (d₀.shorter h (x.thermal a))
  refine tendsto_comap_iff.mpr (z.fst_nhds.prodMk_nhds (z.snd_nhds.prodMk_nhds
    (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_)))
  have t : (chooseMarks x y (e i).1).Approaches H X := by
    unfold chooseMarks;split <;> assumption
  exact d₀.twin_limit h t _ (e i).2.val j

#print axioms Tracking.block
#print axioms Tracking.shorter
#print axioms Tracking.pressure
#print axioms Tracking.fits_limit
#print axioms Tracking.tick_limit
#print axioms Tracking.time_valid
#print axioms Tracking.early_limit
#print axioms Tracking.late_limit
#print axioms Tracking.twin_limit
#print axioms Tracking.joined_limit

end YMCS.Marked.XJ.Match.Cross.Gram.Board.Mobile
