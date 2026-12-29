import CrossSparse

/-!
# Exact half-period separations

Start the three cuts with locations one tick beyond the lower rounded
limit in every uncut direction. Then each new reflected pair lands
exactly opposite. A common one-tick translation puts the earlier
one-eighth test into this form.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross.Gram.Board
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Ward Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut


variable {α : Type} {H : Filter α} {w : α → Mesh 1} {L : Period}
variable {n m : ℕ} {X : Samples n} {P : Fin n → Label} {S : Finset (Fin n)}
variable {x : Marks w n} {J : Set Axis} {ρ δ : ℝ} {k : ℤ}

def pole (o : Mesh 1) : Site o.sides := fun j => ↑((o.sides j).val / 4)

def opposite (k : ℤ) (p : Label) (o : Mesh 1) := read k p o (pole o) univ

lemma opposite_same (k : ℤ) (p : Label) {o y : Mesh 1} (a : o.a = y.a) (b : o.sides = y.sides) :
    opposite k p o = opposite k p y := by
  cases o; cases y
  dsimp only at a b
  subst_vars; rfl

lemma opposite_rotate (k : ℤ) (p : Label) (o : Mesh 1) (d : ℕ) :
    opposite k (backLabel p) (resized o d) = opposite k p (resized o d) :=
  turn_full k p (resized o d) (pole (resized o d))

def OppositeTest (k : ℤ) (ρ : ℝ) :=
  Capped (𝓝[>] (0:ℝ)) (opposite k (Cyclic.diag 0) ∘ smallCube ρ) ∧
  Capped (𝓝[>] (0:ℝ)) (opposite k mixed01 ∘ smallCube ρ)

lemma OppositeTest.all (b : OppositeTest k ρ) (p : Label) :
    Capped (𝓝[>] (0:ℝ)) (opposite k p ∘ smallCube ρ) := by
  obtain ⟨l,v,h⟩ := label_cases p
  have e : opposite k p ∘ smallCube ρ = opposite k l ∘ smallCube ρ := by
    funext a
    rcases h with rfl|rfl|rfl <;> simp only [Function.comp_apply,smallCube,opposite_rotate]
  rw [e]
  rcases v with rfl|rfl
  · exact b.1
  exact b.2

lemma opposite_family (t : Tendsto w H (approach thermalNode L))
    (a : OppositeTest k ρ) (p : Label) (g : ∀ᶠ u in H, EqualCounts ρ Set.univ (w u)) :
    Capped H (fun u => opposite k p (w u)) := by
  obtain ⟨C,c⟩ := a.all p
  have v := (spacing_right L).comp t
  refine ⟨C,?_⟩
  filter_upwards [g,v.eventually c,v.eventually seed_spacing] with u b d z
  have e : (w u).sides = (smallCube ρ (w u).a).sides :=
    funext fun i => Subtype.ext (b i (Set.mem_univ _))
  rw [opposite_same k p (y:=smallCube ρ (w u).a) z.symm e]
  exact d

/-- Keep the actual time tick, including the one-tick offset on
axes that have yet to be cut. -/
structure Aligned (ρ : ℝ) (J : Set Axis) (X : Samples n) (x : Marks w n) (u : α) : Prop where
  center : ∀ i a, a ∈ J → foot X x u i a = blocks ρ (w u) + 4
  next : ∀ i a, a ∉ J → x.wind u i a = ⌊X.2 i a⌋ ∧
    (x.loc u i a).val = ⌊Int.fract (X.2 i a) * (((w u).sides a).val:ℝ)⌋₊ + 1

lemma aligned_index (fresh : 2 ∉ J) {u : α} (b : Aligned ρ J X x u) (i : Fin n) :
    x.positions X ρ u i 2 = blocks ρ (w u)+1 := by
  obtain ⟨g,v⟩ := b.next i 2 fresh
  rw [Marks.time_index,Marks.tickShift,Marks.clockIndex,g,v,sub_self,zero_mul,add_zero]
  unfold Match.ticks phaseOf
  omega

lemma aligned_step (fresh : 2 ∉ J) (h : X.1 ∈ sizes) (p : 0 < ρ)
    (e : Fin m ≃ Bool × S) {u : α} (b : Aligned ρ J X x u)
    (t : ∀ i, x.positions X ρ u i 2 ≤ 2*blocks ρ (w u)) :
    Aligned ρ (nextAxes J) (folded X h p e) (foldedMarks x h p e) u := by
  constructor
  · intro i a v
    change foot _ _ _ _ _ = blocks ρ (w u) + 4
    rcases v with c|d
    · rw [(folded_time x h p e u i a c t).2.2,aligned_index fresh b]
    rw [(folded_space x h p e u i a (by intro q; rw [q] at d; contradiction)).2.2.2]
    exact b.center _ _ d
  intro i a v
  have c : cyc a ≠ 2 := fun z => v (Or.inl z)
  obtain ⟨g,y,z,_⟩ := folded_space x h p e u i a c
  have q : (folded X h p e).2 i a = X.2 (e i).2.val (cyc a) := by
    simp only [folded,rotateData,doubled,Function.comp_apply,positionsTwice,if_neg c,projection]
  rw [q,y,z,g]
  exact b.next _ _ (fun r => v (Or.inr r))

def AlignedCap (k : ℤ) (ρ : ℝ) (J : Set Axis) : Prop :=
  ∀ {n : ℕ} {X : Samples n} {P : Fin n → Label}, X ∈ separated n → Pattern J X P →
    ReadyAxes ρ J X → ∀ {α : Type} {H : Filter α} {w : α → Mesh 1} {x : Marks w n},
    x.Approaches H X →
    (∀ᶠ u in H, Locked J X x u ∧ EqualCounts ρ J (w u) ∧ Aligned ρ J X x u) →
    Capped H (fun u => localRead k P (x.obs u))

theorem aligned_cap_step (p : 0 < ρ) (fresh : 2 ∉ J)
    (b : AlignedCap k ρ (nextAxes J)) : AlignedCap k ρ J := by
  intro n X P h d q α H w x t z
  refine cap_family_at h.1 t p (q.split fresh) fun S s => ?_
  let e := (Fintype.equivFin (Bool × S)).symm
  refine norm_of_joined h.1 p P x e ?_
  have g := b (rotate_separated (doubled_clear (shorter_pos h.1 p) (projected h s) e))
    (cut_pattern d s e _) (q.fold h.1 p e) (folded_limit h.1 p e t) (by
      filter_upwards [z,x.time_valid p t] with u l a
      exact ⟨lock_step fresh h.1 p s e u l.1 (fun i => (a i).2),counts_step h.1 p _ l.2.1,
        aligned_step fresh h.1 p e l.2.2 (fun i => (a i).2)⟩)
  obtain ⟨C,c⟩ := g
  refine ⟨C,?_⟩
  filter_upwards [c] with u a
  exact (congrArg norm (rotate_local k (fun i => P (e i).2.val) (joined x x h.1 p e u))).symm.le.trans a


theorem aligned_end (a : OppositeTest k ρ) : AlignedCap k ρ Set.univ := by
  intro n X P h d _ α H w x t b
  by_cases e : n = 0
  · subst n
    exact ⟨1,Eventually.of_forall fun i => by simp only [local_empty,norm_one,le_refl]⟩
  let i : Fin n := ⟨0,Nat.pos_of_ne_zero e⟩
  obtain ⟨C,c⟩ := opposite_family (x.thermal t) a (P i) (b.mono fun _ v => v.2.1)
  refine ⟨max 1 C,?_⟩
  filter_upwards [b,c] with u v z
  have q : pole (w u) = anchor X x i u := by
    funext j
    unfold pole anchor
    congr 1
    rw [v.2.2.center _ _ (Set.mem_univ _), v.2.1 _ (Set.mem_univ _)]
    omega
  rw [opposite,q] at z
  rw [read_exact k h d i u v.1]
  exact (chessboard _ _ _ _ (anchor_room i u v.1).2 _).trans (max_le_max le_rfl z)

theorem aligned_start (p : 0 < ρ) (a : OppositeTest k ρ) : AlignedCap k ρ ∅ := by
  have b : AlignedCap k ρ Set.univ := aligned_end a
  rw [← three_axes] at b
  have c : AlignedCap k ρ (nextAxes (nextAxes ∅)) := aligned_cap_step p
    (by simp only [nextAxes,Set.mem_setOf_eq,Set.mem_empty_iff_false]; decide) b
  have l : AlignedCap k ρ (nextAxes ∅) := aligned_cap_step p
    (by simp only [nextAxes,Set.mem_setOf_eq,Set.mem_empty_iff_false]; decide) c
  intro n X P
  exact aligned_cap_step p (J:=∅) (by simp) l (P:=P) (X:=X)

def plusOne (w : α → Mesh 1) (X : Samples n) : Marks w n :=
  ⟨fun u i j => snap ((w u).sides j) (X.2 i j) + 1,fun _ i j => ⌊X.2 i j⌋⟩

lemma spare_tick (h : L ∈ sizes) (t : Tendsto w H (approach thermalNode L)) (j : Axis) (v : ℝ) :
    ∀ᶠ u in H, ⌊Int.fract v * (((w u).sides j).val:ℝ)⌋₊ + 1 < ((w u).sides j).val := by
  filter_upwards [(reciprocal_limit h t j).eventually
    (gt_mem_nhds (sub_pos.mpr (Int.fract_lt_one v)))] with u z
  have p : 0 < (((w u).sides j).val:ℝ) := Nat.cast_pos.mpr ((w u).sides j).pos
  have g := Nat.floor_le (mul_nonneg (Int.fract_nonneg v) p.le)
  rw [div_lt_iff₀ p] at z
  exact_mod_cast (show (↑⌊Int.fract v * (((w u).sides j).val:ℝ)⌋₊:ℝ) + 1 <
    ((w u).sides j).val by linarith)

lemma plusOne_limit (h : X.1 ∈ sizes) (t : Tendsto w H (approach thermalNode X.1)) :
    (plusOne w X).Approaches H X := by
  have y := tendsto_comap_iff.mp t
  refine tendsto_comap_iff.mpr (y.fst_nhds.prodMk_nhds (y.snd_nhds.prodMk_nhds
    (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_)))
  have z := ((Marks.model w X).sample_at (Marks.model_limit h t) i j).add (reciprocal_limit h t j)
  rw [add_zero] at z
  refine z.congr' ?_
  filter_upwards [spare_tick h t j (X.2 i j)] with u q
  change ((snap ((w u).sides j) (X.2 i j)).val:ℝ) / ((w u).sides j).val + ↑⌊X.2 i j⌋ +
    1 / ((w u).sides j).val =
    (↑(snap ((w u).sides j) (X.2 i j) + 1).val:ℝ) / ((w u).sides j).val + ↑⌊X.2 i j⌋
  rw [snap,ZMod.val_natCast_of_lt (by omega),← Nat.cast_add_one,ZMod.val_natCast_of_lt q]
  push_cast
  ring

lemma plusOne_aligned (ρ : ℝ) (h : X.1 ∈ sizes) (t : Tendsto w H (approach thermalNode X.1)) :
    ∀ᶠ u in H, Aligned ρ ∅ X (plusOne w X) u := by
  have g : ∀ᶠ u in H, ∀ i j, ⌊Int.fract (X.2 i j) * (((w u).sides j).val:ℝ)⌋₊ + 1 <
      ((w u).sides j).val := by
    simp only [eventually_all]
    exact fun i j => spare_tick h t j _
  filter_upwards [g] with u q
  refine ⟨fun _ _ v => False.elim v,fun i j _ => ⟨rfl,?_⟩⟩
  simp only [plusOne,snap,← Nat.cast_add_one,ZMod.val_natCast_of_lt (q i j)]


lemma plusOne_read (k : ℤ) (P : Fin n → Label) (w : α → Mesh 1) (X : Samples n) (u : α) :
    localRead k P ((plusOne w X).obs u) = localRead k P (rounded (w u) X.2) := by
  let v : Site (w u).sides := fun _ => 1
  let F (U : Field (w u).sides) :=
    ∏ i, localQ (w u).a (beta 1 (w u).a) k (P i) ((rounded (w u) X.2).node i) U
  have d : Continuous F := continuous_finsetProd _ fun _ _ =>
    ((Y_continuous ..).sub continuous_const).div_const _
  change _ = expectation (beta 1 (w u).a) k F
  rw [same_expectation (slide_law v) (fun U => density_slide _ U (beta 1 (w u).a) k) _ d]
  apply congrArg (expectation (beta 1 (w u).a) k)
  funext U
  exact prod_congr rfl fun i _ => q_move _ v k (P i) ((rounded (w u) X.2).node i) U

theorem canonical_cap (a : ∃ᶠ ρ in 𝓝[>] (0:ℝ), OppositeTest k ρ)
    (h : X ∈ separated n) (P : Fin n → Label) (t : Tendsto w H (approach thermalNode X.1)) :
    Capped H (fun u => localRead k P (rounded (w u) X.2)) := by
  obtain ⟨ρ,b,p,q⟩ := (a.and_eventually ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from
    self_mem_nhdsWithin).and (ready_small h.1))).exists
  have y := aligned_start p b h (initial_pattern h P) q (plusOne_limit h.1 t)
    ((plusOne_aligned ρ h.1 t).mono fun u v => ⟨initial_lock h _ u,fun _ c => False.elim c,v⟩)
  simpa only [plusOne_read] using y

lemma endpoint_snap (o : Mesh 1) (d : ℕ) (i : Axis) (v : Vertex) :
    snap ((resized o d).sides i) (if v i then 1-(1:ℝ)/8 else 1/8) =
      site (endpoint (resized o d)) v i := by
  let N := ((resized o d).sides i).val
  have e : N = 4*d + 18 := rfl
  have h : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  cases b : v i
  · have g : ⌊(1/8:ℝ) * N⌋₊ = N / 8 := by
      apply (Nat.floor_eq_iff (by positivity)).mpr
      constructor <;> field_simp <;> norm_cast <;> omega
    simp only [site,endpoint,b,Bool.false_eq_true,if_false,snap]
    rw [Int.fract_eq_self.mpr ⟨by norm_num,by norm_num⟩]
    exact congrArg _ g
  have g : ⌊(1-1/8:ℝ) * N⌋₊ = N - (N/8+1) := by
    apply (Nat.floor_eq_iff (mul_nonneg (by norm_num) h.le)).mpr
    constructor
    · rw [show (1-1/8:ℝ) = 7/8 by norm_num]
      field_simp
      norm_cast
      omega
    rw [show (1-1/8:ℝ) = 7/8 by norm_num]
    field_simp
    norm_cast
    omega
  simp only [site,endpoint,b,if_true,snap]
  rw [Int.fract_eq_self.mpr ⟨by norm_num,by norm_num⟩,g,Nat.cast_sub (by omega),
    ZMod.natCast_self,Nat.cast_add,Nat.cast_one]
  abel


lemma endpoint_as_rounded (k : ℤ) (p : Label) (L : Period) (o : Mesh 1) (d : ℕ)
    (e : Fin n ≃ Vertex) :
    test k p (resized o d) = localRead k (fun _ => p)
      (rounded (resized o d) (vertices L e (fun _ => 1/8)).2) := by
  rw [test,full_read _ _ _ _ e]
  apply congrArg (expectation (beta 1 o.a) k)
  funext U
  apply prod_congr rfl
  intro i _
  have z : (rounded (resized o d) (vertices L e (fun _ => 1/8)).2).node i =
      site (endpoint (resized o d)) (e i) := funext fun j => endpoint_snap o d j (e i)
  exact congrArg (fun s : Site (resized o d).sides => localQ o.a (beta 1 o.a) k p s U) z.symm

theorem bounds_of_opposite (a : ∃ᶠ ρ in 𝓝[>] (0:ℝ), OppositeTest k ρ) : Bounds k := by
  apply bounds_of_cubes
  have g (ρ : ℝ) (r : 0 < ρ) (p : Label) :
      Capped (𝓝[>] (0:ℝ)) (test k p ∘ smallCube ρ) := by
    let e := (Fintype.equivFin Vertex).symm
    let L : Period := fun _ => 4*ρ
    have h : L ∈ sizes := fun _ => by unfold L; positivity
    have z := vertices_clear h e (d:=fun _ => 1/8) (fun _ => by norm_num)
    obtain ⟨C,c⟩ := canonical_cap a z (fun _ => p) (cube_limit r)
    refine ⟨C,?_⟩
    filter_upwards [c] with u v
    rw [Function.comp_apply,smallCube,endpoint_as_rounded k p L _ _ e]
    exact v
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with ρ r
  exact ⟨g ρ r _,g ρ r _⟩

lemma pole_limit (h : L ∈ sizes) (v : Tendsto w H (approach thermalNode L)) (i : Axis) :
    Tendsto (fun u => ((pole (w u) i).val:ℝ)/((w u).sides i).val) H (𝓝 (1/4)) := by
  have g := (tendsto_const_nhds (x:=(1:ℝ)/4)).sub (reciprocal_limit h v i)
  rw [sub_zero] at g
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' g tendsto_const_nhds ?_ ?_
  · filter_upwards with u
    have a := ((w u).sides i).pos
    have b : 0 < (((w u).sides i).val:ℝ) := Nat.cast_pos.mpr a
    unfold pole
    rw [ZMod.val_natCast_of_lt (by omega)]
    field_simp
    rw [sub_le_iff_le_add]
    norm_cast
    omega
  filter_upwards with u
  have a := ((w u).sides i).pos
  have b : 0 < (((w u).sides i).val:ℝ) := Nat.cast_pos.mpr a
  unfold pole
  rw [ZMod.val_natCast_of_lt (by omega)]
  field_simp
  norm_cast
  omega

theorem opposite_cap (a : Bounds k) (r : 0 < ρ) (p : Label) :
    Capped (𝓝[>] (0:ℝ)) (opposite k p ∘ smallCube ρ) := by
  have h : (fun _ : Axis => 4*ρ) ∈ sizes := fun _ => by positivity
  exact vertex_cap a h p (d:=fun _ => 1/4) (fun _ => by norm_num)
    (fun u => pole (smallCube ρ u)) (cube_limit r) (pole_limit h (cube_limit r))

theorem opposite_iff_bounds (k : ℤ) :
    (∃ᶠ ρ in 𝓝[>] (0:ℝ), OppositeTest k ρ) ↔ Bounds k := by
  refine ⟨bounds_of_opposite,fun b => Eventually.frequently ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ρ r
  exact ⟨opposite_cap b r _,opposite_cap b r _⟩

/-! ## Returning to the prescribed spacings -/

variable {q : ℕ}

lemma opposite_samples (k : ℤ) (p : Label) (v : 0 < q)
    {C : ℝ} (d : ∀ᶠ a in schedule δ, ‖opposite k p (smallCube (1/q) a)‖ ≤ C) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), let o := smallCube (1/q) a
      ∀ b, ∀ e : b ∈ betaCell o, IsMidpoint δ (regrid o b e) →
        sameHalf o (beta 1 o.a) b → ‖opposite k p (regrid o b e)‖ ≤ C := by
  let L : Period := fun _ => 4*(1/(q:ℝ))
  rw [schedule,eventually_inf_principal] at d
  have h : ∀ᶠ o in approach thermalNode L, (meshFor o.a).a = o.a ∧
      (IsMidpoint δ o → ‖opposite k p (smallCube (1/q) o.a)‖ ≤ C) := by
    filter_upwards [(spacing_right L).eventually seed_spacing,(spacing_right L).eventually d]
      with o z b
    exact ⟨z,fun y => b (mid_spacing y)⟩
  have l := cube_limit (show 0 < 1/(q:ℝ) by positivity)
  filter_upwards [seed_spacing,l.eventually (all_mesh h)] with a z u
  dsimp only
  intro b e m t
  obtain ⟨y,g⟩ := u b e
  rw [opposite_same k p (y:=smallCube (1/q) (4/b)) y.symm (same_cube q a b z e t)]
  exact g m

theorem recover_opposite (a : 0 < δ) (v : 0 < q) (p : Label)
    (d : Capped (schedule δ) (opposite k p ∘ smallCube (1/q))) :
    Capped (𝓝[>] (0:ℝ)) (opposite k p ∘ smallCube (1/q)) := by
  let e := (Fintype.equivFin Vertex).symm
  let L : Period := fun _ => 4*(1/(q:ℝ))
  have h : L ∈ sizes := fun _ => by unfold L; positivity
  let w := smallCube (1/q)
  have y : Tendsto w (𝓝[>] (0:ℝ)) (approach thermalNode L) :=
    cube_limit (by positivity)
  let u := fun x => (⟨w x,fun i => site (pole (w x)) (e i),fun _ _ => 0⟩ :
    Observation 1 (Fintype.card Vertex))
  have t : Tendsto u (𝓝[>] (0:ℝ))
      (approach fieldNode (vertices L e (fun _ => 1/4))) :=
    vertices_limit h e (fun x => pole (w x)) y (pole_limit h y)
  obtain ⟨C,c⟩ := d
  have f := word_cap (k:=k) a (show (vertices L e (fun _ => 1/4)).1 ∈ sizes from h)
    (fun _ => p) t (C:=C) (by
      filter_upwards [opposite_samples (δ:=δ) k p v (C:=C) c] with i z b r m g
      have l := z b r m g
      rw [opposite,full_read k p _ _ e] at l
      exact l)
  obtain ⟨M,m⟩ := f
  refine ⟨M,?_⟩
  filter_upwards [m] with i z
  rw [Function.comp_apply,opposite,full_read k p _ _ e]
  exact z

def OppositeSchedule (k : ℤ) (δ : ℝ) :=
  ∃ᶠ q : ℕ in atTop,
    Capped (schedule δ) (opposite k (Cyclic.diag 0) ∘ smallCube (1/(q:ℝ))) ∧
    Capped (schedule δ) (opposite k mixed01 ∘ smallCube (1/(q:ℝ)))

theorem opposite_schedule_iff (k : ℤ) (p : 0 < δ) : OppositeSchedule k δ ↔ Bounds k := by
  constructor
  · intro a
    have z : Tendsto (fun q : ℕ => (1:ℝ)/(q:ℝ)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,?_⟩
      filter_upwards [eventually_gt_atTop (0:ℕ)] with q b
      exact show (0:ℝ) < 1/q by positivity
    apply bounds_of_opposite
    have g : ∃ᶠ q : ℕ in atTop, OppositeTest k (1/(q:ℝ)) :=
      (a.and_eventually (eventually_gt_atTop 0)).mono fun q b =>
        ⟨recover_opposite p b.2 _ b.1.1,recover_opposite p b.2 _ b.1.2⟩
    exact fun f => g (z.eventually f)
  intro b
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop (0:ℕ)] with q v
  have h : 0 < 1/(q:ℝ) := by positivity
  obtain ⟨C,c⟩ := opposite_cap b h (Cyclic.diag 0)
  obtain ⟨D,d⟩ := opposite_cap b h mixed01
  exact ⟨⟨C,c.filter_mono inf_le_left⟩,⟨D,d.filter_mono inf_le_left⟩⟩


lemma pole_interior (o : Mesh 1) (d : ℕ) : Interior (pole (resized o d)) := by
  intro j
  have h : ((resized o d).sides j).val = 4*d+18 := rfl
  refine ⟨2*d+8,by omega,?_⟩
  unfold pole
  rw [ZMod.val_natCast_of_lt (by omega)]
  omega

/-- Each displacement is exactly half the period in that coordinate. -/
lemma half_period (o : Mesh 1) (d : ℕ) (v : Vertex) (j : Axis) :
    let y := resized o d
    site (pole y) (flip j v) j =
      site (pole y) v j + ↑((y.sides j).val/2) := by
  let y := resized o d
  let n := (y.sides j).val
  have h : n = 4*d+18 := rfl
  have e : (↑(n/4):ZMod n) + ↑(n/4) + 1 = ↑(n/2) := by
    rw [← Nat.cast_add,← Nat.cast_add_one]
    exact congrArg _ (by omega : n/4+n/4+1=n/2)
  have g : (↑(n/2):ZMod n) + ↑(n/2) = 0 := by
    rw [← Nat.cast_add,show n/2+n/2=n by omega,ZMod.natCast_self]
  cases c : v j <;> simp only [site,pole,flip,if_true,c,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false]
  · change -(↑(n/4):ZMod n)-1 = ↑(n/4) + ↑(n/2)
    linear_combination -e - g
  change (↑(n/4):ZMod n) = -↑(n/4)-1 + ↑(n/2)
  linear_combination e

theorem opposite_compactness (k : ℤ) (v : 0 < δ) :
    PhysicalCompact k ↔ OppositeSchedule k.natAbs δ := by
  rw [physical_of_bounds,opposite_schedule_iff _ v]

theorem opposite_construction (k : ℤ) {g R : ℝ} (u : 0 < g) (v : 0 < R)
    {B : Set Period} {D : ∀ n, Set (Locations n)}
    (b : BoxList B) (f : SampleLists D) (z : 0 < δ) :
    FixedTorusLimit g k R ↔ OppositeSchedule k.natAbs δ ∧ ScheduledLimits k.natAbs δ B D := by
  rw [construction_of_bounds k u v b f z,opposite_schedule_iff _ z]

end YMCS.Marked.XJ.Match.Cross.Gram.Board
