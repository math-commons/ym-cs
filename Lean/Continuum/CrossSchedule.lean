import CrossCube

/-!
# Countable cube tests for physical compactness

Interpolate the centered word on each half of a beta cell using the
original midpoint schedule. Reciprocal integer margins keep the cube's
exact side count constant on the relevant half, even at a rounding jump.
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

open MarkFlow
variable {k : ℤ} {n h q : ℕ} {L : Period} {δ : ℝ} {o : Mesh 1}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {X : Samples n}

/-! ## Restrict interpolation to the half cell with unchanged side count -/

lemma restrict_jet {f : ℝ → ℂ} {D K : ℝ} {s t : Set ℝ} (u : t ⊆ s)
    (g : BJet s D h K f) : BJet t D h K f := by
  induction h generalizing f K with
  | zero => exact fun x a => g x (u a)
  | succ h ih =>
    obtain ⟨b,p,d,v⟩ := g
    exact ⟨fun x a => b x (u a),p,fun x a => d x (u a),ih v⟩

def sameHalf (o : Mesh 1) (x y : ℝ) : Prop := (x < 4*scaleCount o ↔ y < 4*scaleCount o)

lemma mid_not_center (δ : ℝ) (o : Mesh 1) (j : ℕ) :
    midBeta δ o j ≠ 4*scaleCount o := by
  intro c
  have v : ((j:ℝ)+1/2) / samplesPerUnit δ o = 2 := by
    unfold midBeta leftEnd at c
    linarith
  rw [div_eq_iff (samples_pos δ o).ne'] at v
  have d : 2*j+1 = 4*samplesPerUnit δ o := by
    exact_mod_cast (show 2*(j:ℝ)+1 = 4*samplesPerUnit δ o by linarith)
  omega

lemma floor_cell (o : Mesh 1) {b : ℝ} (g : b ∈ betaCell o) :
    ⌊b/4⌋₊ = if b < 4*scaleCount o then o.ref.val - 1 else o.ref.val := by
  have pos : 0 ≤ b / 4 := div_nonneg (cell_pos g).le (by norm_num)
  obtain ⟨y,z⟩ := g
  unfold leftEnd scaleCount at y
  unfold rightEnd scaleCount at z
  have d : 1 ≤ o.ref.val := o.ref.pos
  split
  next a =>
    unfold scaleCount at a
    apply (Nat.floor_eq_iff pos).mpr
    rw [Nat.cast_sub d,Nat.cast_one]
    constructor <;> linarith
  next a =>
    unfold scaleCount at a
    apply (Nat.floor_eq_iff pos).mpr
    constructor <;> linarith

lemma same_count (q : ℕ) {b c : ℝ} (g : b ∈ betaCell o) (y : c ∈ betaCell o)
    (u : sameHalf o b c) :
    ⌊(1/(q:ℝ))/(4/b)⌋₊ = ⌊(1/(q:ℝ))/(4/c)⌋₊ := by
  have e (s : ℝ) : (1/(q:ℝ))/(4/s) = s/4/q := by
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,one_mul]
    ring
  have r : ⌊b/4⌋₊ = ⌊c/4⌋₊ := by
    rw [floor_cell o g,floor_cell o y]
    simp only [show b < 4*scaleCount o ↔ c < 4*scaleCount o from u]
  rw [e,e]
  rcases Nat.eq_zero_or_pos q with h|h
  · simp [h]
  have v : 0 < (q:ℝ) := Nat.cast_pos.mpr h
  have d (s : ℝ) (p : 0 < s) (m : ℕ) : m ≤ ⌊s/4/q⌋₊ ↔ m*q ≤ ⌊s/4⌋₊ := by
    rw [Nat.le_floor_iff (by positivity),le_div_iff₀ v,Nat.le_floor_iff (by positivity),Nat.cast_mul]
  apply le_antisymm
  · rw [d c (cell_pos y),← r,← d b (cell_pos g)]
  rw [d b (cell_pos g),r,← d c (cell_pos y)]

lemma half_room (L : Period) (h : ℕ) (p : 0 < δ) :
    ∀ᶠ o in approach thermalNode L, 3^h * meshWidth δ o ≤ 1 := by
  filter_upwards [(ref_infty L).eventually (eventually_ge_atTop ((3:ℝ)^h))] with o y
  have a : 1 ≤ scaleCount o := by linarith [ref_ge o]
  have g := count_positive o
  rw [meshWidth,← mul_div_assoc,mul_one,div_le_one (by positivity)]
  exact (y.trans (le_self_pow₀ a (by decide : 2 ≠ 0))).trans
    (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_rpow a p.le))

lemma half_project {f : ℝ → ℂ} {D K C : ℝ}
    (e : BJet (betaCell o) D h K f) (g : 3^h*meshWidth δ o ≤ 1)
    (d : ∀ b, ∀ a : b ∈ betaCell o, IsMidpoint δ (regrid o b a) →
      sameHalf o (beta 1 o.a) b → ‖f b‖ ≤ C) :
    ‖f (beta 1 o.a)‖ ≤ 2*(sampleA h*C + sampleB h*K*(D*meshWidth δ o)^h) := by
  let m := 4*scaleCount o
  let t := beta 1 o.a
  let l := if t < m then leftEnd o else m
  let r := if t < m then m else rightEnd o
  have b : t ∈ Set.Icc l r ∧ leftEnd o ≤ l ∧ r ≤ rightEnd o ∧
      l+3^h*meshWidth δ o ≤ r := by
    have y : 4*scaleCount o - 2 ≤ t := (cell_in o).1
    have z : t ≤ 4*scaleCount o + 2 := (cell_in o).2
    simp only [Set.mem_Icc,l,r,m,leftEnd,rightEnd]
    split <;> exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith,by linarith⟩
  have a := restrict_jet (Set.Icc_subset_Icc b.2.1 b.2.2.1) e
  have z (P : ℂ →L[ℝ] ℝ) (y : ∀ z, |P z| ≤ ‖z‖) :
      OftenSmall l r (meshWidth δ o) C (P ∘ f) := by
    intro x u v
    obtain ⟨i,w,s⟩ := mid_hit δ o x (b.2.1.trans u) (v.trans b.2.2.1)
    have c : midBeta δ o i ∈ betaCell o := ⟨(mid_inside w).1.le,(mid_inside w).2.le⟩
    refine ⟨_,s,(y _).trans (d _ c ⟨i,w,re_beta c⟩ ?_)⟩
    change t < m ↔ midBeta δ o i < m
    by_cases q : t < m
    · rw [show r = m from if_pos q] at v
      exact iff_of_true q (lt_of_le_of_ne (s.2.trans v) (mid_not_center δ o i))
    rw [show l = m from if_neg q] at u
    exact iff_of_false q (not_lt.mpr (u.trans s.1))
  have estimate (P : ℂ →L[ℝ] ℝ) (y : ∀ z, |P z| ≤ ‖z‖) :=
    a.project y (z P y) (width_pos δ o) b.2.2.2 b.1
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add
    (estimate Complex.reCLM Complex.abs_re_le_norm) (estimate Complex.imCLM Complex.abs_im_le_norm))

theorem half_recovery (p : 0 < δ) {Y : α → ℝ → ℂ}
    (v : Tendsto w H (approach thermalNode L)) (a : ∀ h, SurfaceBound H w n h Y)
    {C : ℝ} (d : ∀ᶠ i in H, ∀ b, ∀ e : b ∈ betaCell (w i), IsMidpoint δ (regrid (w i) b e) →
      sameHalf (w i) (beta 1 (w i).a) b → ‖Y i b‖ ≤ C) :
    Capped H (fun i => Y i (beta 1 (w i).a)) := by
  obtain ⟨h,m⟩ := order_exists n p
  obtain ⟨V,K,_,e⟩ := a h
  refine ⟨2*(sampleA h*C + 1),?_⟩
  filter_upwards [e,v.eventually (half_room L h p),d,
    (net_vanish v K V m).eventually (gt_mem_nhds zero_lt_one)] with i j b t y
  exact (half_project j b t).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl y.le) zero_le_two)

lemma resampled_word (k : ℤ) (P : Fin n → Label) (u : Observation 1 n)
    (b : ℝ) (e : b ∈ betaCell u.grid) :
    wordCurve k P u b = localRead k P (replaceGrid u b e) := by
  rw [curve_read,show (replaceGrid u b e).grid = regrid u.grid b e from rfl,re_beta]
  rfl

theorem word_cap (p : 0 < δ) (h : X.1 ∈ sizes) (P : Fin n → Label)
    {u : α → Observation 1 n} (t : Tendsto u H (approach fieldNode X))
    {C : ℝ} (d : ∀ᶠ i in H, ∀ b, ∀ e : b ∈ betaCell (u i).grid,
      IsMidpoint δ (regrid (u i).grid b e) → sameHalf (u i).grid (beta 1 (u i).grid.a) b →
      ‖localRead k P (replaceGrid (u i) b e)‖ ≤ C) :
    Capped H (fun i => localRead k P (u i)) := by
  have a (j : ℕ) : SurfaceBound H (Observation.grid ∘ u) (3*n) j (wordCurve k P ∘ u) := by
    obtain ⟨V,K,v,y⟩ := word_hot k P h j
    exact ⟨V,K,v,t.eventually y⟩
  have g := half_recovery p ((grid_tends X).comp t) a (C:=C) (by
    filter_upwards [d] with i b x e s z
    exact (congrArg norm (resampled_word k P (u i) x e)).le.trans (b x e s z))
  obtain ⟨M,m⟩ := g
  refine ⟨M,?_⟩
  filter_upwards [m] with i y
  rw [curve_read]
  exact y

/-! ## One side count per scheduled spacing -/

lemma mid_spacing (u : IsMidpoint δ o) :
    ∃ M : ℕ, 2 ≤ M ∧ ∃ j < 4 * midCount δ M, o.a = midSpacing δ M j := by
  obtain ⟨j,v,d⟩ := u
  refine ⟨o.ref.val,o.ref_count,j,v,?_⟩
  change o.a = 4 / midBeta δ o j
  rw [← d,beta,mul_one,div_div_cancel₀ (by norm_num : (4:ℝ) ≠ 0)]

lemma same_cube (q : ℕ) (a b : ℝ) (z : (meshFor a).a = a)
    (e : b ∈ betaCell (smallCube (1/q) a))
    (t : sameHalf (smallCube (1/q) a) (beta 1 (smallCube (1/q) a).a) b) :
    (regrid (smallCube (1/q) a) b e).sides = (smallCube (1/q) (4/b)).sides := by
  have h := same_count q (cell_in _) e t
  have v : 4 / beta 1 (smallCube (1/q) a).a = a := by
    rw [beta,mul_one,div_div_cancel₀ (by norm_num : (4:ℝ) ≠ 0)]
    exact z
  rw [v] at h
  change (fun _ : Axis => sideCount (⌊(1/(q:ℝ))/a⌋₊+1)) =
    fun _ => sideCount (⌊(1/(q:ℝ))/(4/b)⌋₊+1)
  rw [h]

lemma all_samples (k : ℤ) (p : Label) (v : 0 < q)
    {C : ℝ} (d : ∀ᶠ a in schedule δ, ‖test k p (smallCube (1/q) a)‖ ≤ C) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), let o := smallCube (1/q) a
      ∀ b, ∀ e : b ∈ betaCell o, IsMidpoint δ (regrid o b e) →
        sameHalf o (beta 1 o.a) b → ‖test k p (regrid o b e)‖ ≤ C := by
  let L : Period := fun _ => 4*(1/(q:ℝ))
  rw [schedule,eventually_inf_principal] at d
  have h : ∀ᶠ o in approach thermalNode L, (meshFor o.a).a = o.a ∧
      (IsMidpoint δ o → ‖test k p (smallCube (1/q) o.a)‖ ≤ C) := by
    filter_upwards [(spacing_right L).eventually seed_spacing,(spacing_right L).eventually d]
      with o z b
    exact ⟨z,fun y => b (mid_spacing y)⟩
  have l := cube_limit (show 0 < 1/(q:ℝ) by positivity)
  filter_upwards [seed_spacing,l.eventually (all_mesh h)] with a z u
  dsimp only
  intro b e m t
  obtain ⟨y,g⟩ := u b e
  rw [test_same k p (y:=smallCube (1/q) (4/b)) y.symm (same_cube q a b z e t)]
  exact g m

theorem recover_cube (a : 0 < δ) (v : 0 < q) (p : Label)
    (d : Capped (schedule δ) (test k p ∘ smallCube (1/q))) :
    Capped (𝓝[>] (0:ℝ)) (test k p ∘ smallCube (1/q)) := by
  let e := (Fintype.equivFin Vertex).symm
  let L : Period := fun _ => 4*(1/(q:ℝ))
  have h : L ∈ sizes := fun _ => by unfold L; positivity
  let w := smallCube (1/q)
  have y : Tendsto w (𝓝[>] (0:ℝ)) (approach thermalNode L) :=
    cube_limit (by positivity)
  let u := fun x => (⟨w x,fun i => site (endpoint (w x)) (e i),fun _ _ => 0⟩ :
    Observation 1 (Fintype.card Vertex))
  have t : Tendsto u (𝓝[>] (0:ℝ))
      (approach fieldNode (vertices L e (fun _ => 1/8))) :=
    vertices_limit h e (fun x => endpoint (w x)) y (endpoint_limit h y)
  obtain ⟨C,c⟩ := d
  have f := word_cap (k:=k) a (show (vertices L e (fun _ => 1/8)).1 ∈ sizes from h)
    (fun _ => p) t (C:=C) (by
      filter_upwards [all_samples (δ:=δ) k p v (C:=C) c] with i z b r m g
      have l := z b r m g
      rw [test,full_read k p _ _ e] at l
      exact l)
  obtain ⟨M,m⟩ := f
  refine ⟨M,?_⟩
  filter_upwards [m] with i z
  rw [Function.comp_apply,test,full_read k p _ _ e]
  exact z

/-- A countable compactness criterion. For arbitrarily large integers q,
the two scheduled readings must each be bounded as the spacing tends
to zero. The bound may depend on q. -/
def ScheduledCubes (k : ℤ) (δ : ℝ) :=
  ∃ᶠ q : ℕ in atTop,
    Capped (schedule δ) (test k (Cyclic.diag 0) ∘ smallCube (1/(q:ℝ))) ∧
    Capped (schedule δ) (test k mixed01 ∘ smallCube (1/(q:ℝ)))

theorem schedule_iff_bounds (k : ℤ) (p : 0 < δ) : ScheduledCubes k δ ↔ Bounds k := by
  constructor
  · intro a
    have z : Tendsto (fun q : ℕ => (1:ℝ)/(q:ℝ)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,?_⟩
      filter_upwards [eventually_gt_atTop (0:ℕ)] with q b
      exact show (0:ℝ) < 1/q by positivity
    apply bounds_of_cubes
    have g : ∃ᶠ q : ℕ in atTop, CubeTest k (1/(q:ℝ)) :=
      (a.and_eventually (eventually_gt_atTop 0)).mono fun q b =>
        ⟨recover_cube p b.2 _ b.1.1,recover_cube p b.2 _ b.1.2⟩
    exact fun f => g (z.eventually f)
  intro b
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop (0:ℕ)] with q v
  obtain ⟨⟨C,c⟩,⟨D,d⟩⟩ := cubes_of_bounds b (show 0 < 1/(q:ℝ) by positivity)
  exact ⟨⟨C,c.filter_mono inf_le_left⟩,⟨D,d.filter_mono inf_le_left⟩⟩

theorem scheduled_compactness (k : ℤ) (p : 0 < δ) :
    PhysicalCompact k ↔ ScheduledCubes k.natAbs δ := by
  rw [physical_of_bounds,schedule_iff_bounds _ p]

variable {η : ℝ} {B : Set Period} {D : ∀ n, Set (Locations n)} {F : ℝ → Prescription}

theorem scheduled_construction (k : ℤ) {g R : ℝ} (u : 0 < g) (v : 0 < R)
    (b : BoxList B) (f : SampleLists D) (p : 0 < δ) :
    FixedTorusLimit g k R ↔ ScheduledCubes k.natAbs δ ∧ ScheduledLimits k.natAbs δ B D := by
  rw [construction_of_bounds k u v b f p,schedule_iff_bounds _ p]

theorem scheduled_current (k : ℤ) {g R : ℝ} (u : 0 < g) (v : 0 < R)
    (l : k ≠ 0) (b : BoxList B) (f : SampleLists D) (p : 0 < δ)
    (t : 0 < η) (y : 8 < η * n) (m : Jet.Tested η n k.natAbs δ B F) :
    FixedTorusLimit g k R ↔ ScheduledCubes k.natAbs δ ∧ Jet.Settled k.natAbs δ F B D := by
  rw [current_of_bounds k u v l b f p t y m,schedule_iff_bounds _ p]

/-! ## Positivity and an inequality in the original clovers -/

lemma face_count : face.card = 4 := by
  have h := card_union_of_disjoint (disjoint face_front face_front)
  change (join face face).card = face.card + (face.image (flip 2)).card at h
  rw [face_join,card_univ,vertex_count,
    card_image_of_injective _ (flip_inj 2)] at h
  omega

lemma endpoint_interior (o : Mesh 1) (d : ℕ) : Interior (endpoint (resized o d)) := by
  intro j
  have h : ((resized o d).sides j).val = 4*d+18 := rfl
  refine ⟨2*d+8,by omega,?_⟩
  unfold endpoint
  rw [ZMod.val_natCast_of_lt (by omega)]
  omega

lemma test_nonneg (k : ℤ) (p : Label) (o : Mesh 1) (d : ℕ) :
    0 ≤ test k p (resized o d) := by
  let y := resized o d
  obtain ⟨r,e,b⟩ := endpoint_interior o d 2
  have g := (front_early (o:=y) (x:=endpoint y) k p (r:=r) e b face_front).pos (beta_pos y).le k
  have q : parity 2 p ^ 4 = 1 := by unfold parity; split <;> norm_num
  rw [pair_read_eq k p y _ face_front face_front,face_join,prod_const,face_count,q,one_mul] at g
  exact g

lemma test_real (k : ℤ) (p : Label) (o : Mesh 1) (d : ℕ) :
    test k p (resized o d) = (‖test k p (resized o d)‖ : ℂ) := by
  obtain ⟨h,g⟩ := Complex.nonneg_iff.mp (test_nonneg k p o d)
  let z := test k p (resized o d)
  have y : z = (z.re:ℂ) := Complex.ext rfl g.symm
  change z = (‖z‖:ℂ)
  rw [y,Complex.norm_real,Real.norm_of_nonneg h]

/-- The eight factors are clovers at unit beta, centered using the
actual beta, determinant and box of this very test. -/
def bare (k : ℤ) (p : Label) (o : Mesh 1) : ℂ :=
  expectation (beta 1 o.a) k (fun U => ∏ v : Vertex,
    (baseY (site (endpoint o) v) p U - baseMean (beta 1 o.a) k (site (endpoint o) v) p))

lemma bare_factor (o : Mesh 1) (k : ℤ) (p : Label) (x : Site o.sides) (U : Field o.sides) :
    baseY x p U - baseMean (beta 1 o.a) k x p =
      ((o.a:ℂ)^4 / 4) * localQ o.a (beta 1 o.a) k p x U := by
  rw [pull_local o,micro_eq,beta,mul_one,Complex.ofReal_div,Complex.ofReal_ofNat]
  have v : (o.a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr o.pos.ne'
  field_simp

lemma bare_eq (k : ℤ) (p : Label) (o : Mesh 1) :
    bare k p o = ((o.a ^ 32 / 4^8 : ℝ) : ℂ) * test k p o := by
  simp only [bare,bare_factor o k p,prod_mul_distrib,prod_const,card_univ,vertex_count,div_pow,
    ← pow_mul,expect_factor,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat]
  rfl

theorem bare_positive (k : ℤ) (p : Label) (o : Mesh 1) (d : ℕ) :
    bare k p (resized o d) =
      ((o.a^32 / 4^8 * ‖test k p (resized o d)‖ : ℝ) : ℂ) := by
  conv_lhs => rw [bare_eq,test_real]
  rw [Complex.ofReal_mul]
  rfl

/-- Sum the diagonal and mixed readings before making the estimate.
Both terms are nonnegative reals, even with the complex weight. -/
def total (k : ℤ) (o : Mesh 1) :=
  (bare k (Cyclic.diag 0) o + bare k mixed01 o).re

theorem total_eq (k : ℤ) (a ρ : ℝ) (h : (meshFor a).a = a) :
    total k (smallCube ρ a) = a^32 / 4^8 *
      (‖test k (Cyclic.diag 0) (smallCube ρ a)‖ + ‖test k mixed01 (smallCube ρ a)‖) := by
  unfold total smallCube
  rw [bare_positive,bare_positive,Complex.add_re,Complex.ofReal_re,Complex.ofReal_re,h,mul_add]

/-- The physical bound in clovers without the beta or spacing factors.
The constant and the threshold spacing are allowed to depend on q. -/
def CloverBound (k : ℤ) (δ : ℝ) :=
  ∃ᶠ q : ℕ in atTop, ∃ C : ℝ, ∀ᶠ a in schedule δ,
    total k (smallCube (1/(q:ℝ)) a) ≤ C * a^32

theorem clover_iff_cubes (k : ℤ) (δ : ℝ) : CloverBound k δ ↔ ScheduledCubes k δ := by
  have v : ∀ᶠ a in schedule δ, (meshFor a).a = a ∧ 0 < a :=
    (seed_spacing.and (show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin)).filter_mono
      inf_le_left
  have g (ρ : ℝ) (C : ℝ) (a : ℝ) (h : (meshFor a).a = a) (y : 0 < a) :
      total k (smallCube ρ a) ≤ C * a^32 ↔
        ‖test k (Cyclic.diag 0) (smallCube ρ a)‖ + ‖test k mixed01 (smallCube ρ a)‖ ≤ C * 4^8 := by
    rw [total_eq k a ρ h,div_mul_eq_mul_div,div_le_iff₀ (by norm_num : (0:ℝ) < 4^8),
      mul_comm C (a^32),mul_assoc, mul_le_mul_iff_right₀ (pow_pos y 32)]
  constructor
  · intro b
    refine b.mono fun q t => ?_
    obtain ⟨C,c⟩ := t
    have y := (c.and v).mono fun a z => (g _ C a z.2.1 z.2.2).mp z.1
    exact ⟨⟨_,y.mono fun _ z => (le_add_of_nonneg_right (norm_nonneg _)).trans z⟩,
      ⟨_,y.mono fun _ z => (le_add_of_nonneg_left (norm_nonneg _)).trans z⟩⟩
  intro b
  refine b.mono fun q t => ?_
  obtain ⟨⟨C,c⟩,⟨D,d⟩⟩ := t
  refine ⟨(C+D)/4^8,?_⟩
  filter_upwards [v,c,d] with a z l r
  rw [g _ _ a z.1 z.2,div_mul_cancel₀ _ (by norm_num : (4:ℝ)^8 ≠ 0)]
  exact add_le_add l r

theorem clover_compactness (k : ℤ) (p : 0 < δ) :
    PhysicalCompact k ↔ CloverBound k.natAbs δ := by
  rw [scheduled_compactness k p,clover_iff_cubes]

theorem clover_construction (k : ℤ) {g R : ℝ} (u : 0 < g) (v : 0 < R)
    (b : BoxList B) (f : SampleLists D) (p : 0 < δ) :
    FixedTorusLimit g k R ↔ CloverBound k.natAbs δ ∧ ScheduledLimits k.natAbs δ B D := by
  rw [scheduled_construction k u v b f p,clover_iff_cubes]

theorem clover_current (k : ℤ) {g R : ℝ} (u : 0 < g) (v : 0 < R)
    (l : k ≠ 0) (b : BoxList B) (f : SampleLists D) (p : 0 < δ)
    (t : 0 < η) (y : 8 < η * n) (m : Jet.Tested η n k.natAbs δ B F) :
    FixedTorusLimit g k R ↔ CloverBound k.natAbs δ ∧ Jet.Settled k.natAbs δ F B D := by
  rw [scheduled_current k u v l b f p t y m,clover_iff_cubes]

end YMCS.Marked.XJ.Match.Cross.Gram.Board
end
