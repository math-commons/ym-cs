import CrossShear

/-!
# Decay of mixed clovers on separated configurations

A reflected singleton is small in an odd direction. Move pairs of
singletons apart in such a direction to obtain the same conclusion for
every orientation. Then induct on the largest time-slice cardinality.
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
variable {n m d : ℕ} {X : Samples n} {S : Finset (Fin n)}
variable {x : Marks w n} {ρ σ : ℝ} {k : ℤ} {j : Axis} {p : Label}


lemma inside_panel (r : 0 < ρ) (t : x.Approaches H X) (i : Fin n) :
    ∀ᶠ u in H, LinkRP.margin (2*blocks ρ (w u)+8) (blocks (ρ/2) (w u))
      (x.frontNode X ρ u i) := by
  have a := x.early_limit r t i
  have b := block_limit (half_pos r) (x.thermal t)
  have c := (block_limit r (x.thermal t)).const_mul 2
  filter_upwards [b.eventually_lt a (by linarith),(a.add b).eventually_lt c (by linarith)]
    with u e f
  have d := le_of_mul_le_mul_left e.le (w u).pos
  have y : ((x.frontNode X ρ u i 2).val:ℝ) + blocks (ρ/2) (w u) ≤ 2*(blocks ρ (w u):ℝ) := by
    apply le_of_mul_le_mul_left _ (w u).pos
    linarith only [f]
  have l : (x.frontNode X ρ u i 2).val + blocks (ρ/2) (w u) ≤ 2*blocks ρ (w u) := by
    exact_mod_cast y
  exact ⟨by exact_mod_cast d,by omega⟩

lemma single_signal (k : ℤ) (h : X.1 ∈ sizes) (r : 0 < ρ)
    (y : parity 2 p = -1) (x : Marks w n) (i : Fin n) (u : α) :
    (fun U => (((w u).a^3:ℝ):ℂ) * sliceValue k h r (fun _ => p) {i} x false u U) =
      reading (beta 1 (w u).a) (x.frontNode X ρ u i) (ySignal _ p y) := by
  rw [y_read]
  funext U
  simp only [sliceValue,Match.piece,prod_singleton,Marks.twinMark,Bool.false_eq_true,if_false,
    localQ,off_diag _ _ _ _ (shear_of_odd y),sub_zero,Complex.ofReal_pow]
  change ((w u).a:ℂ)^3 * (_ / ((w u).a:ℂ)^3) = _
  exact mul_div_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (w u).pos.ne'))

lemma single_square (k : ℤ) (h : X.1 ∈ sizes) (r : 0 < ρ)
    (y : parity 2 p = -1) (t : x.Approaches H X) (i : Fin n) :
    ∀ᶠ u in H, (rawGram k h r p {i} x u).re = normRP (beta 1 (w u).a) k
      (reading (beta 1 (w u).a) (x.frontNode X ρ u i) (ySignal _ p y))^2 := by
  filter_upwards [slice_early k h r (fun _ => p) {i} t] with u z
  erw [← single_signal k h r y x i,normRP_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,← pow_mul,z.square (beta_pos (w u)).le k,rawGram,Complex.re_ofReal_mul,card_singleton]
  rfl

theorem odd_decay (k : ℤ) (h : X.1 ∈ sizes) (r : 0 < ρ)
    (y : parity 2 p = -1) (t : x.Approaches H X) (i : Fin n) :
    Tendsto (fun u => (rawGram k h r p {i} x u).re) H (𝓝 0) := by
  obtain ⟨K,_,b⟩ := linear_amplitude k (shorter_pos h r) (half_pos r)
  have d := ((spacing X.1).comp (x.thermal t)).const_mul K
  rw [mul_zero] at d
  refine squeeze_zero' ?_ ?_ d
  · filter_upwards [single_square k h r y t i] with u a
    exact a.symm ▸ sq_nonneg _
  filter_upwards [(shorter h r (x.thermal t)).eventually b,inside_panel r t i,
    single_square k h r y t i] with u e a z
  rw [z]
  have m : (shortShape ρ (w u) 2).val = Plane.gap (2*blocks ρ (w u)+7) 0 := paired_panel ..
  exact e _ _ m (block_inside (w u) (ρ/2)) _ a _


def ThinRead (k : ℤ) (d : ℕ) (j : Axis) (p : Label) : Prop :=
  ∀ {n : ℕ} {X : Samples n}, 0 < n → Thin X d j → X ∈ separated n →
    ∀ {α : Type} {H : Filter α} {w : α → Mesh 1} {x : Marks w n}, x.Approaches H X →
    Tendsto (fun u => rawWord k p (x.obs u)) H (𝓝 0)

lemma ThinRead.cycle (v : ThinRead k d j (backLabel p)) : ThinRead k d (cyc j) p := by
  intro n X a f h α H w x t
  have u : (turned x).Approaches H (rotateData X) := (rotate_limit X).comp t
  refine (v a f (rotate_separated h) u).congr fun i => ?_
  exact congrArg (fun z => (((w i).a^(3*n):ℝ):ℂ)*z) (rotate_local k (fun _ => p) (x.obs i))

lemma odd_thin (k : ℤ) (y : parity 2 p = -1) : ThinRead k 1 2 p := by
  intro n X a f h α H w x t
  refine raw_vanish a h.1 (shear_of_odd y) t ?_
  intro ρ r S b s
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (le_antisymm (f S s) (card_pos.mpr b))
  exact odd_decay k h.1 r y t i

lemma odd_along (k : ℤ) (y : parity j p = -1) : ThinRead k 1 j p := by
  fin_cases j
  · apply ThinRead.cycle (j:=2)
    apply odd_thin
    rw [parity_cycle]
    exact y
  · apply ThinRead.cycle (j:=0)
    apply ThinRead.cycle (j:=2)
    apply odd_thin
    rw [parity_cycle,parity_cycle]
    exact y
  exact odd_thin k y

lemma shifted_single (g : j ≠ 2) (e : Fin m ≃ Bool × S)
    {r : Bool → ℝ} (s : Scatter (fun i => X.2 i j) (r false) (r true))
    (b : S.card ≤ 1) (L : Period) : Thin (shifted X j r e L) 1 j := by
  intro U f
  simp only [shifted,Marks.facePhase,if_neg g,addSide,if_true] at f
  have same (i : Fin m) (a : i ∈ U) (l : Fin m) (c : l ∈ U) : (e i).1 = (e l).1 := by
    have w := f i a l c
    cases y : (e i).1 <;> cases z : (e l).1 <;> try rfl
    · rw [y,z] at w; exact False.elim (s _ _ w)
    rw [y,z] at w; exact False.elim (s _ _ w.symm)
  apply Finset.card_le_one.mpr
  intro i a l c
  exact e.injective (Prod.ext (same i a l c) (Subtype.ext
    (Finset.card_le_one.mp b _ (e i).2.property _ (e l).2.property)))

lemma pad_single (k : ℤ) (h : X ∈ separated n) (r : 0 < ρ)
    (z : ShearLabel p) (t : x.Approaches H X) (s : Slice X S)
    (u : S.Nonempty) (b : S.card ≤ 1) :
    Tendsto (fun i => (rawGram k h.1 r p S x i).re) H (𝓝 0) := by
  obtain ⟨j,g,y⟩ := shear_direction z
  let e := (Fintype.equivFin (Bool × S)).symm
  have a : 0 < Fintype.card (Bool × S) := by
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe]
    exact Nat.mul_pos (by decide) (card_pos.mpr u)
  refine pad_zero h.1 (half_pos r) (half_lt_self r) z e g t ?_
  intro R q f
  exact odd_along k y a (shifted_single g e f b _)
    (shifted_clear h s j R g e (shorter_pos h.1 (half_pos r)))
    (duo_limit h.1 (half_pos r) j q e t t)


lemma pad_many (h : X ∈ separated n) (r : 0 < ρ)
    (z : ShearLabel p) (t : x.Approaches H X) (s : Slice X S)
    (u : 1 < S.card) (b : S.card ≤ d+1) (v : ∀ j, ThinRead k d j p) :
    Tendsto (fun i => (rawGram k h.1 r p S x i).re) H (𝓝 0) := by
  obtain ⟨j,g,c⟩ := separates h s u
  let e := (Fintype.equivFin (Bool × S)).symm
  have a : 0 < Fintype.card (Bool × S) := by
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe]
    exact Nat.mul_pos (by decide) (by omega)
  refine pad_zero h.1 (half_pos r) (half_lt_self r) z e g t ?_
  intro R q f
  exact v j a (shifted_thin g c e f b _)
    (shifted_clear h s j R g e (shorter_pos h.1 (half_pos r)))
    (duo_limit h.1 (half_pos r) j q e t t)

theorem thin_decay (k : ℤ) (d : ℕ) : ∀ (j : Axis) (p : Label),
    ShearLabel p → ThinRead k d j p := by
  induction d with
  | zero =>
    intro j p _ n X a f
    have b := f {⟨0,a⟩} (by simp)
    simp at b
  | succ d ih =>
    have v (p : Label) (z : ShearLabel p) : ThinRead k (d+1) 2 p := by
      intro n X a f h α H w x t
      refine raw_vanish a h.1 z t ?_
      intro ρ r S u s
      rcases le_or_gt S.card 1 with b | b
      · exact pad_single k h r z t s u b
      exact pad_many h r z t s b (f S s) (fun j => ih j p z)
    intro j p z
    fin_cases j
    · exact ThinRead.cycle (j:=2) (v _ z.turn)
    · exact ThinRead.cycle (j:=0) (ThinRead.cycle (j:=2) (v _ z.turn.turn))
    exact v p z

/-- Every nonempty separated moment of one mixed component tends to zero
in lattice units. The marks and the aspect ratios can move with the mesh. -/
theorem shear_decay (k : ℤ) (z : ShearLabel p) (a : 0 < n) (h : X ∈ separated n)
    (t : x.Approaches H X) : Tendsto (fun u => rawWord k p (x.obs u)) H (𝓝 0) := by
  have f : Thin X n 2 := fun U _ => by simpa only [Fintype.card_fin] using card_le_univ U
  exact thin_decay k n 2 p z a f h t


theorem vertex_decay (k : ℤ) (h : L ∈ sizes) (b : ShearLabel p) {d : Axis → ℝ}
    (q : ∀ i, 0 < d i ∧ d i < 1/2)
    (z : ∀ u, Site (w u).sides) (v : Tendsto w H (approach thermalNode L))
    (l : ∀ i, Tendsto (fun u => ((z u i).val:ℝ)/((w u).sides i).val) H (𝓝 (d i))) :
    Tendsto (fun u => (w u).a^24 * ‖read k p (w u) (z u) univ‖) H (𝓝 0) := by
  let e := (Fintype.equivFin Vertex).symm
  let x : Marks w (Fintype.card Vertex) := ⟨fun u i => site (z u) (e i),fun _ _ _ => 0⟩
  have t : x.Approaches H (vertices L e d) := vertices_limit h e z v l
  have m := (shear_decay k b (by rw [vertex_count]; decide) (vertices_clear h e q) t).norm
  rw [norm_zero] at m
  refine m.congr fun u => ?_
  rw [rawWord,norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg (x.obs u).grid.pos.le _),
    show 3*Fintype.card Vertex = 24 by rw [vertex_count],full_read k p (w u) (z u) e]
  rfl

theorem opposite_decay (k : ℤ) (b : ShearLabel p) (r : 0 < ρ) :
    Tendsto (fun a => a^24 * ‖opposite k p (smallCube ρ a)‖) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h : (fun _ : Axis => 4*ρ) ∈ sizes := fun _ => by positivity
  refine (vertex_decay k h b (d:=fun _ => 1/4) (fun _ => by norm_num)
    (fun u => pole (smallCube ρ u)) (cube_limit r) (pole_limit h (cube_limit r))).congr' ?_
  filter_upwards [seed_spacing] with a e
  rw [show (smallCube ρ a).a = a from e]
  rfl

theorem test_decay (k : ℤ) (b : ShearLabel p) (r : 0 < ρ) :
    Tendsto (fun a => a^24 * ‖test k p (smallCube ρ a)‖) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h : (fun _ : Axis => 4*ρ) ∈ sizes := fun _ => by positivity
  refine (vertex_decay k h b (d:=fun _ => 1/8) (fun _ => by norm_num)
    (fun u => endpoint (smallCube ρ u)) (cube_limit r) (endpoint_limit h (cube_limit r))).congr' ?_
  filter_upwards [seed_spacing] with a e
  rw [show (smallCube ρ a).a = a from e]
  rfl

lemma pos_real_norm {v : ℂ} (b : 0 ≤ v) : ‖v‖ = v.re := by
  obtain ⟨h,g⟩ := Complex.nonneg_iff.mp b
  have y : v = (v.re:ℂ) := Complex.ext rfl g.symm
  conv_lhs => rw [y,Complex.norm_real,Real.norm_of_nonneg h]

lemma little_eight (a z v C : ℝ) (h : 0 < a)
    (l : z ≤ C * (a^32 / 4^8 * v)) : z / a^8 ≤ (C/4^8)*(a^24*v) := by
  rw [div_le_iff₀ (by positivity : 0 < a^8)]
  exact l.trans_eq (by ring)

/-- For every fixed positive margin the mixed two-copy integral is
little-o of the eighth power, even before restricting the spacings. -/
theorem twin_decay (k : ℤ) (b : ShearLabel p) (r : 0 < ρ) :
    Tendsto (fun a => let o := smallCube ρ a
      ‖twinIntegral k p o‖ / (‖Z o.sides (beta 1 o.a) k‖^2 * a^8)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have t := (opposite_decay k b r).const_mul (256/4^8)
  rw [mul_zero] at t
  refine squeeze_zero' ?_ ?_ t
  · filter_upwards with a
    positivity
  filter_upwards [seed_spacing,self_mem_nhdsWithin] with a e s
  let o := smallCube ρ a
  have h : Interior (pole o) := pole_interior _ _
  have u := (twin_comparison k p o _ h).2
  rw [show o.a = a from e] at u
  have d := norm_ne_zero_iff.mpr (partition_ne (beta_pos o).le k o.sides)
  dsimp only
  rw [twin_normalize,norm_mul,norm_pow,mul_div_mul_left _ _ (pow_ne_zero 2 d),
    pos_real_norm (twin_positive k p o _ h)]
  exact little_eight _ _ _ _ s u

theorem five_decay (k : ℤ) (b : ShearLabel p) (r : 0 < ρ) :
    Tendsto (fun a => let o := smallCube ρ a
      ‖numerator k p o‖ / (‖Z o.sides (beta 1 o.a) k‖^5 * a^8)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have t := (test_decay k b r).const_mul (16/4^8)
  rw [mul_zero] at t
  refine squeeze_zero' ?_ ?_ t
  · filter_upwards with a
    positivity
  filter_upwards [seed_spacing,self_mem_nhdsWithin] with a e s
  let o := smallCube ρ a
  have h : Interior (endpoint o) := endpoint_interior _ _
  have u := (copies_comparison k p (meshFor a) (⌊ρ/a⌋₊+1)).2
  rw [bare_positive,Complex.ofReal_re,e] at u
  have d := norm_ne_zero_iff.mpr (partition_ne (beta_pos o).le k o.sides)
  dsimp only
  rw [numerator_eq,norm_mul,norm_pow,mul_div_mul_left _ _ (pow_ne_zero 5 d),
    pos_real_norm (copies_nonneg k p o h)]
  exact little_eight _ _ _ _ s u

end YMCS.Marked.XJ.Match.Cross.Gram.Board
