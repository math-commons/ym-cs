import CrossMotion

/-!
# Compactness tests on quarter-period rectangles

One cut bounds a centered reading by reflected norms on time slices,
including their subproducts. Changing which direction is time twice
reduces the remaining slices to at most four corners with one label.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross.Gram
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

/-! ## One cut: a bound for a reading from bounds on its slices -/

/-- A local bound in the full observation space, allowing both the mesh
and the placement of each point to move. -/
def ReadCap (k : ℤ) (X : Samples n) (P : Fin n → Label) :=
  Capped (approach fieldNode X) (localRead k P)

/-- The bound for a specified set of marks, before any continuity estimate. -/
def SliceCap (k : ℤ) (h : X.1 ∈ sizes) (P : Fin n → Label) (S : Finset (Fin n)) :=
  ∀ {ρ : ℝ} (p : 0 < ρ) {α : Type} {H : Filter α} {w : α → Mesh 1} {x : Marks w n},
    x.Approaches H X →
    ∃ M : ℝ, ∀ᶠ u in H, normRP (beta 1 (w u).a) k (sliceValue k h p P S x false u) ≤ M

def NormCap (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < ρ) (P : Fin n → Label)
    (S : Finset (Fin n)) (x : Marks w n) (H : Filter α) :=
  ∃ M : ℝ, ∀ᶠ u in H, normRP (beta 1 (w u).a) k (sliceValue k h p P S x false u) ≤ M

lemma cap_borrowed (h : X.1 ∈ sizes) (p : 0 < ρ) (s : IsSplit X ρ)
    (u : (phases X).Nonempty) (S : Finset (Fin n)) (t : x.Approaches H X)
    (d : ∀ T, Slice X T → NormCap k h p P T x H) :
    Capped H (borrowed k ρ P S x) := by
  let A := clusterPort k X ρ P S x
  have b (j : ℝ) : ∃ M : ℝ, ∀ᶠ i in H, Legal ρ (w i) j (A j i) ∧
      legNorm k ρ (w i) (A j i) ≤ M := by
    obtain ⟨M,m⟩ := d _ (by_time X S j)
    refine ⟨M,?_⟩
    filter_upwards [port_valid k h p P S t j,m] with i g r
    refine ⟨g,?_⟩
    unfold legNorm A
    rw [port_on_short k h p]
    exact r
  choose M m using b
  have e : ∀ᶠ i in H, ∀ j ∈ phases X, Legal ρ (w i) j (A j i) ∧
      legNorm k ρ (w i) (A j i) ≤ M j := by
    rw [eventually_all_finset]
    exact fun j _ => m j
  obtain ⟨B,C,f,g,v⟩ := group_control k h p s u
  refine ⟨Real.sqrt ((∏ j ∈ phases X, M j^2 * B)*C),?_⟩
  filter_upwards [e,(x.thermal t).eventually v,long_eq k h p P S t] with i a c l
  rw [← l]
  apply Real.le_sqrt_of_sq_le
  refine (c (fun j => A j i) (fun j q => (a j q).1)).trans (mul_le_mul_of_nonneg_right ?_ g)
  exact prod_le_prod (fun _ _ => mul_nonneg (sq_nonneg _) f)
    (fun j q => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) (a j q).2 2) f)

lemma cap_product {f g : α → ℂ} (a : Capped H f) (b : Capped H g) :
    Capped H (fun u => f u * g u) := by
  obtain ⟨M,m⟩ := a
  obtain ⟨N,q⟩ := b
  refine ⟨M*N,?_⟩
  filter_upwards [m,q] with u z v
  rw [norm_mul]
  exact mul_le_mul z v (norm_nonneg _) ((norm_nonneg _).trans z)

theorem cap_family_at (h : X.1 ∈ sizes) (t : x.Approaches H X)
    (p : 0 < ρ) (s : IsSplit X ρ)
    (d : ∀ S, Slice X S → NormCap k h p P S x H) :
    Capped H (fun i => localRead k P (x.obs i)) := by
  by_cases e : n = 0
  · subst n
    exact ⟨1,Eventually.of_forall fun i => by simp only [local_empty,norm_one,le_refl]⟩
  have u : (phases X).Nonempty := ⟨_,contains_phase X ⟨0,Nat.pos_of_ne_zero e⟩⟩
  have b (T : Finset (Fin n)) := cap_borrowed h p s u T t d
  have r (i : Fin n) : Capped H (fun j => renormShift k ρ P i (w j)) := by
    obtain ⟨M,m⟩ := b {i}
    refine ⟨M,?_⟩
    filter_upwards [m] with j z
    rw [← mean_correction _ _ _ _ _ (x.loc j i),norm_neg]
    simpa only [borrowed,basedWord,moment,prod_singleton] using z
  let F := fun (T : Finset (Fin n)) j =>
    (∏ i ∈ univ \ T, renormShift k ρ P i (w j)) * borrowed k ρ P T x j
  have f (T : Finset (Fin n)) : Capped H (F T) :=
    cap_product (Capped.prod (univ \ T) r) (b T)
  have z : (fun j => localRead k P (x.obs j)) = fun j => ∑ T ∈ (univ : Finset (Fin n)).powerset, F T j :=
    funext fun j => exact_recenter k ρ P x j
  rw [z]
  exact Capped.sum _ f

theorem cap_family (h : X.1 ∈ sizes) (t : x.Approaches H X)
    (d : ∀ {ρ : ℝ} (p : 0 < ρ) (S : Finset (Fin n)), Slice X S → NormCap k h p P S x H) :
    Capped H (fun i => localRead k P (x.obs i)) := by
  obtain ⟨ρ,p,s⟩ := choose_split h
  exact cap_family_at h t p s (d p)

theorem cap_from_slices (h : X.1 ∈ sizes) (d : ∀ S, Slice X S → SliceCap k h P S) :
    ReadCap k X P := by
  let H := approach (fieldNode (R:=1)) X
  let w : Observation 1 n → Mesh 1 := Observation.grid
  let x : Marks w n := ⟨fun v => v.node,fun v => v.turns⟩
  have t : x.Approaches H X := tendsto_id
  obtain ⟨C,c⟩ := cap_family (k:=k) (P:=P) h t (fun p S s => d S s p t)
  exact ⟨C,c⟩

lemma norm_of_joined (h : X.1 ∈ sizes) (p : 0 < ρ) (P : Fin n → Label)
    (x : Marks w n) (e : Fin m ≃ Bool × S)
    (v : Capped H (fun u => localRead k (fun i => P (e i).2.val) (joined x x h p e u))) :
    NormCap k h p P S x H := by
  obtain ⟨C,c⟩ := v
  let b := ∏ i ∈ S, parity 2 (P i)
  refine ⟨Real.sqrt (‖b‖*C),?_⟩
  filter_upwards [c] with u a
  apply Real.sqrt_le_sqrt
  change (gram k h p P S x x u).re ≤ _
  rw [gram_formula,← cross_eq k h p P x x e]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left a (norm_nonneg _)

lemma cap_from_double (h : X.1 ∈ sizes) (P : Fin n → Label) (e : Fin m ≃ Bool × S)
    (v : ∀ {ρ : ℝ} (p : 0 < ρ),
      ReadCap k (doubled (dimensions h p) (projection X S) e) (fun i => P (e i).2.val)) :
    SliceCap k h P S := by
  intro ρ p α H w x t
  refine norm_of_joined h p P x e ?_
  obtain ⟨C,c⟩ := v p
  exact ⟨C,(joined_limit h p e t t).eventually c⟩

lemma cap_from_turn (X : Samples n) (P : Fin n → Label)
    (a : ReadCap k (rotateData X) (backLabel ∘ P)) : ReadCap k X P := by
  obtain ⟨C,c⟩ := a
  refine ⟨C,?_⟩
  filter_upwards [(rotate_limit X).eventually c] with u b
  rwa [rotate_local] at b

/-! ## Coordinates and labels retained by a cut -/

def Quarter (t : ℝ) : Prop := t = 1/4 ∨ t = 3/4

/-- On axes already cut, marks lie on the two quarter faces. After
forgetting those axes, the remaining coordinates still determine the label. -/
def Pattern (J : Set Axis) (X : Samples n) (P : Fin n → Label) : Prop :=
  (∀ i a, a ∈ J → Quarter (X.2 i a)) ∧
  ∀ i l, (∀ a, a ∉ J → Int.fract (X.2 i a) = Int.fract (X.2 l a)) → P i = P l

def nextAxes (J : Set Axis) : Set Axis := {a | cyc a = 2 ∨ cyc a ∈ J}

lemma initial_pattern (h : X ∈ separated n) (P : Fin n → Label) : Pattern ∅ X P := by
  refine ⟨fun _ _ v => False.elim v,fun i l d => congrArg P ?_⟩
  by_contra z
  obtain ⟨a,q⟩ := h.2 i l z
  obtain ⟨b,f⟩ := Int.fract_eq_fract.mp (d a (by simp))
  exact q b f

lemma cut_pattern {J : Set Axis} (v : Pattern J X P) (s : Slice X S)
    (e : Fin m ≃ Bool × S) (L : Period) :
    Pattern (nextAxes J) (rotateData (doubled L (projection X S) e))
      (backLabel ∘ fun i => P (e i).2.val) := by
  constructor
  · intro i a g
    simp only [rotateData,doubled,positionsTwice,Function.comp_apply,projection]
    split
    · split <;> simp [Quarter]
    next d => exact v.1 _ _ (Or.resolve_left g d)
  intro i l q
  apply congrArg backLabel
  apply v.2
  intro a z
  by_cases c : a = 2
  · subst a
    exact s _ (e i).2.property _ (e l).2.property
  obtain ⟨d,rfl⟩ := cyc.surjective a
  have b := q d (fun f => Or.elim f c z)
  simpa only [rotateData,doubled,positionsTwice,Function.comp_apply,projection,if_neg c] using b

def PatternCap (k : ℤ) (J : Set Axis) : Prop :=
  ∀ {n : ℕ} {X : Samples n} {P : Fin n → Label}, X ∈ separated n →
    Pattern J X P → ReadCap k X P

theorem cut_back {J : Set Axis} (b : PatternCap k (nextAxes J)) : PatternCap k J := by
  intro n X P h v
  refine cap_from_slices h.1 fun S s => ?_
  let e := (Fintype.equivFin (Bool × S)).symm
  intro ρ p α H w x t
  refine cap_from_double h.1 P e (fun q => cap_from_turn _ _ ?_) p t
  exact b (rotate_separated (doubled_clear (shorter_pos h.1 q) (projected h s) e))
    (cut_pattern v s e _)

/-! ## Two cuts leave at most four distinct spatial positions -/

def FourSites (X : Samples n) (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, Quarter (X.2 i 0) ∧ Quarter (X.2 i 1)

lemma Quarter.eq_of_test {x y : ℝ} (a : Quarter x) (b : Quarter y)
    (e : decide (x = 1/4) = decide (y = 1/4)) : x = y := by
  have d : x = 1/4 ↔ y = 1/4 := by
    constructor
    · exact fun h => of_decide_eq_true (e.symm.trans (decide_eq_true h))
    exact fun h => of_decide_eq_true (e.trans (decide_eq_true h))
  rcases a with h|h
  · exact h.trans (d.mp h).symm
  rcases b with u|u
  · exact (d.mpr u).trans u.symm
  exact h.trans u.symm

lemma four_sites_card (h : X ∈ separated n) (s : Slice X S) (v : FourSites X S) :
    S.card ≤ 4 := by
  let f := fun i : S =>
    (decide (X.2 i.val 0 = 1/4),decide (X.2 i.val 1 = 1/4))
  have g : Function.Injective f := by
    intro i l e
    by_contra z
    obtain ⟨a,c,d⟩ := projected h s i l z
    have u := v _ i.property
    have t := v _ l.property
    have y : X.2 i.val a = X.2 l.val a := by
      fin_cases a
      · exact u.1.eq_of_test t.1 (congrArg Prod.fst e)
      · exact u.2.eq_of_test t.2 (congrArg Prod.snd e)
      exact False.elim (c rfl)
    exact d 0 (by simp [projection,y])
  simpa using Fintype.card_le_of_injective f g

/-- At most four marks, one label, and only the corners of a half-period
rectangle in the limiting spatial coordinates. The actual placements can move. -/
def CornerBounds (k : ℤ) : Prop :=
  ∀ {n : ℕ} {X : Samples n} (h : X ∈ separated n) (P : Fin n → Label)
    {S : Finset (Fin n)}, Slice X S → FourSites X S → S.card ≤ 4 →
      (∀ i ∈ S, ∀ l ∈ S, P i = P l) → SliceCap k h.1 P S

theorem after_two (a : CornerBounds k) : PatternCap k (nextAxes (nextAxes ∅)) := by
  intro n X P h v
  refine cap_from_slices h.1 fun S s => ?_
  have b : FourSites X S :=
    fun i _ => ⟨v.1 i 0 (by right; left; rfl),v.1 i 1 (by left; rfl)⟩
  have d : ∀ i ∈ S, ∀ l ∈ S, P i = P l := by
    intro i u l t
    refine v.2 i l fun a z => ?_
    fin_cases a
    · exact False.elim (z (Or.inr (Or.inl rfl)))
    · exact False.elim (z (Or.inl rfl))
    exact s i u l t
  intro ρ p α H w x t
  exact a h P s b (four_sites_card h s b) d p t

theorem corner_read (a : CornerBounds k) (h : X ∈ separated n) (P : Fin n → Label) :
    ReadCap k X P := by
  have b : PatternCap k (nextAxes ∅) := cut_back (after_two a)
  exact cut_back b h (initial_pattern h P)

theorem bounds_of_corners (a : CornerBounds k) : Bounds k := by
  intro n X h ρ p P S s α H w x t
  let e := (Fintype.equivFin (Bool × S)).symm
  exact cap_from_double h.1 P e (fun q =>
    corner_read a (doubled_clear (shorter_pos h.1 q) (projected h s) e) _) p t

theorem corners_iff_bounds (k : ℤ) : CornerBounds k ↔ Bounds k := by
  refine ⟨bounds_of_corners,?_⟩
  intro a n X h P S s _ _ _ ρ p α H w x t
  exact a h p P s t

/-! ## A formulation using just centered correlations of orders two through eight -/

/-- Duplicated patterns on opposite faces. The label is the same in every
slot. Only even orders two, four, six and eight occur. -/
def BoxTests (k : ℤ) : Prop :=
  ∀ {m : ℕ} {ι : Type} [Fintype ι] (e : Fin m ≃ Bool × ι)
    (A : ι → Axis → ℝ), SpatiallyDistinct A → (∀ i, Quarter (A i 0) ∧ Quarter (A i 1)) →
    1 ≤ Fintype.card ι → Fintype.card ι ≤ 4 →
    ∀ L ∈ sizes, ∀ p : Label, ReadCap k (doubled L A e) (fun _ => p)

lemma corners_of_box_tests (a : BoxTests k) : CornerBounds k := by
  intro n X h P S s g b f ρ p α H w x t
  rcases S.eq_empty_or_nonempty with rfl|⟨i,v⟩
  · refine ⟨1,Eventually.of_forall fun u => ?_⟩
    simp only [sliceValue,piece,prod_empty,normRP,innerRP,map_one,mul_one,
      normalized (beta_pos (w u)).le,Complex.one_re,Real.sqrt_one,le_refl]
  let e := (Fintype.equivFin (Bool × S)).symm
  refine cap_from_double h.1 P e (fun q => ?_) p t
  have eq : (fun l => P (e l).2.val) = fun _ => P i :=
    funext fun l => f _ (e l).2.property i v
  rw [eq]
  exact a e _ (projected h s) (fun l => g _ l.property)
    (by simpa using card_pos.mpr (show S.Nonempty from ⟨i,v⟩))
    (by simpa using b) _ (shorter_pos h.1 q) _

theorem box_tests_iff (k : ℤ) : BoxTests k ↔ CornerBounds k := by
  refine ⟨corners_of_box_tests,?_⟩
  intro a m ι _ e A s _ _ _ L h p
  exact corner_read a (doubled_clear h s e) _

theorem corner_compactness (k : ℤ) : PhysicalCompact k ↔ CornerBounds k.natAbs := by
  rw [physical_of_bounds,corners_iff_bounds]

variable {δ η : ℝ} {B : Set Period} {D : ∀ n, Set (Locations n)} {F : ℝ → Prescription}

theorem corner_construction (k : ℤ) {g R : ℝ} (u : 0 < g) (v : 0 < R)
    (b : BoxList B) (f : SampleLists D) (p : 0 < δ) :
    FixedTorusLimit g k R ↔ CornerBounds k.natAbs ∧ ScheduledLimits k.natAbs δ B D := by
  rw [construction_of_bounds k u v b f p,corners_iff_bounds]

theorem box_construction (k : ℤ) {g R : ℝ} (u : 0 < g) (v : 0 < R)
    (b : BoxList B) (f : SampleLists D) (p : 0 < δ) :
    FixedTorusLimit g k R ↔ BoxTests k.natAbs ∧ ScheduledLimits k.natAbs δ B D := by
  rw [corner_construction k u v b f p,box_tests_iff]

theorem corner_current (k : ℤ) {g R : ℝ} (u : 0 < g) (v : 0 < R)
    (h : k ≠ 0) (b : BoxList B) (f : SampleLists D) (p : 0 < δ)
    (t : 0 < η) (y : 8 < η * r) (m : Jet.Tested η r k.natAbs δ B F) :
    FixedTorusLimit g k R ↔ CornerBounds k.natAbs ∧ Jet.Settled k.natAbs δ F B D := by
  rw [current_of_bounds k u v h b f p t y m,corners_iff_bounds]

end YMCS.Marked.XJ.Match.Cross.Gram
end

/-!
# Reflection estimates on a finite rectangular box

The eight vertices are obtained from one interior point by independent
link reflections. The chessboard estimate uses the full complex weight
and the box's own mean throughout.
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

variable {N : Shape} {o : Mesh 1} {k : ℤ} {j : Axis} {r n : ℕ}

abbrev Vertex := Axis → Bool

def site (x : Site N) (v : Vertex) : Site N :=
  fun j => if v j then -x j - 1 else x j

/-- All eight sites are inside their respective half boxes with room
for their clover tiles. Each axis admits a link reflection. -/
def Interior (x : Site N) :=
  ∀ j, ∃ r : ℕ, (N j).val = r+1+r+1 ∧ 2 ≤ (x j).val ∧ (x j).val+2 < r

def flip (j : Axis) (v : Vertex) : Vertex :=
  fun a => if a = j then !(v a) else v a

@[simp] lemma flip_self (j : Axis) (v : Vertex) : flip j (flip j v) = v := by
  funext a
  by_cases c : a = j <;> simp [flip,c]

lemma flip_inj (j : Axis) : Function.Injective (flip j) :=
  Function.LeftInverse.injective (flip_self j)

lemma flip_comm (i j : Axis) (v : Vertex) : flip i (flip j v) = flip j (flip i v) := by
  funext a
  simp only [flip]
  split_ifs <;> rfl

lemma site_flip (x : Site N) (v : Vertex) :
    site x (flip 2 v) = reflectSite (site x v) := by
  funext a
  by_cases b : a = 2
  · subst a
    rw [time_read]
    cases c : v 2 <;> simp [site,flip,c]
  simp only [reflected_space _ b,site,flip,if_neg b]

variable {T R S : Finset Vertex} {x : Site o.sides}

def insertions (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides)
    (T : Finset Vertex) (U : Field o.sides) :=
  ∏ v ∈ T, localQ o.a (beta 1 o.a) k p (site x v) U

def read (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides) (T : Finset Vertex) :=
  expectation (beta 1 o.a) k (insertions k p o x T)

lemma read_enum (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides)
    (e : Fin n ≃ T) (z : Fin n → Axis → ℤ) :
    read k p o x T = localRead k (fun _ => p) ⟨o,fun i => site x (e i).val,z⟩ := by
  apply congrArg (expectation (beta 1 o.a) k)
  funext U
  let F := fun v => localQ o.a (beta 1 o.a) k p (site x v) U
  exact (prod_attach T F).symm.trans (Equiv.prod_comp e (fun v => F v.val)).symm

def Front (T : Finset Vertex) := ∀ v ∈ T, v 2 = false

lemma front_early (k : ℤ) (p : Label) (e : Cut o.sides r)
    (b : LinkRP.margin r 2 x) (h : Front T) : Early e (insertions k p o x T) := by
  have g (v : Vertex) (a : v ∈ T) : Early e (localQ o.a (beta 1 o.a) k p (site x v)) := by
    have d : LinkRP.margin r 2 (site x v) := by
      simpa only [LinkRP.margin,site,h v a,Bool.false_eq_true,if_false] using b
    have f := early_center (beta 1 o.a) k
      ((LeafTest.curvature o.a (beta 1 o.a) p).supported e d)
    change Early e ((LeafTest.curvature o.a (beta 1 o.a) p).centered _ _ _) at f
    rw [LeafTest.curvature_eq] at f
    exact f
  exact ⟨continuous_finsetProd _ (fun v a => (g v a).1),
    fun U => prod_congr rfl fun v a => (g v a).2 U⟩

def join (T R : Finset Vertex) := T ∪ R.image (flip 2)

lemma disjoint (t : Front T) (s : Front R) : Disjoint T (R.image (flip 2)) := by
  rw [Finset.disjoint_left]
  intro v a b
  obtain ⟨w,c,rfl⟩ := mem_image.mp b
  simpa [flip,s w c] using t _ a

lemma pair_read_eq (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides) (t : Front T) (s : Front R) :
    innerRP (beta 1 o.a) k (insertions k p o x T) (insertions k p o x R) =
      (∏ _v ∈ R, parity 2 p) * read k p o x (join T R) := by
  unfold innerRP read insertions join
  simp only [map_prod,local_mirror,prod_mul_distrib,prod_union (disjoint t s),
    prod_image (flip_inj 2).injOn,site_flip,
    mul_left_comm _ (∏ _v ∈ R, parity 2 p),expect_factor]

lemma pair_read (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides) (t : Front T) (s : Front R) :
    ‖innerRP (beta 1 o.a) k (insertions k p o x T) (insertions k p o x R)‖ =
      ‖read k p o x (join T R)‖ := by
  have g : ‖parity 2 p‖ = 1 := by unfold parity; split <;> simp
  rw [pair_read_eq k p o x t s,norm_mul,norm_prod]
  simp [g]

lemma square_read (k : ℤ) (p : Label) (e : Cut o.sides r)
    (b : LinkRP.margin r 2 x) (t : Front T) :
    normRP (beta 1 o.a) k (insertions k p o x T) ^ 2 ≤ ‖read k p o x (join T T)‖ := by
  rw [(front_early k p e b t).square (beta_pos o).le k,← pair_read k p o x t t]
  exact Complex.re_le_norm _

theorem front_cs (k : ℤ) (p : Label) (e : Cut o.sides r)
    (b : LinkRP.margin r 2 x) (t : Front T) (s : Front R) :
    ‖read k p o x (join T R)‖^2 ≤ ‖read k p o x (join T T)‖ * ‖read k p o x (join R R)‖ := by
  rw [← pair_read k p o x t s]
  have a := rp_schwarz (beta_pos o).le k (front_early k p e b t) (front_early k p e b s)
  refine (pow_le_pow_left₀ (norm_nonneg _) a 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul (square_read k p e b t) (square_read k p e b s) (sq_nonneg _) (norm_nonneg _)

/-! ## Copying a face, in any orientation -/

def copyFace (j : Axis) (b : Bool) (T : Finset Vertex) :=
  univ.filter fun v : Vertex => (if v j = b then v else flip j v) ∈ T

@[simp] lemma copy_mem {v : Vertex} {b : Bool} :
    v ∈ copyFace j b T ↔ (if v j = b then v else flip j v) ∈ T := by
  simp [copyFace]

lemma flip_mem (v : Vertex) : v ∈ T.image (flip j) ↔ flip j v ∈ T := by
  constructor
  · intro a
    obtain ⟨w,c,rfl⟩ := mem_image.mp a
    rwa [flip_self]
  exact fun h => mem_image.mpr ⟨_,h,flip_self _ _⟩

def frontPart (b : Bool) (T : Finset Vertex) :=
  (copyFace 2 b T).filter fun v => v 2 = false

lemma part_front (b : Bool) (T : Finset Vertex) : Front (frontPart b T) :=
  fun _ h => (mem_filter.mp h).2

lemma join_parts (T : Finset Vertex) (a b : Bool) (v : Vertex) :
    v ∈ join (frontPart a T) (frontPart b T) ↔
      v ∈ copyFace 2 (if v 2 then b else a) T := by
  simp only [join,mem_union,flip_mem,frontPart,mem_filter,copy_mem,flip_self]
  have d : flip 2 v 2 = !(v 2) := if_pos rfl
  cases u : v 2 <;> cases a <;> cases b <;> simp [d,u]

def FaceCS (j : Axis) : Prop :=
  ∀ (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides), Interior x → ∀ T : Finset Vertex,
    ‖read k p o x T‖^2 ≤ ‖read k p o x (copyFace j false T)‖ * ‖read k p o x (copyFace j true T)‖

theorem time_cs : FaceCS 2 := by
  intro k p o x h T
  obtain ⟨r,z,b⟩ := h 2
  have d := front_cs (o:=o) (x:=x) k p (r:=r) z b (part_front false T) (part_front true T)
  have same (a : Bool) : join (frontPart a T) (frontPart a T) = copyFace 2 a T := by
    ext v; rw [join_parts,ite_self]
  have all : join (frontPart false T) (frontPart true T) = T := by
    ext v; rw [join_parts,copy_mem]; cases v 2 <;> simp
  rwa [all,same,same] at d

def turn (v : Vertex) : Vertex := v ∘ cyc

lemma turn_inj : Function.Injective turn := fun _ _ e =>
  funext fun a => by obtain ⟨j,rfl⟩ := cyc.surjective a; exact congrFun e j

lemma turn_flip (j : Axis) (v : Vertex) : turn (flip (cyc j) v) = flip j (turn v) := by
  funext a
  simp [turn,flip]

lemma turn_mem (u : Vertex) : turn u ∈ T.image turn ↔ u ∈ T := by
  constructor
  · intro a
    obtain ⟨v,t,b⟩ := mem_image.mp a
    rwa [← turn_inj b]
  exact fun a => mem_image_of_mem turn a

lemma turn_copy (j : Axis) (b : Bool) (T : Finset Vertex) :
    (copyFace (cyc j) b T).image turn = copyFace j b (T.image turn) := by
  ext v
  obtain ⟨u,rfl⟩ := (Finite.injective_iff_surjective.mp turn_inj) v
  rw [turn_mem,copy_mem,copy_mem,← turn_flip]
  change _ ↔ (if u (cyc j) = b then turn u else turn (flip (cyc j) u)) ∈ T.image turn
  rw [← apply_ite turn,turn_mem]

lemma turn_read (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides) (T : Finset Vertex) :
    read k (backLabel p) (rotateGrid o) (rotateNode x) (T.image turn) = read k p o x T := by
  let e := (Fintype.equivFin T).symm
  let z : Fin (Fintype.card T) → Axis → ℤ := fun _ _ => 0
  let y : Observation 1 (Fintype.card T) := ⟨o,fun i => site x (e i).val,z⟩
  rw [read_enum k p o x e z,← rotate_local k (fun _ => p) y]
  apply congrArg (expectation (beta 1 o.a) k)
  funext U
  rw [insertions,prod_image turn_inj.injOn]
  let F := fun v => localQ o.a (beta 1 o.a) k (backLabel p) (rotateNode (site x v)) U
  exact (prod_attach T F).symm.trans (Equiv.prod_comp e (fun v => F v.val)).symm

lemma FaceCS.cycle (h : FaceCS j) : FaceCS (cyc j) := by
  intro k p o x b T
  have g := h k (backLabel p) (rotateGrid o) (rotateNode x) (fun a => b (cyc a)) (T.image turn)
  rwa [← turn_copy,← turn_copy,turn_read,turn_read,turn_read] at g

theorem face_cs (j : Axis) : FaceCS j := by
  fin_cases j
  · exact time_cs.cycle
  · exact time_cs.cycle.cycle
  exact time_cs

def ClosedOn (j : Axis) (T : Finset Vertex) := ∀ v ∈ T, flip j v ∈ T

lemma closed_copy (j : Axis) (b : Bool) (T : Finset Vertex) : ClosedOn j (copyFace j b T) := by
  intro v t
  rw [copy_mem] at t ⊢
  have d : flip j v j = !(v j) := if_pos rfl
  rw [flip_self,d]
  cases h : v j <;> cases b <;> simpa [h] using t

lemma keep_closed {i : Axis} (h : ClosedOn i T) (j : Axis) (b : Bool) :
    ClosedOn i (copyFace j b T) := by
  by_cases d : j = i
  · subst j; exact closed_copy i b T
  intro v t
  rw [copy_mem] at t ⊢
  have a : flip i v j = v j := if_neg d
  rw [a,flip_comm j i,← apply_ite (flip i)]
  exact h _ t

lemma closed_all (t : T.Nonempty) (c : ∀ j, ClosedOn j T) : T = univ := by
  obtain ⟨v,h⟩ := t
  refine eq_univ_of_forall fun w => ?_
  let paste (J : Finset Axis) : Vertex := fun a => if a ∈ J then w a else v a
  have g (J : Finset Axis) : paste J ∈ T := by
    induction J using Finset.induction_on with
    | empty => simpa [paste] using h
    | @insert i J b ih =>
      by_cases d : w i = v i
      · have e : paste (insert i J) = paste J := by
          funext a; by_cases f : a = i <;> simp [paste,f,d]
        rwa [e]
      have e : paste (insert i J) = flip i (paste J) := by
        funext a
        by_cases f : a = i
        · subst a
          cases h : w i <;> cases k : v i <;> simp_all [paste,flip]
        simp [flip,paste,f]
      rw [e]; exact c i _ ih
  simpa [paste] using g univ

lemma vertex_count : Fintype.card Vertex = 8 := by
  simp [Vertex,Axis]

lemma copied_card (j : Axis) (T : Finset Vertex) :
    (copyFace j false T).card + (copyFace j true T).card = T.card + T.card := by
  let E : Vertex ≃ Vertex := ⟨flip j,flip j,flip_self j,flip_self j⟩
  let f (S : Finset Vertex) (v : Vertex) := if v ∈ S then 1 else 0
  have a (S : Finset Vertex) : S.card = ∑ v, f S v := by simp [f]
  rw [a,a,a T]
  conv_rhs => rhs; rw [← Equiv.sum_comp E (f T)]
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  change _ = f T v + f T (flip j v)
  cases h : v j <;> simp [f,copy_mem,h,add_comm]

/-- Sharp reflection estimate. Each occupied vertex contributes an
eighth of the power of the full correlation. This includes zero. -/
theorem chessboard_pow (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides) (h : Interior x)
    (T : Finset Vertex) : ‖read k p o x T‖^8 ≤ ‖read k p o x univ‖^T.card := by
  let B := ‖read k p o x univ‖
  have z : 0 ≤ B := norm_nonneg _
  have g (J : Finset Axis) : ∀ T : Finset Vertex, (∀ j, j ∉ J → ClosedOn j T) →
      ‖read k p o x T‖^8 ≤ B^T.card := by
    induction J using Finset.induction_on with
    | empty =>
      intro R c
      rcases R.eq_empty_or_nonempty with rfl|t
      · rw [read,show insertions k p o x ∅ = fun _ => 1 from
          funext fun _ => prod_empty,normalized (beta_pos o).le,norm_one,one_pow,card_empty,pow_zero]
      rw [closed_all t (fun j => c j (notMem_empty _)),card_univ,vertex_count]
    | @insert i J _ ih =>
      intro R c
      have bound (b : Bool) : ‖read k p o x (copyFace i b R)‖^8 ≤ B^(copyFace i b R).card := by
        apply ih
        intro j d
        by_cases v : j = i
        · subst j; exact closed_copy i b R
        exact keep_closed (c j (by simp [d,v])) i b
      apply le_of_sq_le_sq _ (pow_nonneg z _)
      rw [← pow_mul, Nat.mul_comm 8 2, pow_mul,sq (B^_),← pow_add,← copied_card i R,pow_add]
      have y := pow_le_pow_left₀ (sq_nonneg _) (face_cs i k p o x h R) 8
      rw [mul_pow] at y
      exact y.trans (mul_le_mul (bound false) (bound true) (by positivity) (pow_nonneg z _))
  exact g univ T (fun _ a => False.elim (a (mem_univ _)))

theorem chessboard (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides) (h : Interior x)
    (T : Finset Vertex) : ‖read k p o x T‖ ≤ max 1 ‖read k p o x univ‖ := by
  have z : T.card ≤ 8 := by simpa only [vertex_count] using T.card_le_univ
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (le_max_of_le_left zero_le_one) (by decide : 8 ≠ 0)).mp
  exact (chessboard_pow k p o x h T).trans
    ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) z))

end YMCS.Marked.XJ.Match.Cross.Gram.Board
end

/-!
# The exact eight-point orbit

Three changes of time direction retain the reflected lattice coordinates.
The final pattern is a subset of an orbit of one site. The finite box
inequality bounds that subset by the full orbit, with one common label.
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
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {j : Axis} {r m n : ℕ}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {ρ σ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label} {x y : Marks w n}

/-! ## Keep the exact reflection coordinates at each cut -/

def nearIndex (size value : ℕ) (t : ℝ) :=
  if t = 1/4 then value else size - (value+1)

def foot (X : Samples n) (x : Marks w n) (u : α) (i : Fin n) (a : Axis) :=
  nearIndex ((w u).sides a).val (x.loc u i a).val (X.2 i a)

def Coincide (J : Set Axis) (X : Samples n) (i l : Fin n) :=
  ∀ a, a ∉ J → Int.fract (X.2 i a) = Int.fract (X.2 l a)

/-- If two marks coincide in the remaining limiting coordinates, they
came from one mark. On a cut axis their near-face indices agree exactly.
On uncut axes the original mesh locations and windings relative to the chosen lifts still agree. -/
structure Locked (J : Set Axis) (X : Samples n) (x : Marks w n) (u : α) : Prop where
  room : ∀ i a, a ∈ J → x.wind u i a = 0 ∧
    ∃ d : ℕ, ((w u).sides a).val = 4*d+18 ∧ 2 ≤ foot X x u i a ∧ foot X x u i a+2 < 2*d+8
  fixed : ∀ i l, Coincide J X i l → ∀ a, a ∈ J → foot X x u i a = foot X x u l a
  free : ∀ i l, Coincide J X i l → ∀ a, a ∉ J →
    (x.loc u i a).val = (x.loc u l a).val ∧
    x.wind u i a - ⌊X.2 i a⌋ = x.wind u l a - ⌊X.2 l a⌋

lemma initial_lock (h : X ∈ separated n) (x : Marks w n) (u : α) : Locked ∅ X x u := by
  refine ⟨fun _ _ z => False.elim z,fun _ _ _ _ z => False.elim z,?_⟩
  intro i l q a _
  have b : i = l := by
    by_contra z
    obtain ⟨j,c⟩ := h.2 i l z
    obtain ⟨v,t⟩ := Int.fract_eq_fract.mp (q j (by simp))
    exact c v t
  subst l; exact ⟨rfl,rfl⟩

variable {J : Set Axis}

def folded (X : Samples n) (h : X.1 ∈ sizes) (p : 0 < ρ) (e : Fin m ≃ Bool × S) :=
  rotateData (doubled (dimensions h p) (projection X S) e)

def foldedMarks (x : Marks w n) (h : X.1 ∈ sizes) (p : 0 < ρ)
    (e : Fin m ≃ Bool × S) : Marks (fun u => rotateGrid (auxiliary h p (w u))) m where
  loc u := (rotateObs (joined x x h p e u)).node
  wind u := (rotateObs (joined x x h p e u)).turns

lemma folded_limit (h : X.1 ∈ sizes) (p : 0 < ρ) (e : Fin m ≃ Bool × S)
    (t : x.Approaches H X) :
    (foldedMarks x h p e).Approaches H (folded X h p e) :=
  (rotate_limit _).comp (joined_limit h p e t t)

lemma same_parent (h : X.1 ∈ sizes) (p : 0 < ρ) (s : Slice X S)
    (e : Fin m ≃ Bool × S) {i l : Fin m}
    (b : Coincide (nextAxes J) (folded X h p e) i l) :
    Coincide J X (e i).2.val (e l).2.val := by
  intro a v
  by_cases c : a = 2
  · subst a; exact s _ (e i).2.property _ (e l).2.property
  obtain ⟨d,rfl⟩ := cyc.surjective a
  have z := b d (fun f => Or.elim f c v)
  simpa only [folded,rotateData,doubled,positionsTwice,Function.comp_apply,projection,if_neg c] using z

lemma folded_space (x : Marks w n) (h : X.1 ∈ sizes) (p : 0 < ρ)
    (e : Fin m ≃ Bool × S) (u : α) (i : Fin m) (a : Axis) (c : cyc a ≠ 2) :
    ((rotateGrid (auxiliary h p (w u))).sides a).val = ((w u).sides (cyc a)).val ∧
    ((foldedMarks x h p e).loc u i a).val = (x.loc u (e i).2.val (cyc a)).val ∧
    (foldedMarks x h p e).wind u i a = x.wind u (e i).2.val (cyc a) ∧
    foot (folded X h p e) (foldedMarks x h p e) u i a = foot X x u (e i).2.val (cyc a) := by
  have q : ((rotateGrid (auxiliary h p (w u))).sides a).val = ((w u).sides (cyc a)).val :=
    congrArg (fun r : ℕ+ => r.val) (full_width (w u) ρ c)
  have g : ((foldedMarks x h p e).loc u i a).val = (x.loc u (e i).2.val (cyc a)).val := by
    change (((chooseMarks x x (e i).1).twinMark X ρ (e i).1 u (e i).2.val) (cyc a)).val = _
    simp only [chooseMarks,ite_self,Marks.twinMark]
    split <;> first | rw [reflected_space _ c]; exact aux_space _ _ _ _ c | exact aux_space _ _ _ _ c
  refine ⟨q,g,?_,?_⟩
  · change (chooseMarks x x (e i).1).shortWind u (e i).2.val (cyc a) = _
    simp only [chooseMarks,ite_self,Marks.shortWind,if_neg c]
  simp only [foot,q,g,folded,rotateData,doubled,Function.comp_apply,positionsTwice,if_neg c,projection]

lemma folded_time (x : Marks w n) (h : X.1 ∈ sizes) (p : 0 < ρ)
    (e : Fin m ≃ Bool × S) (u : α) (i : Fin m) (a : Axis) (c : cyc a = 2)
    (t : ∀ i, x.positions X ρ u i 2 ≤ 2*blocks ρ (w u)) :
    ((rotateGrid (auxiliary h p (w u))).sides a).val = 4*blocks ρ (w u)+18 ∧
    (foldedMarks x h p e).wind u i a = 0 ∧
    foot (folded X h p e) (foldedMarks x h p e) u i a = x.positions X ρ u (e i).2.val 2 + 3 := by
  constructor
  · change (shortShape ρ (w u) (cyc a)).val = _
    rw [c,show (shortShape ρ (w u) 2).val = 2*width (blocks ρ (w u)) from paired_time ..]
    unfold width; omega
  constructor
  · change (chooseMarks x x (e i).1).shortWind u (e i).2.val (cyc a) = _
    simp only [Marks.shortWind,c,if_true]
  change nearIndex (shortShape ρ (w u) (cyc a)).val
    (((chooseMarks x x (e i).1).twinMark X ρ (e i).1 u (e i).2.val) (cyc a)).val
    (positionsTwice (projection X S) (e i) (cyc a)) = _
  let y := x.frontNode X ρ u (e i).2.val
  have v : (y 2).val = x.positions X ρ u (e i).2.val 2 + 3 := aux_time _ _ _ (t _)
  rw [c,← v]
  have b := reflected_val y
  simp only [positionsTwice,if_true,nearIndex,chooseMarks,ite_self,Marks.twinMark]
  cases g : (e i).1
  · simp only [Bool.false_eq_true,if_false,if_true]
    rfl
  simp only [if_true,if_neg (show (3:ℝ)/4 ≠ 1/4 by norm_num)]
  change _ - ((reflectSite y 2).val+1) = _
  omega

theorem lock_step (fresh : 2 ∉ J) (h : X.1 ∈ sizes) (p : 0 < ρ) (s : Slice X S)
    (e : Fin m ≃ Bool × S) (u : α) (v : Locked J X x u)
    (t : ∀ i, x.positions X ρ u i 2 ≤ 2*blocks ρ (w u)) :
    Locked (nextAxes J) (folded X h p e) (foldedMarks x h p e) u := by
  constructor
  · intro i a y
    by_cases c : cyc a = 2
    · obtain ⟨d,g,b⟩ := folded_time x h p e u i a c t
      refine ⟨g,blocks ρ (w u),d,?_⟩
      rw [b]
      have := t (e i).2.val
      omega
    obtain ⟨d,_,z,b⟩ := folded_space x h p e u i a c
    rw [d,z,b]
    exact v.room _ _ (Or.resolve_left y c)
  · intro i l b a y
    have f := same_parent h p s e b
    by_cases c : cyc a = 2
    · rw [(folded_time x h p e u i a c t).2.2,(folded_time x h p e u l a c t).2.2]
      obtain ⟨z,g⟩ := v.free _ _ f 2 fresh
      have d := s _ (e i).2.property _ (e l).2.property
      simp only [Marks.time_index,Marks.tickShift,Marks.clockIndex,z,g,d]
    rw [(folded_space x h p e u i a c).2.2.2,(folded_space x h p e u l a c).2.2.2]
    exact v.fixed _ _ f _ (Or.resolve_left y c)
  intro i l b a y
  have c : cyc a ≠ 2 := fun z => y (Or.inl z)
  obtain ⟨_,d,z,_⟩ := folded_space x h p e u i a c
  obtain ⟨_,d',z',_⟩ := folded_space x h p e u l a c
  simp only [d,z,d',z',folded,rotateData,doubled,Function.comp_apply,positionsTwice,if_neg c,projection]
  exact v.free _ _ (same_parent h p s e b) _ (fun f => y (Or.inr f))

/-! ## Propagate a bound backwards through one exact cut -/

def ExactCap (k : ℤ) (J : Set Axis) : Prop :=
  ∀ {n : ℕ} {X : Samples n} {P : Fin n → Label}, X ∈ separated n → Pattern J X P →
    ∀ {α : Type} {H : Filter α} {w : α → Mesh 1} {x : Marks w n}, x.Approaches H X →
    (∀ᶠ u in H, Locked J X x u) → Capped H (fun u => localRead k P (x.obs u))

theorem exact_step (fresh : 2 ∉ J) (b : ExactCap k (nextAxes J)) : ExactCap k J := by
  intro n X P h d α H w x t z
  refine cap_family h.1 t fun p S s => ?_
  let e := (Fintype.equivFin (Bool × S)).symm
  refine norm_of_joined h.1 p P x e ?_
  have v := folded_limit h.1 p e t
  have g := b (rotate_separated (doubled_clear (shorter_pos h.1 p) (projected h s) e))
    (cut_pattern d s e _) v (by
      filter_upwards [z,x.time_valid p t] with u l a
      exact lock_step fresh h.1 p s e u l (fun i => (a i).2))
  obtain ⟨C,c⟩ := g
  refine ⟨C,?_⟩
  filter_upwards [c] with u a
  exact (congrArg norm (rotate_local k (fun i => P (e i).2.val) (joined x x h.1 p e u))).symm.le.trans a

lemma three_axes : nextAxes (nextAxes (nextAxes ∅)) = Set.univ := by
  ext a
  simp only [nextAxes,Set.mem_setOf_eq,Set.mem_empty_iff_false,Set.mem_univ,iff_true,or_false]
  fin_cases a
  · right; left; rfl
  · left; rfl
  · right; right; rfl

theorem exact_cuts (b : ExactCap k Set.univ) : Bounds k := by
  rw [← three_axes] at b
  have c : ExactCap k (nextAxes (nextAxes ∅)) := exact_step
    (by simp only [nextAxes,Set.mem_setOf_eq,Set.mem_empty_iff_false]; decide) b
  have d : ExactCap k (nextAxes ∅) := exact_step
    (by simp only [nextAxes,Set.mem_setOf_eq,Set.mem_empty_iff_false]; decide) c
  have f : ExactCap k ∅ := exact_step (by simp) d
  intro n X h ρ p P S s α H w x t
  let e := (Fintype.equivFin (Bool × S)).symm
  have g := doubled_clear (shorter_pos h.1 p) (projected h s) e
  let y : Marks (fun u => auxiliary h.1 p (w u)) (Fintype.card (Bool × S)) :=
    ⟨fun u => (joined x x h.1 p e u).node,fun u => (joined x x h.1 p e u).turns⟩
  refine norm_of_joined h.1 p P x e ?_
  exact f g (initial_pattern g (fun i => P (e i).2.val))
    (x:=y) (joined_limit h.1 p e t t) (Eventually.of_forall (initial_lock g y))

/-! ## From the exact coordinates to one eight-point reading -/

def Regular (o : Mesh 1) := ∀ a : Axis, ∃ d : ℕ, (o.sides a).val = 4*d+18

def anchor (X : Samples n) (x : Marks w n) (i : Fin n) (u : α) : Site (w u).sides :=
  fun a => ↑(foot X x u i a)

def code (X : Samples n) (i : Fin n) : Vertex := fun a => !decide (X.2 i a = 1/4)

lemma code_inj (h : X ∈ separated n) (q : Pattern Set.univ X P) :
    Function.Injective (code X) := by
  intro i l e
  by_contra d
  obtain ⟨a,z⟩ := h.2 i l d
  have b := congrArg Bool.not (congrFun e a)
  simp only [code,Bool.not_not] at b
  have g := (q.1 i a (Set.mem_univ _)).eq_of_test (q.1 l a (Set.mem_univ _)) b
  exact z 0 (by simp [g])

lemma foot_lt (X : Samples n) (x : Marks w n) (u : α) (i : Fin n) (a : Axis) :
    foot X x u i a < ((w u).sides a).val := by
  have := (x.loc u i a).val_lt
  unfold foot nearIndex
  split <;> omega

lemma anchor_val (X : Samples n) (x : Marks w n) (i : Fin n) (u : α) (a : Axis) :
    (anchor X x i u a).val = foot X x u i a := ZMod.val_natCast_of_lt (foot_lt ..)

lemma anchor_room (i : Fin n) (u : α) (b : Locked Set.univ X x u) :
    Regular (w u) ∧ Interior (anchor X x i u) := by
  constructor
  · intro a
    obtain ⟨d,t,_⟩ := (b.room i a (Set.mem_univ _)).2
    exact ⟨d,t⟩
  intro a
  obtain ⟨d,t,y⟩ := (b.room i a (Set.mem_univ _)).2
  rw [anchor_val]
  exact ⟨2*d+8,by omega,y⟩

lemma near_cast (N : ℕ) [NeZero N] (z : ZMod N) (t : ℝ) :
    (if !decide (t = 1/4) then -(nearIndex N z.val t : ZMod N) - 1
      else (nearIndex N z.val t : ZMod N)) = z := by
  by_cases h : t = 1/4
  · simp [h,nearIndex]
  have b := z.val_lt
  simp only [nearIndex,if_neg h,decide_eq_false h,Bool.not_false,if_true,
    Nat.cast_sub (show z.val+1 ≤ N by omega),ZMod.natCast_self,Nat.cast_add,
    Nat.cast_one,ZMod.natCast_zmod_val]
  abel

lemma site_exact (i l : Fin n) (u : α) (b : Locked Set.univ X x u) :
    site (anchor X x i u) (code X l) = x.loc u l := by
  funext a
  have g := b.fixed i l (fun j e => False.elim (e (Set.mem_univ j))) a (Set.mem_univ _)
  simp only [site,anchor,g,code]
  exact near_cast _ _ _

lemma read_exact (k : ℤ) (h : X ∈ separated n) (q : Pattern Set.univ X P)
    (i : Fin n) (u : α) (b : Locked Set.univ X x u) :
    localRead k P (x.obs u) =
      read k (P i) (w u) (anchor X x i u) (univ.image (code X)) := by
  apply congrArg (expectation (beta 1 (w u).a) k)
  funext U
  rw [insertions,prod_image (code_inj h q).injOn]
  apply prod_congr rfl
  intro l _
  rw [site_exact i l u b,q.2 i l (fun j e => False.elim (e (Set.mem_univ j)))]
  rfl

lemma anchor_limit (h : X.1 ∈ sizes) (q : Pattern Set.univ X P) (i : Fin n)
    (t : x.Approaches H X) (b : ∀ᶠ u in H, Locked Set.univ X x u) (a : Axis) :
    Tendsto (fun u => ((anchor X x i u a).val:ℝ) / ((w u).sides a).val) H (𝓝 (1/4)) := by
  have y : Tendsto (fun u => ((x.loc u i a).val:ℝ) / ((w u).sides a).val) H (𝓝 (X.2 i a)) := by
    refine (x.sample_at t i a).congr' ?_
    filter_upwards [b] with u v
    simp only [(v.room i a (Set.mem_univ _)).1,Int.cast_zero,add_zero]
  rcases q.1 i a (Set.mem_univ _) with d|d
  · rw [d] at y
    exact y.congr fun u => by simp only [anchor_val,foot,nearIndex,if_pos d]
  rw [d] at y
  have z := ((tendsto_const_nhds (x:=(1:ℝ))).sub y).sub (reciprocal_limit h (x.thermal t) a)
  rw [show (1:ℝ)-3/4-0=1/4 by norm_num] at z
  refine z.congr fun u => ?_
  have c := (x.loc u i a).val_lt
  have f : 0 < (((w u).sides a).val:ℝ) := Nat.cast_pos.mpr ((w u).sides a).pos
  simp only [anchor_val,foot,nearIndex,d,if_neg (show (3:ℝ)/4 ≠ 1/4 by norm_num),
    Nat.cast_sub (show (x.loc u i a).val+1 ≤ ((w u).sides a).val by omega),Nat.cast_add,Nat.cast_one]
  field_simp
  ring

/-- A bound for one reflected orbit. The same label occurs at all eight
vertices. Every side count has the form produced by the auxiliary boxes. -/
def EightCap (k : ℤ) : Prop :=
  ∀ {L : Period}, L ∈ sizes → ∀ p : Label, ∀ {α : Type} {H : Filter α}
    {w : α → Mesh 1} (z : ∀ u, Site (w u).sides), Tendsto w H (approach thermalNode L) →
    (∀ᶠ u in H, Regular (w u) ∧ Interior (z u)) →
    (∀ a, Tendsto (fun u => ((z u a).val:ℝ)/((w u).sides a).val) H (𝓝 (1/4))) →
    Capped H (fun u => read k p (w u) (z u) univ)

theorem full_pattern (a : EightCap k) : ExactCap k Set.univ := by
  intro n X P h d α H w x t b
  by_cases e : n = 0
  · subst n
    exact ⟨1,Eventually.of_forall fun i => by simp only [local_empty,norm_one,le_refl]⟩
  let i : Fin n := ⟨0,Nat.pos_of_ne_zero e⟩
  obtain ⟨C,c⟩ := a h.1 (P i) (anchor X x i) (x.thermal t)
    (b.mono fun u g => anchor_room i u g) (anchor_limit h.1 d i t b)
  refine ⟨max 1 C,?_⟩
  filter_upwards [b,c] with u v z
  rw [read_exact k h d i u v]
  exact (chessboard _ _ _ _ (anchor_room i u v).2 _).trans (max_le_max le_rfl z)

theorem bounds_of_eight (a : EightCap k) : Bounds k := by
  intro n X h ρ p P S s α H w x t
  exact exact_cuts (full_pattern a) h p P s t

/-! ## Necessity from ordinary separated readings -/

def vertices (L : Period) (e : Fin n ≃ Vertex) (d : Axis → ℝ) : Samples n :=
  (L,fun i a => if e i a then 1 - d a else d a)

lemma vertices_clear (h : L ∈ sizes) (e : Fin n ≃ Vertex) {d : Axis → ℝ}
    (v : ∀ a, 0 < d a ∧ d a < 1/2) : vertices L e d ∈ separated n := by
  refine ⟨h,fun i l z => ?_⟩
  obtain ⟨a,f⟩ := Function.ne_iff.mp (e.injective.ne z)
  refine ⟨a,?_⟩
  intro m c
  have g := v a
  simp only [vertices] at c
  have y : (-1:ℝ) < m ∧ (m:ℝ) < 1 ∧ (m:ℝ) ≠ 0 := by
    cases b : e i a <;> cases u : e l a <;> rw [b,u] at f c
    all_goals first | exact False.elim (f rfl) | simp only [if_true,Bool.false_eq_true,if_false] at c
    all_goals exact ⟨by linarith,by linarith,by intro q; linarith⟩
  have b : -1 < m ∧ m < 1 ∧ m ≠ 0 := by exact_mod_cast y
  omega

lemma mirror_val {N : ℕ} [NeZero N] (z : ZMod N) :
    (-z-1).val + (z.val+1) = N := by
  have b := z.val_lt
  have g : -z-1 = (↑(N - (z.val+1)) : ZMod N) := by
    rw [Nat.cast_sub (by omega),ZMod.natCast_self,Nat.cast_add,Nat.cast_one,
      ZMod.natCast_zmod_val]; abel
  rw [g,ZMod.val_natCast_of_lt (by omega)]
  omega

lemma vertices_limit (h : L ∈ sizes) (e : Fin n ≃ Vertex) {d : Axis → ℝ}
    (z : ∀ u, Site (w u).sides) (v : Tendsto w H (approach thermalNode L))
    (l : ∀ a, Tendsto (fun u => ((z u a).val:ℝ)/((w u).sides a).val) H (𝓝 (d a))) :
    Tendsto (fun u => (⟨w u,fun i => site (z u) (e i),fun _ _ => 0⟩ : Observation 1 n))
      H (approach fieldNode (vertices L e d)) := by
  have y := tendsto_comap_iff.mp v
  refine tendsto_comap_iff.mpr (y.fst_nhds.prodMk_nhds (y.snd_nhds.prodMk_nhds
    (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun a => ?_)))
  change Tendsto (fun u => (((site (z u) (e i) a).val:ℝ) / ((w u).sides a).val + ((0:ℤ):ℝ)))
    H (𝓝 (if e i a then 1 - d a else d a))
  cases c : e i a
  · simpa only [c,Bool.false_eq_true,if_false,site,Int.cast_zero,add_zero] using l a
  have b := ((tendsto_const_nhds (x:=(1:ℝ))).sub (l a)).sub (reciprocal_limit h v a)
  rw [sub_zero] at b
  simp only [c,if_true,site,Int.cast_zero,add_zero]
  refine b.congr fun u => ?_
  have q := congrArg (Nat.cast : ℕ → ℝ) (mirror_val (z u a))
  push_cast at q
  have f : 0 < (((w u).sides a).val:ℝ) := Nat.cast_pos.mpr ((w u).sides a).pos
  field_simp
  linarith

lemma full_read (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides)
    (e : Fin n ≃ Vertex) :
    read k p o x univ = localRead k (fun _ => p) ⟨o,fun i => site x (e i),fun _ _ => 0⟩ := by
  apply congrArg (expectation (beta 1 o.a) k)
  funext U
  exact (Equiv.prod_comp e (fun v => localQ o.a (beta 1 o.a) k p (site x v) U)).symm

theorem vertex_cap (a : Bounds k) (h : L ∈ sizes) (p : Label) {d : Axis → ℝ}
    (q : ∀ i, 0 < d i ∧ d i < 1/2)
    (z : ∀ u, Site (w u).sides) (v : Tendsto w H (approach thermalNode L))
    (l : ∀ i, Tendsto (fun u => ((z u i).val:ℝ)/((w u).sides i).val) H (𝓝 (d i))) :
    Capped H (fun u => read k p (w u) (z u) univ) := by
  let e := (Fintype.equivFin Vertex).symm
  obtain ⟨C,c⟩ := corner_read ((corners_iff_bounds k).mpr a) (vertices_clear h e q) (fun _ => p)
  refine ⟨C,?_⟩
  filter_upwards [(vertices_limit h e z v l).eventually c] with u b
  rwa [full_read k p (w u) (z u) e]

theorem eight_iff_bounds (k : ℤ) : EightCap k ↔ Bounds k := by
  refine ⟨bounds_of_eight,?_⟩
  intro a L h p α H w z v _ l
  exact vertex_cap a h p (d:=fun _ => 1/4) (fun _ => by norm_num) z v l

theorem eight_compactness (k : ℤ) : PhysicalCompact k ↔ EightCap k.natAbs := by
  rw [physical_of_bounds,eight_iff_bounds]

end YMCS.Marked.XJ.Match.Cross.Gram.Board
end

/-!
# A fixed endpoint for the eight-point bound

Midpoint convexity for a four-point face and a half-period translation
bound every near-quarter orbit by the orbit at one eighth of each period.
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

variable {N : Shape} {o : Mesh 1} {k : ℤ} {j : Axis} {r m n : ℕ}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {L : Period}

/-! ## The full reading as a function of one coordinate -/

def face : Finset Vertex := univ.filter fun v => v 2 = false

lemma face_front : Front face := fun _ v => (mem_filter.mp v).2

lemma face_join : join face face = univ := by
  ext v
  rw [join,mem_union,flip_mem]
  cases c : v 2 <;> simp [face,c,flip]

def setAxis (x : Site N) (j : Axis) (t : ℤ) : Site N :=
  fun a => if a = j then (t : ZMod (N a).val) else x a

lemma set_val (x : Site N) (j : Axis) : setAxis x j (x j).val = x := by
  funext a
  by_cases c : a = j
  · subst a; simp [setAxis]
  simp [c,setAxis]

lemma set_front (x : Site N) (v : Vertex) (g : v ∈ face) (t s : ℤ) :
    site (setAxis x 2 (t+s)) v = site (setAxis x 2 t) v + clockStep N s := by
  funext a
  by_cases b : a = 2
  · subst a; simp [site,setAxis,clockStep,face_front v g]
  simp [site,setAxis,b,clockStep]

lemma cont_insert (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides) (T : Finset Vertex) :
    Continuous (insertions k p o x T) := by
  unfold insertions
  exact continuous_finsetProd _ fun _ _ => ((Y_continuous ..).sub continuous_const).div_const _

def planePath (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides) : Path o.sides where
  atTime t := insertions k p o (setAxis x 2 t) face
  cont _ := cont_insert ..
  cov t s U := by
    unfold insertions
    apply prod_congr rfl
    intro v g
    rw [set_front x v g,q_move]

lemma time_room {x : Site N} (e : Cut N r) {i : ℤ} (a : 2 ≤ i) (b : i+2 < r) :
    LinkRP.margin r 2 (setAxis x 2 i) := by
  have g : ((i : ZMod (N 2).val)).val = i.toNat := by
    have v : ((i.toNat:ℕ):ℤ) = i := Int.toNat_of_nonneg (by omega)
    rw [← v,Int.cast_natCast,Int.toNat_natCast,ZMod.val_natCast_of_lt (by omega)]
  simp only [LinkRP.margin,setAxis,if_true,g]
  omega

lemma full_square (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides)
    (e : Cut o.sides r) {t : ℤ} (a : 2 ≤ t) (b : t+2 < r) :
    ‖read k p o (setAxis x 2 t) univ‖ = (planePath k p o x).valAt (beta 1 o.a) k t := by
  have v := front_early (o:=o) k p e (time_room (x:=x) e a b) face_front
  rw [← face_join,← pair_read k p o _ face_front face_front]
  apply le_antisymm _ (Complex.re_le_norm _)
  have h := rp_schwarz (beta_pos o).le k v v
  rw [← sq,v.square (beta_pos o).le k] at h
  exact h

lemma half_turn_site (e : Cut N r) (x : Site N) (t : ℤ) (v : Vertex) :
    site (setAxis x 2 (r-t)) v =
      site (setAxis x 2 t) (flip 2 v) + clockStep N ((r:ℤ)+1) := by
  funext a
  by_cases b : a = 2
  · subst a
    have g : (r:ZMod (N 2).val) + 1 + r + 1 = 0 := by
      simpa only [Nat.cast_add,Nat.cast_one] using
        (show ((↑(r+1+r+1):ZMod (N 2).val)) = 0 by rw [← e,ZMod.natCast_self])
    cases q : v 2 <;> simp [site,setAxis,flip,clockStep,q] <;> first | ring1 | linear_combination -g
  simp [site,setAxis,flip,b,clockStep]

lemma endpoint_symmetry (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides)
    (e : Cut o.sides r) (t : ℤ) :
    read k p o (setAxis x 2 (r-t)) univ = read k p o (setAxis x 2 t) univ := by
  let s := clockStep o.sides ((r:ℤ)+1)
  rw [read,read,same_expectation (slide_law s) (fun U => density_slide _ U (beta 1 o.a) k)
    _ (cont_insert k p o (setAxis x 2 t) univ)]
  apply congrArg (expectation (beta 1 o.a) k)
  funext U
  let E : Vertex ≃ Vertex := ⟨flip 2,flip 2,flip_self 2,flip_self 2⟩
  refine (Fintype.prod_equiv E _ _ ?_)
  intro v
  rw [half_turn_site e,q_move]
  rfl

/-- Apply midpoint convexity at a maximizer with one endpoint at the
nearer edge of the interval. No parity condition on the length is needed. -/
lemma interval_peak (A : Path N) (β : ℝ) (k : ℤ) (b : 0 ≤ β) {e : Cut N r}
    (l u i : ℤ) (a : l ≤ i) (c : i ≤ u) (q : A.valAt β k l = A.valAt β k u)
    (h : ∀ j, l ≤ j → j ≤ u → Early e (A.atTime j)) :
    A.valAt β k i ≤ A.valAt β k l := by
  have w := Finset.mem_Icc.mpr (And.intro a c)
  obtain ⟨t,d,g⟩ := Finset.exists_max_image (Finset.Icc l u) (A.valAt β k) ⟨i,w⟩
  refine (g i w).trans ?_
  obtain ⟨r,s⟩ := Finset.mem_Icc.mp d
  rcases le_total (t-l) (u-t) with y|y
  · have m := A.convex b k t (t-l) (h _ (by omega) (by omega)) (h _ (by omega) (by omega))
    rw [sub_sub_cancel] at m
    linarith only [m,g (t+(t-l)) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)]
  have m := A.convex b k t (u-t) (h _ (by omega) (by omega)) (h _ (by omega) (by omega))
  rw [add_sub_cancel] at m
  linarith only [q,m,g (t-(u-t)) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)]

theorem reduce_time (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides) (e : Cut o.sides r)
    (m : ℕ) (a : 2 < m) (b : m ≤ (x 2).val) (c : (x 2).val+m ≤ r) :
    ‖read k p o x univ‖ ≤ ‖read k p o (setAxis x 2 m) univ‖ := by
  let A := planePath k p o x
  let β := beta 1 o.a
  have z : A.valAt β k m = A.valAt β k (r-(m:ℤ)) := by
    rw [← full_square k p o x e (by omega) (by omega),
      ← full_square k p o x e (by omega) (by omega),endpoint_symmetry k p o x e]
  have v := interval_peak A β k (beta_pos o).le (e:=e) m (r-(m:ℤ)) (x 2).val
    (by omega) (by omega) z (fun j g y =>
      front_early k p e (time_room (x:=x) e (by omega) (by omega)) face_front)
  rw [← full_square k p o x e (by omega) (by omega),
    ← full_square k p o x e (by omega) (by omega),set_val] at v
  exact v

def AxisBound (j : Axis) :=
  ∀ (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides) (r m : ℕ),
    (o.sides j).val = r+1+r+1 → 2 < m → m ≤ (x j).val → (x j).val+m ≤ r →
    ‖read k p o x univ‖ ≤ ‖read k p o (setAxis x j m) univ‖

lemma turn_full (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides) :
    read k (backLabel p) (rotateGrid o) (rotateNode x) univ = read k p o x univ := by
  have h : (univ : Finset Vertex).image turn = univ := by
    apply eq_univ_of_forall
    intro v
    obtain ⟨u,rfl⟩ := (Finite.injective_iff_surjective.mp turn_inj) v
    exact mem_image_of_mem _ (mem_univ _)
  simpa only [h] using turn_read k p o x univ

lemma AxisBound.cycle (h : AxisBound j) : AxisBound (cyc j) := by
  intro k p o x r m e a b c
  have g := h k (backLabel p) (rotateGrid o) (rotateNode x) r m e a b c
  have t : setAxis (N:=(rotateGrid o).sides) (rotateNode x) j m =
      rotateNode (setAxis x (cyc j) m) := by
    funext i
    simp only [setAxis,rotateNode,cyc.injective.eq_iff]
    rfl
  rwa [t,turn_full,turn_full] at g

theorem reduce_axis (j : Axis) : AxisBound j := by
  have h : AxisBound 2 := fun k p o x _ m e => reduce_time k p o x e m
  fin_cases j
  · exact h.cycle
  · exact h.cycle.cycle
  exact h

def endpoint (o : Mesh 1) : Site o.sides :=
  fun j => ↑((o.sides j).val / 8)

def Fits (x : Site N) :=
  ∀ j, ∃ r : ℕ, (N j).val = r+1+r+1 ∧ 2 < (N j).val / 8 ∧
    (N j).val / 8 ≤ (x j).val ∧ (x j).val + (N j).val / 8 ≤ r

theorem reduce_box (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides) (h : Fits x) :
    ‖read k p o x univ‖ ≤ ‖read k p o (endpoint o) univ‖ := by
  let y (J : Finset Axis) : Site o.sides := fun j => if j ∈ J then endpoint o j else x j
  have g (J : Finset Axis) : ‖read k p o x univ‖ ≤ ‖read k p o (y J) univ‖ := by
    induction J using Finset.induction_on with
    | empty =>
      have e : y ∅ = x := by funext a; simp [y]
      rw [e]
    | @insert j J z ih =>
      obtain ⟨r,e,a,b,c⟩ := h j
      have d : y J j = x j := if_neg z
      have t : y (insert j J) = setAxis (y J) j ((o.sides j).val / 8 : ℕ) := by
        funext i
        by_cases v : i = j
        · subst i; simp only [setAxis,y,endpoint,mem_insert_self,if_true,Int.cast_natCast]
        simp [setAxis,y,v]
      rw [t]
      exact ih.trans (reduce_axis j k p o (y J) r _ e a (by rwa [d]) (by rwa [d]))
  have v : y univ = endpoint o := by funext a; simp [y]
  exact v ▸ g univ

lemma fit_of_fraction (x : Site N) (i : Axis) (e : (N i).val = r+1+r+1)
    (f : 1 / ((N i).val:ℝ) < 1/24)
    (a : 1/8 < ((x i).val:ℝ)/(N i).val) (b : ((x i).val:ℝ)/(N i).val < 1/3) :
    2 < (N i).val / 8 ∧ (N i).val / 8 ≤ (x i).val ∧ (x i).val + (N i).val / 8 ≤ r := by
  have p : 0 < ((N i).val:ℝ) := Nat.cast_pos.mpr (N i).pos
  rw [div_lt_iff₀ p] at f b
  rw [lt_div_iff₀ p] at a
  have u : 24 < (N i).val := by exact_mod_cast (show (24:ℝ) < (N i).val by linarith)
  have v : (N i).val < 8*(x i).val := by
    exact_mod_cast (show ((N i).val:ℝ) < 8*(x i).val by linarith)
  have z : 3*(x i).val < (N i).val := by
    exact_mod_cast (show 3*((x i).val:ℝ) < (N i).val by linarith)
  omega

lemma fits_eventually (h : L ∈ sizes) (v : Tendsto w H (approach thermalNode L))
    (z : ∀ u, Site (w u).sides) (b : ∀ᶠ u in H, Regular (w u))
    (t : ∀ j, Tendsto (fun u => ((z u j).val:ℝ)/((w u).sides j).val) H (𝓝 (1/4))) :
    ∀ᶠ u in H, Fits (z u) := by
  unfold Fits
  rw [eventually_all]
  intro j
  filter_upwards [b,(reciprocal_limit h v j).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/24)),
    (t j).eventually (lt_mem_nhds (by norm_num : (1:ℝ)/8<1/4)),
    (t j).eventually (gt_mem_nhds (by norm_num : (1:ℝ)/4<1/3))] with u g q l r
  obtain ⟨d,y⟩ := g j
  have e : ((w u).sides j).val = 2*d+8+1+(2*d+8)+1 := by omega
  exact ⟨_,e,fit_of_fraction _ _ e q l r⟩

lemma endpoint_limit (h : L ∈ sizes) (v : Tendsto w H (approach thermalNode L)) (i : Axis) :
    Tendsto (fun u => ((endpoint (w u) i).val:ℝ)/((w u).sides i).val) H (𝓝 (1/8)) := by
  have g := (tendsto_const_nhds (x:=(1:ℝ)/8)).sub (reciprocal_limit h v i)
  rw [sub_zero] at g
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' g tendsto_const_nhds ?_ ?_
  · filter_upwards with u
    have a := ((w u).sides i).pos
    have b : 0 < (((w u).sides i).val:ℝ) := Nat.cast_pos.mpr a
    unfold endpoint
    rw [ZMod.val_natCast_of_lt (by omega)]
    field_simp
    rw [sub_le_iff_le_add]
    norm_cast
    omega
  filter_upwards with u
  have a := ((w u).sides i).pos
  have b : 0 < (((w u).sides i).val:ℝ) := Nat.cast_pos.mpr a
  unfold endpoint
  rw [ZMod.val_natCast_of_lt (by omega)]
  field_simp
  norm_cast
  omega

/-- Only one prescribed location per mesh. All three counts are 2 modulo
four. The six choices of label are still tested separately. -/
def FixedTest (k : ℤ) : Prop :=
  ∀ L ∈ sizes, ∀ p : Label, ∃ C : ℝ, ∀ᶠ o : Mesh 1 in approach thermalNode L,
    Regular o → ‖read k p o (endpoint o) univ‖ ≤ C

theorem eight_of_fixed (d : FixedTest k) : EightCap k := by
  intro L h p α H w z v b t
  obtain ⟨C,c⟩ := d L h p
  refine ⟨C,?_⟩
  filter_upwards [v.eventually c,b,fits_eventually h v z (b.mono fun _ g => g.1) t] with u g q r
  exact (reduce_box k p (w u) (z u) r).trans (g q.1)

theorem fixed_of_bounds (a : Bounds k) : FixedTest k := by
  intro L h p
  obtain ⟨C,c⟩ := vertex_cap a h p (d:=fun _ => 1/8) (fun _ => by norm_num)
    (w:=id) endpoint tendsto_id (endpoint_limit h tendsto_id)
  exact ⟨C,c.mono fun _ z _ => z⟩

theorem fixed_iff_bounds (k : ℤ) : FixedTest k ↔ Bounds k :=
  ⟨fun d => bounds_of_eight (eight_of_fixed d),fixed_of_bounds⟩

theorem fixed_compactness (k : ℤ) : PhysicalCompact k ↔ FixedTest k.natAbs := by
  rw [physical_of_bounds,fixed_iff_bounds]

variable {δ η : ℝ} {B : Set Period} {D : ∀ n, Set (Locations n)} {F : ℝ → Prescription}

theorem fixed_construction (k : ℤ) {g R : ℝ} (u : 0 < g) (v : 0 < R)
    (b : BoxList B) (f : SampleLists D) (p : 0 < δ) :
    FixedTorusLimit g k R ↔ FixedTest k.natAbs ∧ ScheduledLimits k.natAbs δ B D := by
  rw [construction_of_bounds k u v b f p,fixed_iff_bounds]

theorem fixed_current (k : ℤ) {g R : ℝ} (u : 0 < g) (v : 0 < R)
    (h : k ≠ 0) (b : BoxList B) (f : SampleLists D) (p : 0 < δ)
    (t : 0 < η) (y : 8 < η * r) (m : Jet.Tested η r k.natAbs δ B F) :
    FixedTorusLimit g k R ↔ FixedTest k.natAbs ∧ Jet.Settled k.natAbs δ F B D := by
  rw [current_of_bounds k u v h b f p t y m,fixed_iff_bounds]

end YMCS.Marked.XJ.Match.Cross.Gram.Board
end

/-!
# Shrinking cubes and two labels

Choose one common positive margin for all three transfers, small enough
for this configuration. Every resulting cube has the same side count
in every direction, so cyclic symmetry leaves just two label classes.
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
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {j : Axis} {r m n : ℕ}
variable {α : Type} {H : Filter α} {w : α → Mesh 1} {ρ σ : ℝ} {X : Samples n}
variable {S : Finset (Fin n)} {P : Fin n → Label} {x y : Marks w n}

variable {J : Set Axis}

/-! ## Use a common physical margin in all three cuts -/

def ReadyAxes (ρ : ℝ) (J : Set Axis) (X : Samples n) :=
  ∀ a, a ∉ J →
    (∀ i, Int.fract (X.2 i a) * X.1 a + 4*ρ < X.1 a) ∧
    (∀ i l, Int.fract (X.2 i a) < Int.fract (X.2 l a) →
      Int.fract (X.2 i a) * X.1 a + 2*ρ < Int.fract (X.2 l a) * X.1 a)

lemma ready_small (h : X.1 ∈ sizes) : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ReadyAxes ρ ∅ X := by
  have v : Tendsto (fun r : ℝ => r) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  unfold ReadyAxes
  rw [eventually_all]
  intro a
  simp only [Set.mem_empty_iff_false,not_false_eq_true,true_implies]
  refine Eventually.and ?_ ?_
  · rw [eventually_all]
    intro i
    have g : Int.fract (X.2 i a) * X.1 a + 4*0 < X.1 a := by
      linarith only [mul_lt_mul_of_pos_right (Int.fract_lt_one (X.2 i a)) (h a)]
    exact ((v.const_mul 4).const_add _).eventually (gt_mem_nhds g)
  rw [eventually_all]
  intro i
  rw [eventually_all]
  intro l
  by_cases d : Int.fract (X.2 i a) < Int.fract (X.2 l a)
  · have g : Int.fract (X.2 i a) * X.1 a + 2*0 < Int.fract (X.2 l a) * X.1 a := by
      linarith only [mul_lt_mul_of_pos_right d (h a)]
    exact (((v.const_mul 2).const_add _).eventually (gt_mem_nhds g)).mono fun _ b _ => b
  exact Eventually.of_forall fun _ u => False.elim (d u)

lemma ReadyAxes.split (q : ReadyAxes ρ J X) (f : 2 ∉ J) : IsSplit X ρ := by
  obtain ⟨d,g⟩ := q 2 f
  constructor
  · intro t v
    obtain ⟨i,_,rfl⟩ := mem_image.mp v
    exact d i
  intro t v s b
  obtain ⟨i,_,rfl⟩ := mem_image.mp v
  obtain ⟨l,_,rfl⟩ := mem_image.mp b
  exact g i l

lemma dim_space (h : L ∈ sizes) (p : 0 < ρ) (a : Axis) (b : a ≠ 2) :
    dimensions h p a = L a := by
  fin_cases a
  · rfl
  · rfl
  exact False.elim (b rfl)

lemma ReadyAxes.fold (q : ReadyAxes ρ J X) (h : X.1 ∈ sizes) (p : 0 < ρ)
    (e : Fin m ≃ Bool × S) : ReadyAxes ρ (nextAxes J) (folded X h p e) := by
  intro a b
  have c : cyc a ≠ 2 := fun y => b (Or.inl y)
  have v := q (cyc a) (fun y => b (Or.inr y))
  simp only [folded,rotateData,doubled,positionsTwice,projection,Function.comp_apply,
    if_neg c,dim_space h p _ c]
  exact ⟨fun _ => v.1 _,fun _ _ => v.2 _ _⟩

def EqualCounts (ρ : ℝ) (J : Set Axis) (o : Mesh 1) :=
  ∀ a ∈ J, (o.sides a).val = 4*blocks ρ o+18

lemma counts_step (h : L ∈ sizes) (p : 0 < ρ) (o : Mesh 1) (q : EqualCounts ρ J o) :
    EqualCounts ρ (nextAxes J) (rotateGrid (auxiliary h p o)) := by
  intro a b
  change (shortShape ρ o (cyc a)).val = 4*blocks ρ o+18
  by_cases d : cyc a = 2
  · rw [d,show (shortShape ρ o 2).val = 2*width (blocks ρ o) from paired_time ..]
    unfold width; omega
  rw [full_width o ρ d]
  exact q _ (Or.resolve_left b d)

def CubeCap (k : ℤ) (ρ : ℝ) (J : Set Axis) : Prop :=
  ∀ {n : ℕ} {X : Samples n} {P : Fin n → Label}, X ∈ separated n → Pattern J X P →
    ReadyAxes ρ J X → ∀ {α : Type} {H : Filter α} {w : α → Mesh 1} {x : Marks w n},
    x.Approaches H X → (∀ᶠ u in H, Locked J X x u ∧ EqualCounts ρ J (w u)) →
    Capped H (fun u => localRead k P (x.obs u))

theorem cube_step (p : 0 < ρ) (fresh : 2 ∉ J)
    (b : CubeCap k ρ (nextAxes J)) : CubeCap k ρ J := by
  intro n X P h d q α H w x t z
  refine cap_family_at h.1 t p (q.split fresh) fun S s => ?_
  let e := (Fintype.equivFin (Bool × S)).symm
  refine norm_of_joined h.1 p P x e ?_
  have g := b (rotate_separated (doubled_clear (shorter_pos h.1 p) (projected h s) e))
    (cut_pattern d s e _) (q.fold h.1 p e) (folded_limit h.1 p e t) (by
      filter_upwards [z,x.time_valid p t] with u l a
      exact ⟨lock_step fresh h.1 p s e u l.1 (fun i => (a i).2),counts_step h.1 p _ l.2⟩)
  obtain ⟨C,c⟩ := g
  refine ⟨C,?_⟩
  filter_upwards [c] with u a
  exact (congrArg norm (rotate_local k (fun i => P (e i).2.val) (joined x x h.1 p e u))).symm.le.trans a

theorem cubes_to_bounds (v : ∃ᶠ ρ in 𝓝[>] (0:ℝ), CubeCap k ρ Set.univ) : Bounds k := by
  have y : ExactCap k ∅ := by
    intro n X P h d α H w x t z
    obtain ⟨ρ,b,p,q⟩ := (v.and_eventually ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from
      self_mem_nhdsWithin).and (ready_small h.1))).exists
    rw [← three_axes] at b
    have c : CubeCap k ρ (nextAxes (nextAxes ∅)) := cube_step p
      (by simp only [nextAxes,Set.mem_setOf_eq,Set.mem_empty_iff_false]; decide) b
    have l : CubeCap k ρ (nextAxes ∅) := cube_step p
      (by simp only [nextAxes,Set.mem_setOf_eq,Set.mem_empty_iff_false]; decide) c
    exact cube_step p (J:=∅) (by simp) l h d q t
      (z.mono fun i u => ⟨u,fun _ b => False.elim b⟩)
  intro n X h ρ p P S s α H w x t
  let e := (Fintype.equivFin (Bool × S)).symm
  have g := doubled_clear (shorter_pos h.1 p) (projected h s) e
  let a : Marks (fun u => auxiliary h.1 p (w u)) (Fintype.card (Bool × S)) :=
    ⟨fun u => (joined x x h.1 p e u).node,fun u => (joined x x h.1 p e u).turns⟩
  refine norm_of_joined h.1 p P x e ?_
  exact y g (initial_pattern g (fun i => P (e i).2.val))
    (x:=a) (joined_limit h.1 p e t t) (Eventually.of_forall (initial_lock g a))

/-! ## Two scalar readings on each prescribed cube -/

def sideCount (d : ℕ) : ℕ+ := ⟨4*d+18,by omega⟩

def resized (o : Mesh 1) (d : ℕ) : Mesh 1 :=
  {o with sides := fun _ => sideCount d
          counts := fun _ => by change 2 ≤ 4*d+18; omega}

def test (k : ℤ) (p : Label) (o : Mesh 1) := read k p o (endpoint o) univ

lemma test_same (k : ℤ) (p : Label) {o y : Mesh 1} (a : o.a = y.a) (b : o.sides = y.sides) :
    test k p o = test k p y := by
  cases o; cases y
  dsimp only at a b
  subst_vars; rfl

lemma test_rotate (k : ℤ) (p : Label) (o : Mesh 1) (d : ℕ) :
    test k (backLabel p) (resized o d) = test k p (resized o d) :=
  turn_full k p (resized o d) (endpoint (resized o d))

def mixed01 : Label := ⟨(0,1),by decide⟩

lemma label_cases (p : Label) : ∃ l : Label, (l = Cyclic.diag 0 ∨ l = mixed01) ∧
    (p = l ∨ p = backLabel l ∨ p = backLabel (backLabel l)) := by
  obtain ⟨⟨i,j⟩,g⟩ := p
  change i ≤ j at g
  fin_cases i <;> fin_cases j <;>
    first | exfalso; revert g; decide
          | refine ⟨Cyclic.diag 0,Or.inl rfl,?_⟩; revert g; decide
          | refine ⟨mixed01,Or.inr rfl,?_⟩; revert g; decide

lemma two_labels (k : ℤ) (p : Label) (o : Mesh 1) (d : ℕ) :
    test k p (resized o d) = test k (Cyclic.diag 0) (resized o d) ∨
    test k p (resized o d) = test k mixed01 (resized o d) := by
  obtain ⟨l,t,h⟩ := label_cases p
  have b : test k p (resized o d) = test k l (resized o d) := by
    rcases h with rfl|rfl|rfl <;> simp only [test_rotate]
  rcases t with rfl|rfl
  · exact Or.inl b
  exact Or.inr b

def smallCube (ρ a : ℝ) := resized (meshFor a) (⌊ρ/a⌋₊+1)

def CubeTest (k : ℤ) (ρ : ℝ) :=
  Capped (𝓝[>] (0:ℝ)) (test k (Cyclic.diag 0) ∘ smallCube ρ) ∧
  Capped (𝓝[>] (0:ℝ)) (test k mixed01 ∘ smallCube ρ)

lemma CubeTest.all (b : CubeTest k ρ) (p : Label) :
    Capped (𝓝[>] (0:ℝ)) (test k p ∘ smallCube ρ) := by
  obtain ⟨⟨A,c⟩,⟨B,d⟩⟩ := b
  refine ⟨max A B,?_⟩
  filter_upwards [c,d] with a y z
  simp only [Function.comp_apply,smallCube] at *
  rcases two_labels k p (meshFor a) (⌊ρ/a⌋₊+1) with g|g
  · rw [g]; exact le_max_of_le_left y
  rw [g]; exact le_max_of_le_right z

lemma cube_family (t : Tendsto w H (approach thermalNode L))
    (a : CubeTest k ρ) (p : Label) (g : ∀ᶠ u in H, EqualCounts ρ Set.univ (w u)) :
    Capped H (fun u => test k p (w u)) := by
  obtain ⟨C,c⟩ := a.all p
  have v := (spacing_right L).comp t
  refine ⟨C,?_⟩
  filter_upwards [g,v.eventually c,v.eventually seed_spacing] with u b d z
  have e : (w u).sides = (smallCube ρ (w u).a).sides :=
    funext fun i => Subtype.ext (b i (Set.mem_univ _))
  rw [test_same k p (y:=smallCube ρ (w u).a) z.symm e]
  exact d

theorem full_cube (a : CubeTest k ρ) : CubeCap k ρ Set.univ := by
  intro n X P h d _ α H w x t b
  by_cases e : n = 0
  · subst n
    exact ⟨1,Eventually.of_forall fun i => by simp only [local_empty,norm_one,le_refl]⟩
  let i : Fin n := ⟨0,Nat.pos_of_ne_zero e⟩
  have g := b.mono fun _ v => v.1
  have f := fits_eventually h.1 (x.thermal t) (anchor X x i)
    (g.mono fun u z => (anchor_room i u z).1) (anchor_limit h.1 d i t g)
  obtain ⟨C,c⟩ := cube_family (x.thermal t) a (P i) (b.mono fun _ v => v.2)
  refine ⟨max 1 C,?_⟩
  filter_upwards [g,c,f] with u v z y
  rw [read_exact k h d i u v]
  exact (chessboard _ _ _ _ (anchor_room i u v).2 _).trans
    (max_le_max le_rfl ((reduce_box _ _ _ _ y).trans z))

theorem bounds_of_cubes (a : ∃ᶠ ρ in 𝓝[>] (0:ℝ), CubeTest k ρ) : Bounds k := by
  intro n X h σ p P S s α H w x t
  exact cubes_to_bounds (a.mono fun _ c => full_cube c) h p P s t

lemma sized_limit {d : α → ℕ} (z : Tendsto (fun i => (w i).a) H (𝓝 0))
    (q : Tendsto (fun i => (w i).a * (d i:ℝ)) H (𝓝 ρ)) :
    Tendsto (fun i => resized (w i) (d i)) H (approach thermalNode (fun _ => 4*ρ)) := by
  refine tendsto_comap_iff.mpr (z.prodMk_nhds (tendsto_pi_nhds.mpr fun a => ?_))
  have b := (q.const_mul 4).add (z.mul_const 18)
  rw [zero_mul,add_zero] at b
  exact b.congr fun u => by
    change 4*((w u).a * (d u:ℝ)) + (w u).a*18 = (w u).a * (↑(4*d u+18):ℝ)
    push_cast; ring

lemma cube_limit (p : 0 < ρ) :
    Tendsto (smallCube ρ) (𝓝[>] (0:ℝ)) (approach thermalNode (fun _ => 4*ρ)) := by
  have v : Tendsto (fun a : ℝ => a) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have z : Tendsto (fun a => (meshFor a).a) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    v.congr' (seed_spacing.mono fun _ e => e.symm)
  refine sized_limit (w:=meshFor) (d:=fun a => ⌊ρ/a⌋₊+1) z ?_
  refine (block_length (r:=meshFor) z p).congr' ?_
  filter_upwards [seed_spacing] with a q
  simp only [Shell.blocks,q]

lemma resized_cap (a : Bounds k) (p : 0 < ρ) (l : Label) {d : α → ℕ}
    (z : Tendsto (fun i => (w i).a) H (𝓝 0))
    (q : Tendsto (fun i => (w i).a * (d i:ℝ)) H (𝓝 ρ)) :
    Capped H (fun i => test k l (resized (w i) (d i))) := by
  have b : (fun _ : Axis => 4*ρ) ∈ sizes := fun _ => by positivity
  obtain ⟨C,c⟩ := fixed_of_bounds a _ b l
  refine ⟨C,?_⟩
  filter_upwards [(sized_limit z q).eventually c] with i y
  exact y (fun _ => ⟨d i,rfl⟩)

theorem cubes_of_bounds (a : Bounds k) (p : 0 < ρ) : CubeTest k ρ := by
  have b : (fun _ : Axis => 4*ρ) ∈ sizes := fun _ => by positivity
  have g (l : Label) : Capped (𝓝[>] (0:ℝ)) (test k l ∘ smallCube ρ) := by
    obtain ⟨C,c⟩ := fixed_of_bounds a _ b l
    refine ⟨C,?_⟩
    filter_upwards [(cube_limit p).eventually c] with i y
    exact y (fun _ => ⟨⌊ρ/i⌋₊+1,rfl⟩)
  exact ⟨g _,g _⟩

theorem cube_iff_bounds (k : ℤ) : (∃ᶠ ρ in 𝓝[>] (0:ℝ), CubeTest k ρ) ↔ Bounds k := by
  refine ⟨bounds_of_cubes,fun a => Eventually.frequently ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ρ p
  exact cubes_of_bounds a p

theorem cube_compactness (k : ℤ) : PhysicalCompact k ↔
    ∃ᶠ ρ in 𝓝[>] (0:ℝ), CubeTest k.natAbs ρ := by
  rw [physical_of_bounds,cube_iff_bounds]

end YMCS.Marked.XJ.Match.Cross.Gram.Board
end
