import CrossSlice

/-!
# Continuity from reflected bounds

A positive shifted pairing controls each half of a doubled time move.
Rotating the separated pairs in the transfer estimate then covers spatial
moves. The resulting compactness and fixed-torus criteria require no
additional continuity assumption.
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

/-! ## The symmetric second difference along a time path -/

def deficit (A : Path N) (β : ℝ) (k : ℤ) (z : ℤ) :=
  A.valAt β k (-z) + A.valAt β k z - 2*A.valAt β k 0

lemma deficit_double (A : Path N) (b : 0 ≤ β) (k : ℤ) {e : Cut N r} (z : ℤ)
    (l : Early e (A.atTime (-(2*z)))) (c : Early e (A.atTime 0))
    (h : Early e (A.atTime (2*z))) :
    2 * deficit A β k z ≤ deficit A β k (2*z) := by
  have u := A.convex b k z z (e:=e) (by simpa only [sub_self]) (by rwa [← two_mul])
  have v := A.convex b k (-z) z (e:=e) (by rwa [show -z-z = -(2*z) by omega])
    (by simpa only [neg_add_cancel])
  rw [sub_self,← two_mul z] at u
  rw [neg_add_cancel,show -z-z = -(2*z) by omega] at v
  unfold deficit
  linarith

/-- Only fixed integer multiples of the displacement need to be bounded
eventually. The start of the interval of validity may depend on the multiple. -/
theorem deficit_limit {T : α → Shape} {A : ∀ u, Path (T u)}
    {d : α → ℕ} {e : ∀ u, Cut (T u) (d u)} {b : α → ℝ} (q : ∀ u, 0 ≤ b u)
    {z : α → ℤ} {M : ℝ}
    (h : ∀ l : ℤ, ∀ᶠ u in H, Early (e u) ((A u).atTime (l*z u)) ∧
      normRP (b u) k ((A u).atTime (l*z u)) ≤ M) :
    Tendsto (fun u => deficit (A u) (b u) k (z u)) H (𝓝 0) := by
  have mid : ∀ᶠ u in H, Early (e u) ((A u).atTime 0) := by
    filter_upwards [h 0] with u c
    simpa only [zero_mul] using c.1
  have growth (i : ℕ) : ∀ᶠ u in H,
      (2:ℝ)^i * deficit (A u) (b u) k (z u) ≤ deficit (A u) (b u) k (2^i*z u) := by
    induction i with
    | zero => simp
    | succ i ih =>
      filter_upwards [ih,mid,h (-(2^(i+1))),h (2^(i+1))] with u g c l r
      rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
      refine (mul_le_mul_of_nonneg_left g zero_le_two).trans
        (deficit_double _ (q u) k _ ?_ c ?_)
      · simpa only [neg_mul,pow_succ',mul_assoc] using l.1
      · simpa only [pow_succ',mul_assoc] using r.1
  rw [Metric.tendsto_nhds]
  intro ε pos
  obtain ⟨i,a⟩ := pow_unbounded_of_one_lt (2*M^2 / ε) (show (1:ℝ) < 2 by norm_num)
  rw [div_lt_iff₀ pos] at a
  filter_upwards [growth i,mid,h (-1),h 1,h (-(2^i)),h (2^i)] with u g c l r f t
  have nonneg := (A u).convex (q u) k 0 (z u) (e:=e u)
    (by simpa only [zero_sub,neg_one_mul] using l.1)
    (by simpa only [zero_add,one_mul] using r.1)
  rw [zero_sub,zero_add] at nonneg
  have low : 0 ≤ deficit (A u) (b u) k (z u) := sub_nonneg.mpr nonneg
  have bound (s : ℤ) (y : Early (e u) ((A u).atTime s) ∧
      normRP (b u) k ((A u).atTime s) ≤ M) : (A u).valAt (b u) k s ≤ M^2 := by
    rw [Path.valAt,← y.1.square (q u) k]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) y.2 2
  have w : 0 ≤ (A u).valAt (b u) k 0 := (Complex.nonneg_iff.mp (c.pos (q u) k)).1
  rw [neg_mul] at f
  have upper : deficit (A u) (b u) k (2^i*z u) ≤ 2*M^2 := by
    unfold deficit
    linarith only [bound _ f, bound _ t, w]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg low]
  exact lt_of_mul_lt_mul_left ((g.trans upper).trans_lt a) (by positivity)

/-! ## Splitting the interval without dividing a lattice step by two -/

/-- Positive pairing of consecutive increments controls either half of
the interval, even when the half-length is odd. -/
lemma half_interval (A : Path N) (b : 0 ≤ β) (k : ℤ) {e : Cut N r} (s : ℤ)
    (l : Early e (A.atTime (-s))) (c : Early e (A.atTime 0)) (h : Early e (A.atTime s))
    (v : 0 ≤ (innerRP β k (fun U => A.atTime 0 U - A.atTime s U)
      (fun U => A.atTime (-s) U - A.atTime 0 U)).re) :
    rpDistance β k (A.atTime 0) (A.atTime s) ^ 2 +
      rpDistance β k (A.atTime 0) (A.atTime (-s)) ^ 2 ≤ deficit A β k s := by
  unfold rpDistance deficit Path.valAt
  rw [(c.sub h).square b k,(c.sub l).square b k]
  rw [inner_sub_left β k c.1 h.1 (l.sub c).1,
    inner_sub_right β k l.1 c.1 c.1,inner_sub_right β k l.1 c.1 h.1,
    A.move β k s (-s) 0 0 (by omega)] at v
  rw [inner_sub_left β k c.1 h.1 (c.sub h).1,
    inner_sub_left β k c.1 l.1 (c.sub l).1,
    inner_sub_right β k c.1 h.1 c.1,inner_sub_right β k c.1 h.1 h.1,
    inner_sub_right β k c.1 l.1 c.1,inner_sub_right β k c.1 l.1 l.1,
    A.move β k 0 s s 0 (by omega), A.move β k (-s) 0 0 (-s) (by omega)]
  simp only [Complex.sub_re] at v ⊢
  linarith

lemma pad_pull (s : ℕ) (F : Input → ℂ) (U : Field N) :
    pullTest N (pad s F) U = pullTest N F (slide (clockStep N s) U) := by
  unfold pad pullTest
  apply congrArg F
  funext z
  simp only [Unpaired.later,input,slide,addr]
  congr 2
  funext j
  change ↑(Unpaired.advance s z.1 j) = (z.1 j : ZMod (N j).val) + clockStep N s j
  by_cases h : j = 2
  · subst j
    simp only [Unpaired.advance,if_true,clockStep,Pi.single_eq_same,
      Int.cast_natCast,Nat.cast_add,add_comm]
  simp only [Unpaired.advance,if_neg h,clockStep,Pi.single_eq_of_ne h,add_zero]

/-- The unpadded field difference must leave room for the whole shift. -/
lemma increment_pos {o : Mesh 1} (A : Path (shortShape ρ o)) {s : ℕ} (b : 0 ≤ β)
    (k : ℤ) {F : Input → ℂ} (d : s+(r+1) = depth ρ o)
    (f : Occupied r (shortShape ρ o) 0 F)
    (a : pullTest (shortShape ρ o) F = fun U => A.atTime (-(s:ℤ)) U - A.atTime 0 U) :
    0 ≤ (innerRP β k (fun U => A.atTime 0 U - A.atTime s U)
      (fun U => A.atTime (-(s:ℤ)) U - A.atTime 0 U)).re := by
  rcases Nat.eq_zero_or_pos s with y|y
  · subst s
    simp only [Nat.cast_zero,neg_zero,sub_self,innerRP,zero_mul,normalized b,Complex.zero_re,le_refl]
  obtain ⟨_,v⟩ := code_complex k f.support f.meas f.bounded
  have g := shifted_pos v y b (lengthA o) (lengthB o)
  rw [d] at g
  change 0 ≤ (innerRP β k (pullTest (shortShape ρ o) (pad s F)) (pullTest (shortShape ρ o) F)).re at g
  have w : pullTest (shortShape ρ o) (pad s F) = fun U => A.atTime 0 U - A.atTime s U := by
    funext U
    simp only [pad_pull,a,A.cov,neg_add_cancel,zero_add]
  rwa [w,a] at g

def leafPort (k : ℤ) (X : Samples n) (ρ : ℝ) (P : Fin n → Label)
    (x : Marks w n) (i : Fin n) (u : α) :=
  (localList (w u) P i).port (beta 1 (w u).a) k (shortShape ρ (w u)) (x.positions X ρ u i)

lemma leaf_occupied (k : ℤ) (P : Fin n → Label) (x : Marks w n) (i : Fin n) (u : α)
    (b : Wide (shortShape ρ (w u))) (q : x.positions X ρ u i 2 + 7 ≤ r) :
    Occupied r (shortShape ρ (w u)) 0 (leafPort k X ρ P x i u) := by
  let J := localList (w u) P i
  refine ⟨J.port_local b _ _ q,J.port_meas ..,J.port_bound ..,?_⟩
  simp only [leafPort,LeafTest.port_field _ b b]
  exact (J.cont _).sub continuous_const

lemma leaf_pull (k : ℤ) (X : Samples n) (ρ : ℝ) (P : Fin n → Label)
    (x : Marks w n) (i : Fin n) (u : α) :
    pullTest (shortShape ρ (w u)) (leafPort k X ρ P x i u) = (track k X ρ P x i u).atTime 0 := by
  simp only [leafPort,LeafTest.port_pull,track,clockStep,Int.cast_zero,Pi.single_zero,add_zero]
  rfl

lemma track_increment (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < ρ)
    (P : Fin n → Label) (i : Fin n) (t : x.Approaches H X)
    {s : α → ℕ} (v : tiny H w (fun u => (s u:ℤ))) :
    ∀ᶠ u in H, let A := track k X ρ P x i u
      0 ≤ (innerRP (beta 1 (w u).a) k (fun U => A.atTime 0 U - A.atTime (s u) U)
        (fun U => A.atTime (-(s u:ℤ)) U - A.atTime 0 U)).re := by
  have vn : tiny H w (fun u => -(s u:ℤ)) := by simpa only [neg_one_mul] using v.times (-1)
  let y := nudge x (fun u => -(s u:ℤ))
  filter_upwards [x.time_valid p t,y.time_valid p (nudge_limit h t vn),
    (nudge x (fun u => (s u:ℤ))).time_valid p (nudge_limit h t v),
    (shorter h p (x.thermal t)).eventually (wide_eventually (shorter_pos h p)),
    track_nudge k h p P i t vn] with u a b c wide eq
  change Wide (shortShape ρ (w u)) at wide
  let r := 2*blocks ρ (w u) + 8 - s u
  have room : x.positions X ρ u i 2 + 7 ≤ r ∧ y.positions X ρ u i 2 + 7 ≤ r ∧
      s u + (r+1) = depth ρ (w u) := by
    have m := (c i).2
    rw [Marks.time_index,nudge_index] at m
    have g := (a i).1
    simp only [r,depth,width,Marks.time_index,y,nudge_index]
    omega
  have f := (leaf_occupied k P y i u wide room.2.1).sub (leaf_occupied k P x i u wide room.1)
  refine increment_pos _ (beta_pos (w u)).le k room.2.2 f ?_
  rw [eq,← at_track]
  funext U
  exact congrArg₂ (· - ·) (congrFun (leaf_pull k X ρ P y i u) U)
    (congrFun (leaf_pull k X ρ P x i u) U)

lemma tiny.magnitude {z : α → ℤ} (v : tiny H w z) :
    tiny H w (fun u => ((z u).natAbs:ℤ)) := by
  unfold tiny at *
  have b := v.abs
  rw [abs_zero] at b
  exact b.congr fun u => by
    simp only [Int.natCast_natAbs,Int.cast_abs,abs_mul,abs_of_pos (w u).pos]

theorem track_motion (a : Bounds k) (h : X ∈ separated n) (p : 0 < ρ)
    (P : Fin n → Label) (i : Fin n) (t : x.Approaches H X) {z : α → ℤ} (v : tiny H w z) :
    Tendsto (fun u => rpDistance (beta 1 (w u).a) k ((track k X ρ P x i u).atTime 0)
      ((track k X ρ P x i u).atTime (z u))) H (𝓝 0) := by
  obtain ⟨M,b⟩ := track_bounds a h p P i t v.magnitude
  have s := (deficit_limit (fun u => (beta_pos (w u)).le) b).sqrt
  rw [Real.sqrt_zero] at s
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds s
    (Eventually.of_forall fun _ => Real.sqrt_nonneg _) ?_
  filter_upwards [b (-1),b 0,b 1,track_increment k h.1 p P i t v.magnitude] with u l c r y
  simp only [neg_one_mul,zero_mul,one_mul] at l c r
  have e := half_interval _ (beta_pos (w u)).le k _ l.1 c.1 r.1 y
  apply Real.le_sqrt_of_sq_le
  refine le_trans ?_ e
  rcases Int.natAbs_eq (z u) with d|d
  · exact (congrArg (fun j => rpDistance (beta 1 (w u).a) k ((track k X ρ P x i u).atTime 0)
      ((track k X ρ P x i u).atTime j) ^ 2) d).le.trans (le_add_of_nonneg_right (sq_nonneg _))
  exact (congrArg (fun j => rpDistance (beta 1 (w u).a) k ((track k X ρ P x i u).atTime 0)
    ((track k X ρ P x i u).atTime j) ^ 2) d).le.trans (le_add_of_nonneg_left (sq_nonneg _))

/-- Continuity at one mark for any signed time displacement, with arbitrary
lifts through the seam. Only the chosen mark needs to agree in space. -/
theorem time_motion (a : Bounds k) (h : X ∈ separated n) (p : 0 < ρ)
    (P : Fin n → Label) (i : Fin n) (t : x.Approaches H X) (l : y.Approaches H X)
    (g : ∀ u j, j ≠ 2 → x.loc u i j = y.loc u i j) :
    Tendsto (changeNorm k h.1 p P {i} x y) H (𝓝 0) := by
  let z := fun u => y.tickShift X ρ u i - x.tickShift X ρ u i
  have v : tiny H w z := by
    have b := (y.tick_limit p l i).sub (x.tick_limit p t i)
    rw [sub_self] at b
    exact b.congr fun u => by rw [← mul_sub,← Int.cast_sub]
  refine (track_motion a h p P i t v).congr' ?_
  filter_upwards [x.time_valid p t,y.time_valid p l] with u b c
  have f := front (b i).1 (c i).1 (show y.tickShift X ρ u i = x.tickShift X ρ u i + z u by
    unfold z; omega) (fun j e => (g u j e).symm)
  rw [changeNorm,← at_track,← at_track]
  simp only [track,f,clockStep,Int.cast_zero,Pi.single_zero,add_zero]
  rfl

/-! ## Turn an axial move into a time move -/

lemma empty_change (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < ρ)
    (P : Fin n → Label) (x y : Marks w n) :
    Tendsto (changeNorm k h p P ∅ x y) H (𝓝 0) := by
  refine tendsto_const_nhds.congr fun u => ?_
  simp only [changeNorm,rpDistance,sliceValue,piece,prod_empty,sub_self,normRP,innerRP,
    zero_mul,normalized (beta_pos (w u)).le,Complex.zero_re,Real.sqrt_zero]

def Axial (j : Axis) (x y : Marks w n) :=
  ∀ u i a, a ≠ j → x.loc u i a = y.loc u i a ∧ x.wind u i a = y.wind u i a

lemma time_near (a : Bounds k) (h : X ∈ separated n) (r : Thin X 1 2)
    (p : 0 < ρ) (P : Fin n → Label) (S : Finset (Fin n))
    (t : x.Approaches H X) (l : y.Approaches H X) (g : Axial 2 x y) (j : ℝ) :
    Nearby H k ρ w j (clusterPort k X ρ P S x) (clusterPort k X ρ P S y) := by
  have s : Tendsto (changeNorm k h.1 p P (cluster X S j) x y) H (𝓝 0) := by
    have b := r _ (by_time X S j)
    rcases b.eq_or_lt with c|c
    · obtain ⟨i,e⟩ := card_eq_one.mp c
      rw [e]
      exact time_motion a h p P i t l (fun u z v => (g u i z v).1)
    rw [card_eq_zero.mp (show (cluster X S j).card = 0 by omega)]
    exact empty_change ..
  refine s.congr fun u => ?_
  rw [changeNorm,rpDistance,← port_on_short k h.1 p P S x j u,← port_on_short k h.1 p P S y j u]
  rfl

/-- Stability of the centered reading when motion is parallel to a
direction that separates all limiting marks. -/
def AxisStable (k : ℤ) (j : Axis) : Prop :=
  ∀ {n : ℕ} {X : Samples n}, Thin X 1 j → X ∈ separated n → ∀ P : Fin n → Label,
    ∀ {α : Type} {H : Filter α} {w : α → Mesh 1} {x y : Marks w n},
    x.Approaches H X → y.Approaches H X → Axial j x y →
    Tendsto (fun u => localRead k P (x.obs u) - localRead k P (y.obs u)) H (𝓝 0)

theorem stable_time (a : Bounds k) : AxisStable k 2 := by
  intro n X r h P α H w x y t l g
  rw [tendsto_iff_ultrafilter]
  intro U u
  have tx : x.Approaches (U : Filter α) X := Tendsto.mono_left t u
  have ly : y.Approaches (U : Filter α) X := Tendsto.mono_left l u
  obtain ⟨ρ,p,s⟩ := choose_split (show X.1 ∈ sizes from h.1)
  let D (T : Finset (Fin n)) (u : α) :=
    (∏ i ∈ univ \ T, renormShift k ρ P i (w u)) *
      (borrowed k ρ P T x u - borrowed k ρ P T y u)
  have b (T : Finset (Fin n)) : Tendsto (D T) (U : Filter α) (𝓝 0) := by
    apply (Capped.prod (A:=fun i u => renormShift k ρ P i (w u))
      (univ \ T) (fun i => renorm_cap (H:=U) a h p s P i tx)).small
    have d := all_groups k h.1 p s (x.thermal tx) (port_ready (H:=U) a h p P T tx)
      (port_ready (H:=U) a h p P T ly) (fun i _ => time_near a h r p P T tx ly g i)
    refine d.congr' ?_
    filter_upwards [long_eq k h.1 p P T tx,long_eq k h.1 p P T ly] with i e f
    exact congrArg₂ (· - ·) e f
  have m := tendsto_finsetSum ((univ : Finset (Fin n)).powerset) (fun i _ => b i)
  simp only [sum_const_zero] at m
  refine m.congr fun u => ?_
  rw [exact_recenter k ρ P x,exact_recenter k ρ P y,← sum_sub_distrib]
  exact sum_congr rfl (fun i _ => mul_sub _ _ _)

lemma AxisStable.cycle (a : AxisStable k j) : AxisStable k (cyc j) := by
  intro n X r h P α H w x y t l g
  have u : (turned x).Approaches H (rotateData X) := (rotate_limit X).comp t
  have v : (turned y).Approaches H (rotateData X) := (rotate_limit X).comp l
  have d : Axial j (turned x) (turned y) := fun i l m e => g i l _ (cyc.injective.ne e)
  exact (a r (rotate_separated h) (backLabel ∘ P) u v d).congr fun i =>
    congrArg₂ (· - ·) (rotate_local k P (x.obs i)) (rotate_local k P (y.obs i))

theorem stable_axis (a : Bounds k) (j : Axis) : AxisStable k j := by
  have b : AxisStable k 2 := stable_time a
  have c : AxisStable k 0 := fun r h P => b.cycle r h P
  intro n X r h P α H w x y t l d
  fin_cases j
  · exact c r h P t l d
  · exact c.cycle r h P t l d
  · exact b r h P t l d

/-! ## Mixed pairs of translated singletons -/

lemma pair_thin (i : Fin n) (g : j ≠ 2) (e : Fin m ≃ Bool × (↑({i} : Finset (Fin n))))
    {r : Bool → ℝ} (s : Scatter (fun i => X.2 i j) (r false) (r true)) (L : Period) :
    Thin (shifted X j r e L) 1 j := by
  intro U f
  simp only [shifted,Marks.facePhase,if_neg g,addSide,if_true] at f
  refine card_le_one.mpr fun u a v b => e.injective (Prod.ext ?_ ?_)
  · have w := f u a v b
    cases y : (e u).1 <;> cases z : (e v).1 <;> try rfl
    · rw [y,z] at w; exact False.elim (s _ _ w)
    rw [y,z] at w; exact False.elim (s _ _ w.symm)
  exact Subtype.ext ((mem_singleton.mp (e u).2.property).trans (mem_singleton.mp (e v).2.property).symm)

lemma axial_front (g : j ≠ 2) (d : Axial j x y) (X : Samples n) (ρ : ℝ)
    (u : α) (i : Fin n) (a : Axis) (v : a ≠ j) :
    x.frontNode X ρ u i a = y.frontNode X ρ u i a := by
  have z := d u i 2 (Ne.symm g)
  simp only [Marks.frontNode,onAux,Pi.add_apply,LocalPhase.node,Marks.positions,offsets,
    Marks.tickShift,Marks.clockIndex,z.1,z.2,Pi.sub_apply,(d u i a v).1]

lemma duo_axial (h : X.1 ∈ sizes) (p : 0 < σ) (g : j ≠ 2) (r : Bool → ℝ)
    (e : Fin m ≃ Bool × S) (d : Axial j x y) (z : Marks w n) :
    Axial j (duo x z h p j r e) (duo y z h p j r e) := by
  intro u i a v
  have c : (joined x z h p e u).node i a = (joined y z h p e u).node i a ∧
      (joined x z h p e u).turns i a = (joined y z h p e u).turns i a := by
    cases l : (e i).1
    · simp only [joined,l,chooseMarks,Marks.twinMark,Bool.false_eq_true,if_false,
        Marks.shortWind,axial_front g d X σ u _ a v,(d u (e i).2.val a v).2,and_self]
    simp only [joined,l,chooseMarks,if_true,and_self]
  constructor
  · exact congrArg (· + (LocalPhase.node (auxiliary h p (w u)).sides
      (step (auxiliary h p (w u)) j (r (e i).1)) a)) c.1
  simp only [duo,c.1,c.2]
  rfl

lemma axial_pair (a : Bounds k) (h : X ∈ separated n) (p : 0 < σ)
    (P : Fin n → Label) (i : Fin n) (g : j ≠ 2) (d : Axial j x y)
    {r : Bool → ℝ} (q : ∀ i, 0 ≤ r i) (s : Scatter (fun i => X.2 i j) (r false) (r true))
    {z : Marks w n} (t : x.Approaches H X) (l : y.Approaches H X) (e : z.Approaches H X) :
    Tendsto (fun u => innerRP (beta 1 (w u).a) k
      (fun U => placed k h.1 p P {i} j (r false) x u U - placed k h.1 p P {i} j (r false) y u U)
      (placed k h.1 p P {i} j (r true) z u)) H (𝓝 0) := by
  let D := (Fintype.equivFin (Bool × (↑({i} : Finset (Fin n))))).symm
  have m := stable_axis a j (pair_thin i g D s _)
    (shifted_clear h (singleton_slice X i) j r g D (shorter_pos h.1 p))
    (fun u => P (D u).2.val) (duo_limit h.1 p j q D t e) (duo_limit h.1 p j q D l e)
    (duo_axial h.1 p g r D d z)
  have b := m.const_mul (∏ u ∈ ({i} : Finset (Fin n)), parity 2 (P u))
  rw [mul_zero] at b
  refine b.congr fun u => ?_
  rw [duo_read,duo_read,inner_sub_left _ _ (placed_cont ..) (placed_cont ..) (placed_cont ..),
    paired_read k h.1 p P {i} g r,paired_read k h.1 p P {i} g r,mul_sub]

lemma axial_off (a : Bounds k) (h : X ∈ separated n) (p : 0 < σ)
    (P : Fin n → Label) (i : Fin n) (g : j ≠ 2) (d : Axial j x y)
    {r s : ℝ} (q : 0 ≤ r) (m : 0 ≤ s) (u : Scatter (fun i => X.2 i j) r s)
    (t : x.Approaches H X) (l : y.Approaches H X) :
    Tendsto (fun v => readPair k σ (w v) (change k h.1 p P {i} x y j v r)
      (change k h.1 p P {i} x y j v s)) H (𝓝 0) := by
  let R := fun z : Bool => if z then s else r
  have z {o : Marks w n} (e : o.Approaches H X) :=
    axial_pair a h p P i g d (r:=R) (by intro b; cases b; exact q; exact m) u t l e
  have b := (z t).sub (z l)
  rw [sub_zero] at b
  refine b.congr fun v => ?_
  simp only [readPair,short_change]
  exact (inner_sub_right _ _ (placed_cont k h.1 p P {i} j s x v)
    (placed_cont k h.1 p P {i} j s y v) ((placed_cont k h.1 p P {i} j r x v).sub
    (placed_cont k h.1 p P {i} j r y v))).symm

/-- The change of reference mean is the same on both sides of a
single-field difference. It cancels before any estimate is used. -/
lemma lateral_single (k : ℤ) (h : X.1 ∈ sizes) (p : 0 < ρ) (σ : ℝ)
    (P : Fin n → Label) (i : Fin n) (x y : Marks w n) (u : α) :
    lateral k X ρ σ P {i} x y u = diff k h p P x y u {i} := by
  funext U
  simp only [lateral,foreign,prod_singleton,adjust (X:=X) k h p σ P,add_sub_add_right_eq_sub,
    diff,sliceValue,piece,Marks.twinMark,Bool.false_eq_true,if_false]
  rfl

theorem space_motion (a : Bounds k) (h : X ∈ separated n) (p : 0 < ρ)
    (P : Fin n → Label) (i : Fin n) (g : j ≠ 2) (d : Axial j x y)
    (t : x.Approaches H X) (l : y.Approaches H X) :
    Tendsto (changeNorm k h.1 p P {i} x y) H (𝓝 0) := by
  let σ := ρ / 2
  have b : 0 < σ := half_pos p
  have q : σ < ρ := half_lt_self p
  obtain ⟨C,m⟩ := cheap a h (singleton_slice X i) b P g t l
  unfold changeNorm rpDistance normRP
  conv_rhs => rw [← Real.sqrt_zero]
  apply Filter.Tendsto.sqrt
  apply shrink (C:=C) h.1 b q k (x.thermal t)
  intro N
  obtain ⟨r,y',z⟩ := scatter (fun i => X.2 i j) N
  refine ⟨fun u e => change k h.1 b P {i} x y j u (r e),?_,?_⟩
  · exact fun e f v => axial_off a h b P i g d (y' f) (y' e) (z f e v.symm) t l
  filter_upwards [m,long_change k h.1 b q P {i} g t l] with u e r'
  intro f
  refine ⟨(e _).1,(e _).2,?_⟩
  have eq := r' (r f)
  dsimp only at eq
  rw [lateral_single k h.1 p] at eq
  exact congrArg Complex.re eq

/-! ## Telescope the three coordinate moves, including the lifts -/

def splice (x y : Marks w n) (J : Finset Axis) : Marks w n where
  loc u i j := if j ∈ J then x.loc u i j else y.loc u i j
  wind u i j := if j ∈ J then x.wind u i j else y.wind u i j

lemma splice_limit (t : x.Approaches H X) (l : y.Approaches H X) (J : Finset Axis) :
    (splice x y J).Approaches H X := by
  have b := tendsto_comap_iff.mp (x.thermal t)
  refine tendsto_comap_iff.mpr (b.fst_nhds.prodMk_nhds (b.snd_nhds.prodMk_nhds
    (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_)))
  by_cases q : j ∈ J
  · simpa only [splice,if_pos q,Marks.obs] using x.sample_at t i j
  simpa only [splice,if_neg q,Marks.obs] using y.sample_at l i j

/-- Single-field continuity is a consequence of the bounds alone. -/
theorem single_motion (a : Bounds k) : Motion k 1 := by
  intro n X h ρ p P S _ b α H w x y t l
  rcases b.eq_or_lt with c|c
  · obtain ⟨i,rfl⟩ := card_eq_one.mp c
    have step (J : Finset Axis) :
        Tendsto (changeNorm k h.1 p P {i} (splice x y J) y) H (𝓝 0) := by
      induction J using Finset.induction_on with
      | empty =>
        have z : splice x y ∅ = y := by simp [splice]
        rw [z]
        exact time_motion a h p P i l l (fun _ _ _ => rfl)
      | @insert j J _ ih =>
        have d : Axial j (splice x y (insert j J)) (splice x y J) := by
          intro u i e f
          simp [splice,f]
        have m := splice_limit t l (insert j J)
        have v := splice_limit t l J
        refine link_changes k h.1 p P {i} m v l ?_ ih
        by_cases g : j = 2
        · subst j
          exact time_motion a h p P i m v (fun u z e => (d u i z e).1)
        exact space_motion a h p P i g d m v
    have z : splice x y univ = x := by simp [splice]
    exact z ▸ step univ
  rw [card_eq_zero.mp (show S.card = 0 by omega)]
  exact empty_change ..

theorem bounds_iff_one_move (k : ℤ) : Bounds k ↔ OneMove k := by
  rw [compactness_test]
  exact ⟨fun a => ⟨a,single_motion a⟩,And.left⟩

theorem bounds_iff_control (k : ℤ) : Bounds k ↔ SliceControl k := by
  rw [bounds_iff_one_move,one_move_iff]

theorem bounds_iff_precompact (k : ℤ) : Bounds k ↔ Precompact k := by
  rw [precompact_iff,bounds_iff_one_move]

theorem physical_of_bounds (k : ℤ) : PhysicalCompact k ↔ Bounds k.natAbs := by
  rw [physical_iff,bounds_iff_one_move]

variable {δ η : ℝ} {B : Set Period} {D : ∀ n, Set (Locations n)} {F : ℝ → Prescription}

/-- The only inputs are reflected bounds and convergence on the prescribed samples. -/
theorem construction_of_bounds (k : ℤ) {g R : ℝ} (u : 0 < g) (v : 0 < R)
    (b : BoxList B) (f : SampleLists D) (p : 0 < δ) :
    FixedTorusLimit g k R ↔ Bounds k.natAbs ∧ ScheduledLimits k.natAbs δ B D := by
  rw [scheduled_target k u v b f p,bounds_iff_one_move]

theorem current_of_bounds (k : ℤ) {g R : ℝ} (u : 0 < g) (v : 0 < R)
    (h : k ≠ 0) (b : BoxList B) (f : SampleLists D) (p : 0 < δ)
    (t : 0 < η) (y : 8 < η * r) (m : Jet.Tested η r k.natAbs δ B F) :
    FixedTorusLimit g k R ↔ Bounds k.natAbs ∧ Jet.Settled k.natAbs δ F B D := by
  rw [Jet.fixed_torus k u v h b f p t y m,bounds_iff_one_move]

end YMCS.Marked.XJ.Match.Cross.Gram
end
