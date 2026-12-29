import CrossPropagation

/-!
# One time lag for each single-label test

The exact half-period reading controls small displacements by
Cauchy–Schwarz on the reflected path. The reflected midpoint has
one endpoint at the prescribed tick and the other in a bounded family.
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

variable {v R : α → ℝ} {B : Label → Prop}

def middleTick (x : Marks w n) (X : Samples n) (ρ : ℝ) (i : Fin n) (u : α) : ℤ :=
  (blocks ρ (w u):ℤ) + 1 - x.tickShift X ρ u i

lemma middle_tiny (r : 0 < ρ) (t : x.Approaches H X) (i : Fin n) :
    tiny H w (middleTick x X ρ i) := by
  have e := x.thermal t
  have a := ((block_limit r e).add ((spacing X.1).comp e)).sub (x.tick_limit r t i)
  rw [add_zero,sub_self] at a
  refine a.congr fun u => ?_
  simp only [Function.comp_apply,middleTick,Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_one]
  ring

lemma middle_site (x : Marks w n) (X : Samples n) (ρ : ℝ) (i : Fin n) (u : α) :
    (nudge x (middleTick x X ρ i)).frontNode X ρ u i 2 =
      (↑(blocks ρ (w u)+4:ℕ) : ZMod (shortShape ρ (w u) 2).val) := by
  have b := blocks_pos ρ (w u)
  have l : (nudge x (middleTick x X ρ i)).positions X ρ u i 2 = blocks ρ (w u)+1 := by
    rw [Marks.time_index,nudge_index,middleTick]
    omega
  rw [Marks.frontNode]
  have t := aux_time ρ (w u) _ (l.trans_le (by omega))
  rw [l] at t
  exact (ZMod.natCast_zmod_val _).symm.trans (congrArg Nat.cast t)

lemma equal_time_norm (k : ℤ) (p : Label) (o : Mesh 1)
    (x y : Site o.sides) (d : x 2 = y 2) :
    normRP (beta 1 o.a) k (localQ o.a (beta 1 o.a) k p x) =
      normRP (beta 1 o.a) k (localQ o.a (beta 1 o.a) k p y) := by
  let F := localQ o.a (beta 1 o.a) k p y
  have l : Continuous F := ((Y_continuous ..).sub continuous_const).div_const _
  have m : localQ o.a (beta 1 o.a) k p x = place (x-y) F := by
    funext U
    exact (congrArg (fun z => localQ o.a (beta 1 o.a) k p z U) (add_sub_cancel y x).symm).trans
      (q_move o (x-y) k p y U)
  have e : (x-y) 2 = 0 := by simp [d]
  rw [m,normRP,place_fixed _ e l]
  rfl

def diameterAmp (k : ℤ) (p : Label) (o : Mesh 1) :=
  normRP (beta 1 o.a) k (localQ o.a (beta 1 o.a) k p (pole o))

lemma diameter_eq (k : ℤ) (R : α → ℝ) (h : X.1 ∈ sizes) (r : 0 < ρ)
    (p : Label) (x : Marks w n) (i : Fin n) (u : α) :
    amplitude k R h r p {i} (nudge x (middleTick x X ρ i)) u =
      |R u| * diameterAmp k p (auxiliary h r (w u)) := by
  let y := nudge x (middleTick x X ρ i)
  let o := auxiliary h r (w u)
  have a : sliceValue k h r (fun _ => p) {i} y false u =
      localQ o.a (beta 1 o.a) k p (y.frontNode X ρ u i) := by
    funext U
    simp only [sliceValue,Match.piece,prod_singleton,Marks.twinMark,Bool.false_eq_true,if_false]
    rfl
  have d : y.frontNode X ρ u i 2 = pole o 2 := by
    have e : (o.sides 2).val / 4 = blocks ρ (w u)+4 := by
      change (shortShape ρ (w u) 2).val / 4 = _
      have e : (shortShape ρ (w u) 2).val = 2*width (blocks ρ (w u)) := paired_time ..
      unfold width at e
      omega
    exact (middle_site x X ρ i u).trans (congrArg (Nat.cast : ℕ → ZMod (o.sides 2).val) e.symm)
  rw [amplitude,card_singleton,pow_one,a]
  exact congrArg (|R u| * ·) (equal_time_norm k p o _ _ d)

lemma amplitude_midpoint (k : ℤ) (R : α → ℝ) (h : X.1 ∈ sizes) (r : 0 < ρ)
    (p : Label) (t : x.Approaches H X) (i : Fin n) {d : α → ℤ} (f : tiny H w d) :
    ∀ᶠ u in H, amplitude k R h r p {i} x u ^ 2 ≤
      amplitude k R h r p {i} (nudge x d) u * amplitude k R h r p {i} (nudge x (-d)) u := by
  have l : tiny H w (-d) := by
    have a := f.times (-1)
    simpa only [neg_one_mul,Pi.neg_def] using a
  let P := fun _ : Fin n => p
  filter_upwards [slice_early k h r P {i} t,slice_early k h r P {i} (nudge_limit h t f),
    slice_early k h r P {i} (nudge_limit h t l),track_nudge k h r P i t f,
    track_nudge k h r P i t l] with u a b c q z
  have y := (track k X ρ P x i u).move (beta 1 (w u).a) k 0 0 (d u) ((-d) u)
    (by simp)
  rw [at_track k h r,q,z] at y
  have s := rp_schwarz (beta_pos (w u)).le k b c
  erw [← y] at s
  unfold amplitude
  rw [mul_pow,mul_mul_mul_comm,← sq]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (a.square (beta_pos (w u)).le k).trans_le ((Complex.re_le_norm _).trans s)


def NullDiameters (k : ℤ) (H : Filter α) (v R : α → ℝ) (B : Label → Prop) :=
  ∀ {p : Label}, B p → ∀ {L : Period} (h : L ∈ sizes) {ρ : ℝ} (r : 0 < ρ)
    {w : α → Mesh 1}, AtSpacing v w → Tendsto w H (approach thermalNode L) →
    Tendsto (fun u => |R u| * diameterAmp k p (auxiliary h r (w u))) H (𝓝 0)

theorem singles_to_diameters (a : NullSingles k H v R B) : NullDiameters k H v R B := by
  intro p z L h ρ r w g t
  let X := singlePoint L
  have j : X ∈ separated 1 := one_clear h
  let x := Marks.model w X
  have d : x.Approaches H X := Marks.model_limit j.1 t
  have m := a z j r g (nudge_limit j.1 d (middle_tiny r d 0)) 0
  exact m.congr (diameter_eq k R j.1 r p x 0)

theorem diameters_to_singles (a : WordBudget k H v R B) (b : NullDiameters k H v R B) :
    NullSingles k H v R B := by
  intro n X p z h ρ r w x g t i
  let d := middleTick x X ρ i
  have f : tiny H w d := middle_tiny r t i
  have l : tiny H w (-d) := by simpa only [neg_one_mul,Pi.neg_def] using f.times (-1)
  obtain ⟨C,c⟩ := amplitude_cap a z h r (singleton_slice X i) g (nudge_limit h.1 t l)
  have y := (b z h.1 r g (x.thermal t)).mul_const C
  rw [zero_mul] at y
  have m := y.sqrt
  rw [Real.sqrt_zero] at m
  refine squeeze_zero' (Eventually.of_forall fun _ => by unfold amplitude normRP; positivity) ?_ m
  filter_upwards [amplitude_midpoint k R h.1 r p t i f,c] with u s e
  apply Real.le_sqrt_of_sq_le
  refine s.trans ?_
  rw [diameter_eq]
  exact mul_le_mul_of_nonneg_left e (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))

theorem null_single_iff (a : WordBudget k H v R B) :
    NullSingles k H v R B ↔ NullDiameters k H v R B :=
  ⟨singles_to_diameters,diameters_to_singles a⟩


def pairAtPole (o : Mesh 1) : Observation 1 2 :=
  ⟨o,![pole o,reflectSite (pole o)],fun _ _ => 0⟩

lemma diameter_lag (ρ : ℝ) (o : Mesh 1) :
    let N := (shortShape ρ o 2).val
    let a : Site (shortShape ρ o) := fun i => ↑((shortShape ρ o i).val / 4)
    (reflectSite a 2).val = (a 2).val + N / 2 := by
  intro N a
  have e : N = 2*width (blocks ρ o) := paired_time ..
  unfold width at e
  have z : (a 2).val = N / 4 := ZMod.val_natCast_of_lt (by omega : N/4 < N)
  have v : (reflectSite a 2).val + ((a 2).val+1) = N := reflected_val a
  omega

lemma diameter_inner (k : ℤ) (p : Label) (o : Mesh 1) :
    let F := localQ o.a (beta 1 o.a) k p (pole o)
    innerRP (beta 1 o.a) k F F = parity 2 p * localRead k (fun _ => p) (pairAtPole o) := by
  dsimp only
  rw [innerRP,localRead,prodMean,← expect_factor]
  apply congrArg (expectation _ _)
  funext U
  simp only [local_mirror,Fin.prod_univ_two,pairAtPole,Matrix.cons_val_zero,
    Matrix.cons_val_one,mul_left_comm]

lemma diameter_norm (k : ℤ) (p : Label) (h : L ∈ sizes) (r : 0 < ρ) (o : Mesh 1) :
    diameterAmp k p (auxiliary h r o)^2 =
      ‖localRead k (fun _ => p) (pairAtPole (auxiliary h r o))‖ := by
  let y := auxiliary h r o
  have m : LinkRP.margin (2*blocks ρ o+8) 2 (pole y) := by
    have e : (y.sides 2).val = 2*width (blocks ρ o) :=
      show (shortShape ρ o 2).val = _ from paired_time ..
    unfold width at e
    unfold LinkRP.margin pole
    rw [ZMod.val_natCast_of_lt (by omega)]
    omega
  have a := early_center (beta 1 o.a) k
    ((LeafTest.curvature o.a (beta 1 o.a) p).supported (edge_cut ρ o) m)
  change Early _ ((LeafTest.curvature o.a (beta 1 o.a) p).centered _ _ _) at a
  rw [LeafTest.curvature_eq] at a
  have q : ‖parity 2 p‖ = 1 := by unfold parity; split <;> simp
  erw [diameterAmp,a.square (beta_pos o).le k,← pos_real_norm (a.pos (beta_pos o).le k),
    diameter_inner k p y,norm_mul,q,one_mul]


def PoleTest (k : ℤ) (H : Filter α) (v R : α → ℝ) (B : Label → Prop) :=
  ∀ {p : Label}, B p → ∀ {L : Period} (h : L ∈ sizes) {ρ : ℝ} (r : 0 < ρ)
    {w : α → Mesh 1}, AtSpacing v w → Tendsto w H (approach thermalNode L) →
    Tendsto (fun u => (R u:ℂ)^2 *
      localRead k (fun _ => p) (pairAtPole (auxiliary h r (w u)))) H (𝓝 0)

theorem pole_test_iff (k : ℤ) (H : Filter α) (v R : α → ℝ) (B : Label → Prop) :
    PoleTest k H v R B ↔ NullDiameters k H v R B := by
  have e (p : Label) {L : Period} (h : L ∈ sizes) {ρ : ℝ} (r : 0 < ρ) (w : α → Mesh 1) (u : α) :
      ‖(R u:ℂ)^2 * localRead k (fun _ => p) (pairAtPole (auxiliary h r (w u)))‖ =
        (|R u| * diameterAmp k p (auxiliary h r (w u)))^2 := by
    rw [mul_pow,diameter_norm,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  constructor
  · intro a p z L h ρ r w f t
    have m := (a z h r f t).norm.sqrt
    rw [norm_zero,Real.sqrt_zero] at m
    refine m.congr fun u => ?_
    rw [e,Real.sqrt_sq (by unfold diameterAmp normRP; positivity)]
  intro a p z L h ρ r w f t
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have m := (a z h r f t).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at m
  exact m.congr fun u => (e p h r w u).symm

def Invisible (k : ℤ) (H : Filter α) (v R : α → ℝ) (B : Label → Prop) :=
  ∀ {n : ℕ} {X : Samples n}, X ∈ separated n → ∀ P : Fin n → Label,
    ∀ {w : α → Mesh 1} {x : Marks w n}, AtSpacing v w → x.Approaches H X →
      ∀ i : Fin n, B (P i) → Tendsto (scaledWord k (fun u _ => R u) P x) H (𝓝 0)

lemma invisible_singles (a : Invisible k H v R B) : NullSingles k H v R B := by
  intro n X p z h ρ r w x g t i
  let S : Finset (Fin n) := {i}
  let E := (Fintype.equivFin (Bool × S)).symm
  let y : Marks (fun u => auxiliary h.1 r (w u)) (Fintype.card (Bool × S)) :=
    ⟨fun u => (joined x x h.1 r E u).node,fun u => (joined x x h.1 r E u).turns⟩
  have b := doubled_clear (shorter_pos h.1 r) (projected h (singleton_slice X i)) E
  have m := a b (fun _ => p) (x:=y) (fun j => g j) (joined_limit h.1 r E t t)
    (E.symm (false,⟨i,mem_singleton_self _⟩)) z
  rw [single_word_eq] at m
  have u := m.const_mul (∏ _j ∈ S, parity 2 p)
  rw [mul_zero] at u
  refine (amplitude_iff k R h.1 r p S t).mpr (u.congr fun j => ?_)
  exact (single_gram_join k R h.1 r p x E j).symm

theorem pole_iff_invisible (a : WordBudget k H v R (fun _ => True))
    (y : ∀ p, B p → B (backLabel p)) :
    PoleTest k H v R B ↔ Invisible k H v R B := by
  rw [pole_test_iff]
  have d : WordBudget k H v R B := fun _ h _ _ g t => a trivial h g t
  refine ⟨fun b => ?_,fun b => singles_to_diameters (invisible_singles b)⟩
  intro n X h P w x g t i z
  exact sector_null a (diameters_to_singles d b) y h P g t i z


lemma microscopic_budget (k : ℤ) (H : Filter α) (v : α → ℝ) :
    WordBudget k H v (fun i => v i ^ 3) (fun _ => True) := by
  intro n X p _ h w x g t
  have a := raw_cap k p h.1 t
  have e : (fun i => rawWord k p (x.obs i)) = singleWord k (fun i => v i ^ 3) p x := by
    funext i
    simp only [rawWord,Marks.obs,g i,singleWord,Complex.ofReal_pow,← pow_mul]
  rwa [← e]

lemma physical_budget (a : Bounds k) (H : Filter α) (v : α → ℝ) :
    WordBudget k H v (fun _ => 1) (fun _ => True) := by
  intro n X p _ h w x _ t
  obtain ⟨C,c⟩ := cap_family (k:=k) (P:=fun _ => p) h.1 t (fun r _ s => a h r _ s t)
  refine ⟨C,?_⟩
  filter_upwards [c] with u y
  simpa only [singleWord,Complex.ofReal_one,one_pow,one_mul] using y

theorem physical_null_iff (a : Bounds k) (H : Filter α) (v : α → ℝ)
    (y : ∀ p, B p → B (backLabel p)) :
    PoleTest k H v (fun _ => 1) B ↔ Invisible k H v (fun _ => 1) B :=
  pole_iff_invisible (physical_budget a H v) y

end YMCS.Marked.XJ.Match.Cross.Gram.Board
