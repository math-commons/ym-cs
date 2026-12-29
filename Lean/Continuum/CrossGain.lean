import CrossWard

/-!
# Reflected Ward bounds and exact determinant insertions
See `all_directions`, `error_bound` and `Jet.fixed_torus`. The endpoint
estimate concerns unscaled fields. The physical cancellation is open.
-/

/-! ## Flip -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

/-- Anchor of a reflected oriented bond. A reversed temporal bond
has initial point one step behind the image of the original vertex. -/
def anchor (x : Site N) (i : Axis) :=
  if i = 2 then reflectSite x - Pi.single 2 1 else reflectSite x

lemma anchor_time (x : Site N) (i : Axis) :
    anchor x i 2 = -x 2 - 1 - (if i = 2 then 1 else 0) := by
  by_cases a : i = 2 <;> simp [anchor,a,time_read]

lemma anchor_space (x : Site N) (i : Axis) (h : j ≠ 2) : anchor x i j = x j := by
  unfold anchor
  split <;> simp [h,reflectSite,rev,Half.mirror]

lemma anchor_twice (x : Site N) (i : Axis) : anchor (anchor x i) i = x := by
  funext j
  by_cases a : j = 2
  · subst j; rw [anchor_time,anchor_time]; abel
  rw [anchor_space _ _ a,anchor_space _ _ a]

lemma at_anchor (U : Field N) (x : Site N) (i : Axis) :
    reflectField U (x,i) = if i = 2 then (U (anchor x i,i))⁻¹ else U (anchor x i,i) := by
  by_cases a : i = 2
  · subst i; simp only [LinkRP.time,anchor,if_true]
  simp only [LinkRP.space _ _ a,anchor,if_neg a]

lemma twice (U : Field N) : reflectField (reflectField U) = U := by
  funext ⟨x,i⟩
  simp only [at_anchor,anchor_twice]
  split <;> simp

lemma outside_turn (h : Outside pillar P) : Outside pillar (P ∘ reflectField) := by
  intro U V k
  apply h
  rintro ⟨x,i⟩ n
  have f : ¬ pillar (anchor x i,i) := by
    simpa only [pillar,sourceBand,anchor_space _ _ (by decide : (0:Axis) ≠ 2),
      anchor_space _ _ (by decide : (1:Axis) ≠ 2)] using n
  rw [at_anchor,at_anchor,k _ f]

lemma reflect_actor (U : Field N) : actor 2 0 true U = reflectField U := by
  rw [actor_flip,Function.comp_apply,Function.comp_apply]
  have h : stepBy N 2 0 = 0 := by simp [stepBy]
  have e : slide (0 : Site N) U = U := by funext z; simp [slide,addr]
  rw [h,e]
  rfl

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Slide -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

lemma move_side {v : Site N} (h : v 2 = 0) (U : Field N) :
    reflectField (slide v U) = slide v (reflectField U) := by
  have g (x : Site N) (i : Axis) : anchor (x+v) i = anchor x i + v := by
    funext j
    by_cases e : j = 2
    · subst j; simp only [anchor_time,Pi.add_apply,h,add_zero]
    simp only [anchor_space _ _ e,Pi.add_apply]
  funext ⟨x,i⟩
  rw [at_anchor]
  change (if i = 2 then (U (anchor x i+v,i))⁻¹ else U (anchor x i+v,i)) = reflectField U (x+v,i)
  rw [at_anchor,g]

lemma side_norm (A : LeafTest) (β : ℝ) (k : ℤ) (h : x 2 = y 2) :
    normRP β k (A.value x) = normRP β k (A.value y) := by
  have e : (y-x) 2 = 0 := by rw [Pi.sub_apply,h,sub_self]
  rw [normRP,normRP,innerRP,innerRP,
    same_expectation (slide_law (y-x)) (fun U => density_slide _ U β k) _
      (inner_cont (A.cont x) (A.cont x))]
  simp only [move_side e,A.shift,add_sub_cancel]

def stream (A : LeafTest) (x : Site N) : Path N where
  atTime t := A.value (x + clockStep N t)
  cont _ := A.cont _
  cov t s U := by rw [A.shift,clock_add,add_assoc]

def sparse (h : 0 < n) : Window (Fin n) where
  offset j := 8*(j.val:ℤ)-4*((n:ℤ)-1)
  mass _ := (n:ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  flip := Fin.revPerm
  rev i := by simp only [Fin.revPerm_apply,Fin.val_rev];omega
  even _ := rfl

lemma fits (h : 0 < n) : (sparse h).fits (8*(n:ℤ)) := by
  intro j; simp only [sparse];omega

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Clear -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

open Torus.Vacuum.Forest (hit hit_off)
variable {l : ℕ}

/-- All the windows, including the boundary bonds of their seven-site
tiles, fit strictly in the first half of the time circle. -/
def First (N : Shape) (n l : ℕ) := 2*(16*n+l) ≤ (N 2).val

lemma stamp (N : Shape) (u : Fin n) {l : ℕ} (t : Tile)
    (h : First N n l) :
    ((Shell.offset (post N u l) (centerOffset t)) 2).val =
      16*u.val+l+(t 2).val := by
  have q : 16*u.val+l+(t 2).val < (N 2).val := by unfold First at h; have := (t 2).isLt;omega
  have a : (Shell.offset (post N u l) (centerOffset t)) 2 =
      ((16*u.val+l+(t 2).val:ℕ) : ZMod (N 2).val) := by
    simp [Shell.offset,post,clockStep,pivot,centerOffset]
    ring
  rw [a,ZMod.val_natCast,Nat.mod_eq_of_lt q]

lemma stamp_site (u : Fin n) (h : First N n l) :
    (post N u l 2).val = 16*u.val+l+3 := by
  have v := stamp N u (fun _ => 3) h
  simp [Shell.offset,centerOffset] at v
  exact v

lemma disjoint (w : Wide N) (i : Axis) (h : First N n l)
    (u v : Fin n) (ne : u ≠ v) : Clear (post N u l) i (post N v l) := by
  apply outside_tile w
  intro t z
  have k := stamp N v t h
  rw [z,stamp_site u h] at k
  have := (t 2).isLt
  omega

lemma cross_clear (h : First N n l) (u v : Fin n) (t : Tile) (j : Axis) :
    anchor (Shell.offset (post N v l) (centerOffset t)) j ≠ post N u l := by
  let x := Shell.offset (post N v l) (centerOffset t)
  let y := post N u l
  intro p
  let a : ℕ := if j = 2 then 1 else 0
  have z : (((x 2).val + 1 + a + (y 2).val : ℕ) : ZMod (N 2).val) = 0 := by
    have e := congrFun p 2
    rw [anchor_time] at e
    change -x 2 - 1 - _ = y 2 at e
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val,← e]
    simp only [a,Nat.cast_one,Nat.cast_ite,Nat.cast_zero]
    abel
  have b : a ≤ 1 := by unfold a; split <;> decide
  have i₀ := stamp N v t h
  have j₀ := stamp_site u h
  change (x 2).val = _ at i₀
  change (y 2).val = _ at j₀
  have := (t 2).isLt
  unfold First at h
  exact (not_le.mpr (show (x 2).val + 1 + a + (y 2).val < (N 2).val by omega))
    (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff ..).mp z))

lemma one_fixed (w : Wide N) (h : First N n l) (β T : ℝ) (d : Spec)
    (u v : Fin n) (i : Axis) :
    Off (post N u l) i ((limitedR β T d (post N v l) i) ∘ reflectField) := by
  intro g U
  simp only [Function.comp_apply]
  apply dep_limit
  intro j z
  let y := post N v l
  let f := fun _ : Fin 1 => y
  have b (W : Field N) : blades W y j z = blades (model 0 (extractLinks f W)) 0 j z := by
    have r := align_leaf (tile_single w y) (extractLinks f W) W 0 (j+1) (j+2) z.1 z.2
    rw [paste_extract] at r
    exact r
  have a : extractLinks f (reflectField (hit (post N u l,i) g U)) =
      extractLinks f (reflectField U) := by
    funext q
    let x := Shell.offset y (centerOffset q.1.2)
    let s := q.2
    have n₀ : (anchor x s,s) ≠ (post N u l,i) :=
      fun e => cross_clear h u v q.1.2 s (congrArg Prod.fst e)
    change reflectField _ (x,s) = reflectField _ (x,s)
    rw [at_anchor,at_anchor,hit_off n₀ g U]
  rw [b,b (reflectField U),a]

lemma mirror_fixed (w : Wide N) (h : First N n l) (β T : ℝ) (d : Spec)
    (u : Fin n) (i : Axis) :
    Off (post N u l) i ((Full.samples β T d n i l) ∘ reflectField) := by
  intro g U
  simp only [Function.comp_apply,Full.samples,Full.line]
  exact sum_congr rfl fun v _ => one_fixed w h β T d u v i g U

lemma turn_weight (p : Continuous P) (q : Continuous Q) (β : ℝ) :
    Ward.weigh (density0 β (P ∘ reflectField)) Q =
      Ward.weigh (density0 β P) (Q ∘ reflectField) := by
  have e := pure_move 2 0 true β (show Continuous (fun U => P U * Q (reflectField U))
    from p.mul (q.comp reflect_cont))
  simpa only [Ward.weigh,density0,Function.comp_apply,mul_assoc,reflect_actor,twice] using e

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Posts -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

def middle (N : Shape) (n s : ℕ) := pivot N + clockStep N ((s:ℤ)+8*((n:ℤ)-1))

def bar (A : LeafTest) (n s : ℕ) (U : Field N) :=
  ((n:ℂ)⁻¹) * ∑ j : Fin n, A.value (post N j s) U

lemma at_post (N : Shape) (f : 0 < n) (s : ℕ) (j : Fin n) :
    middle N n s + clockStep N (2*(sparse f).offset j) = post N j s := by
  unfold middle post
  rw [add_assoc,← clock_add]
  simp only [sparse]
  congr 2;omega

lemma spread (A : LeafTest) (f : 0 < n) (s : ℕ) :
    (sparse f).smear (stream A (middle N n s)) 0 = bar (N:=N) A n s := by
  funext U
  simp only [Window.smear,Match.weigh,stream,zero_add,at_post]
  simp only [bar,sparse,Complex.ofReal_inv,Complex.ofReal_natCast,mul_sum]

lemma place (e : Cut N r) (m : LinkRP.margin r (16*n) x) (f : 0 < n) :
    ∃ s, First N n s ∧ middle N n s 2 = x 2 := by
  let s := (x 2).val+5-8*n
  refine ⟨s,?_,?_⟩
  · unfold First s;unfold LinkRP.margin at m; unfold Cut at e;omega
  have a : (s:ℤ)+8*((n:ℤ)-1) = ((x 2).val:ℤ)-3 := by
    unfold s; unfold LinkRP.margin at m;omega
  rw [middle,a,Pi.add_apply,clockStep,Pi.single_eq_same,Int.cast_sub,
    Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_ofNat]
  change (↑(3:ℕ):ZMod (N 2).val) + _ = _
  rw [Nat.cast_ofNat]
  abel

theorem dominate (e : Cut N r) (m : LinkRP.margin r (16*n) x) (f : 0 < n)
    (b : 0 ≤ β) (k : ℤ) :
    ∃ s, First N n s ∧ ∀ A : LeafTest, Early e (bar A n s) ∧
      normRP β k (A.value x) ≤ normRP β k (bar (N:=N) A n s) := by
  obtain ⟨s,z,v⟩ := place e m f
  refine ⟨s,z,fun A => ?_⟩
  have h : LinkRP.margin r (8*n+2) (middle N n s) := by
    unfold LinkRP.margin at m ⊢;rw [v];omega
  have p : (stream A (middle N n s)).Safe e 0 ((8*n:ℕ):ℤ) :=
    fun _ j l => A.supported e (room_of_margin e h _ j l)
  have a : (sparse f).fits ((8*n:ℕ):ℤ) := by push_cast; exact fits f
  rw [← spread A f s]
  refine ⟨(sparse f).early p a,?_⟩
  rw [side_norm A β k v.symm]
  simpa only [stream,clock_zero,add_zero] using (sparse f).dominate b k p a

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Diag -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

open Ward.Full
variable {ι : Type} {p : ι → Site N}

/-- Only the same-site terms in the square of a line sum. -/
def squares (β T : ℝ) (d : Spec) (i : Axis) (p : ι → Site N) (s : Finset ι)
    (U : Field N) := ∑ j ∈ s, (limitedR β T d (p j) i U)^2

lemma squares_ct (β T : ℝ) (d : Spec) (i : Axis) (p : ι → Site N) (s : Finset ι) :
    Continuous (squares β T d i p s) :=
  continuous_finsetSum _ (fun _ _ => (lim_ct ..).pow 2)

/-- A polynomial compensation avoids a supremum bound for the variance.
All the off-diagonal terms are killed before passing to the signed law. -/
lemma diagonal (w : Regular N) (b : 0 < β) (t : 0 < T) (d : Spec)
    (v : Continuous P) (e : ∀ j k, j ≠ k → Clear (p j) i (p k))
    (f : ∀ j, Off (p j) i P) (s : Finset ι) :
    Ward.weigh (density0 β P) (fun U => Full.line β T d i p s U ^ 2) =
    Ward.weigh (density0 β P) (squares β T d i p s) := by
  have a : Continuous (density0 β P) := density_cont v β
  induction s using Finset.induction_on with
  | empty => simp [Full.line,squares,Ward.weigh]
  | @insert z s h ih =>
    let X := Full.line β T d i p s
    let Y := limitedR β T d (p z) i
    have c : Continuous X := line_cont w ..
    have y : Continuous Y := lim_ct ..
    have r : (fun U => Full.line β T d i p (insert z s) U ^ 2) =
        fun U => (Y U^2 + X U^2) + 2*(X U * Y U) := by
      funext U
      simp only [X,Y,Full.line,sum_insert h];ring
    have q : squares β T d i p (insert z s) = fun U => Y U^2 + squares β T d i p s U := by
      funext U; simp only [Y,squares,sum_insert h]
    have g : Ward.weigh (density0 β P) (fun U => X U * Y U) = 0 :=
      wt_cross w b t d v (f z) c
        (line_fixed (fun j r => e z j (fun u => h (u.symm ▸ r))) β T d i)
    rw [r,q,weigh_add a (by fun_prop) (by fun_prop),weigh_scale,g,mul_zero,add_zero,
      weigh_add a (by fun_prop) (by fun_prop),weigh_add a (by fun_prop) (squares_ct ..)]
    exact congrArg (_ + ·) ih

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Mirror -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

def mirrorIndex (m : ℕ) (z : Chart.Index) (i : Axis) : Chart.Index :=
  fun a => if a = 2 then
    ((-(z 2 : ZMod m) - 1 - (if i = 2 then 1 else 0)) : ZMod m).val else z a

def reflected (m : ℕ) (U : Input) : Input :=
  fun z => if z.2 = 2 then (U (mirrorIndex m z.1 z.2,z.2))⁻¹
    else U (mirrorIndex m z.1 z.2,z.2)

lemma reflected_cont (m : ℕ) : Continuous (reflected m) := by
  apply continuous_pi
  intro z
  unfold reflected
  split <;> fun_prop

lemma mirrored (h : m = (N 2).val) (U : Field N) :
    reflected m (input U) = input (reflectField U) := by
  subst m
  funext ⟨z,i⟩
  let x : Site N := fun j => (z j : ZMod (N j).val)
  have f : (fun j => (mirrorIndex (N 2).val z i j : ZMod (N j).val)) = anchor x i := by
    funext j
    by_cases a : j = 2
    · subst j; simp only [mirrorIndex,if_true,ZMod.natCast_zmod_val,anchor_time,x]
    rw [anchor_space _ _ a]
    simp only [mirrorIndex,if_neg a,x]
  simp only [reflected,input,f,at_anchor]
  rfl

lemma reflect_block {a : Axis} (e : a ≠ 2) (m : ℕ) (U V : Input)
    (g : ∀ (y : Chart.Index) (j : Axis), y a ≤ 7 → (j = a → y a < 7) →
      U (y,j) = V (y,j)) :
    ∀ (y : Chart.Index) (j : Axis), y a ≤ 7 → (j = a → y a < 7) →
      reflected m U (y,j) = reflected m V (y,j) := by
  intro y j h t
  have z := g (mirrorIndex m y j) j (by simpa [mirrorIndex,e] using h)
    (by simpa [mirrorIndex,e] using t)
  simp only [reflected,z]

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Tape -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

open Ward.Full
variable {d : Spec}

def folded (β T : ℝ) (d : Spec) (n s : ℕ) (i : Axis) (U : Field N) :=
  samples β T d n i s U * samples β T d n i s (reflectField U)

lemma folded_cont (w : Wide N) (β T : ℝ) (d : Spec) (n s : ℕ) (i : Axis) :
    Continuous (folded (N:=N) β T d n s i) :=
  (line_cont (wide_regular w) ..).mul ((line_cont (wide_regular w) ..).comp reflect_cont)

def probe (w : Wide N) (i : Axis) (β : ℝ) (b : 0 < T) (l : Valid β T d)
    (n s : ℕ) (t : ℝ) (j : Bool) : Chart.Probe where
  f U := Ward.part j (t*(wires N β T d n i s U * wires N β T d n i s (reflected (N 2).val U))) / Ward.envelope t T n
  meas := ((part_cont j).measurable.comp (measurable_const.mul
    ((wires_meas w ..).mul ((wires_meas w ..).comp (reflected_cont _).measurable)))).div_const _
  pos _ := div_nonneg (part_nonneg ..) (envelope_pos ..).le
  hi U := by
    rw [div_le_one (envelope_pos ..)]
    apply (part_small ..).trans
    rw [abs_mul,abs_mul,Ward.envelope,sq]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul
      (wires_bound N i b l n s U) (wires_bound N i b l n s _)
      (abs_nonneg _) (by positivity)) (abs_nonneg _)) _

lemma probe_block (w : Wide N) (i : Axis) (β : ℝ) (b : 0 < T) (l : Valid β T d)
    (n s : ℕ) (t : ℝ) (j : Bool) {a : Axis} (e : a ≠ 2) :
    block 7 a (probe w i β b l n s t j) := by
  intro U V h
  simp only [probe,wires_block w i β T d n s a e U V h,
    wires_block w i β T d n s a e _ _ (reflect_block e (N 2).val U V h)]

lemma probe_eq (e : (N 2).val = (M 2).val) (w : Wide N) (v : Wide M) (i : Axis) (β : ℝ) (b : 0 < T) (l : Valid β T d)
    (n s : ℕ) (t : ℝ) (j : Bool) (U : Field M) :
    (probe w i β b l n s t j).f (input U) =
      Ward.part j (t * folded β T d n s i U) / Ward.envelope t T n := by
  simp only [probe,folded,mirrored e,wired w v i]

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Variance -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

open Ward.Full
variable {s : ℕ}

def diag (β T : ℝ) (d : Spec) (n s : ℕ) (i : Axis) (U : Field N) :=
  squares β T d i (fun j : Fin n => post N j s) univ U

lemma diag_cont (β T : ℝ) (d : Spec) (n s : ℕ) (i : Axis) :
    Continuous (diag (N:=N) β T d n s i) := squares_ct ..

def variance (β T : ℝ) (d : Spec) (n s : ℕ) (i : Axis) (U : Field N) :=
  diag β T d n s i U * diag β T d n s i (reflectField U)

lemma var_cont (β T : ℝ) (d : Spec) (n s : ℕ) (i : Axis) :
    Continuous (variance (N:=N) β T d n s i) :=
  (diag_cont ..).mul ((diag_cont ..).comp reflect_cont)

lemma diag_fixed (w : Wide N) (h : First N n s) (β T : ℝ) (d : Spec)
    (u : Fin n) (i : Axis) :
    Off (post N u s) i ((diag β T d n s i) ∘ reflectField) := by
  intro g U
  simp only [Function.comp_apply,diag,squares]
  exact sum_congr rfl fun v _ => congrArg (· ^ 2) (one_fixed w h β T d u v i g U)

lemma turn_pair {X Y : Field N → ℝ} (p : Continuous P) (x : Continuous X) (y : Continuous Y)
    (β : ℝ) :
    Ward.weigh (density0 β P) (fun U => X U * Y (reflectField U)) =
    Ward.weigh (density0 β (P ∘ reflectField)) (fun U => Y U * X (reflectField U)) := by
  rw [turn_weight p (q:=show Continuous (fun U => Y U * X (reflectField U)) from y.mul (x.comp reflect_cont))]
  congr 1
  funext U
  simp only [Function.comp_apply,twice,mul_comm]

theorem conditional_variance (w : Wide N) (b : 0 < β) (t : 0 < T) (d : Spec)
    (i : Axis) (v : Continuous P) (g : First N n s) (o : Outside pillar P) :
    Ward.weigh (density0 β P) (fun U => folded β T d n s i U ^ 2) =
    Ward.weigh (density0 β P) (variance β T d n s i) := by
  let X : Field N → ℝ := samples β T d n i s
  let S : Field N → ℝ := diag β T d n s i
  have a : Continuous X := line_cont (wide_regular w) ..
  have c : Continuous S := diag_cont ..
  have z : Continuous (fun U => X U ^ 2) := a.pow 2
  have step (R Q : Field N → ℝ) (p : Continuous R) (r : Outside pillar R)
      (q : Continuous Q) (f : ∀ j : Fin n, Off (post N j s) i (Q ∘ reflectField)) :
      Ward.weigh (density0 β R) (fun U => X U^2 * Q (reflectField U)) =
      Ward.weigh (density0 β R) (fun U => S U * Q (reflectField U)) := by
    rw [← product_weight,← product_weight]
    exact diagonal (wide_regular w) b t d (p.mul (q.comp reflect_cont)) (disjoint w i g)
      (fun j u U => congrArg₂ (· * ·) (outside_fixed w r j s i u U) (f j u U)) univ
  unfold folded variance
  simp only [mul_pow]
  change Ward.weigh _ (fun U => X U^2 * X (reflectField U)^2) = _
  rw [step P _ v o z (fun j u U => congrArg (· ^ 2) (mirror_fixed w g β T d j i u U)),
    turn_pair v c z β,step _ _ (v.comp reflect_cont) (outside_turn o) c (fun j => diag_fixed w g β T d j i)]
  exact (turn_pair v c c β).symm

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Levels -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

open Ward.Full
variable {d : Spec}
def levels (N : Shape) (β T : ℝ) (d : Spec) (n : ℕ) (i : Axis) (l : ℕ) (U : Input) :=
  ∑ u : Fin n, (limitedR β T d (pivot N) i (unpack (Unpaired.travel (jump u.val l) U)))^2

lemma levels_eq (w : Wide N) (v : Wide M) (i : Axis)
    (β T : ℝ) (d : Spec) (n l : ℕ) (U : Field M) :
    levels N β T d n i l (input U) = Cross.diag β T d n l i U := by
  apply sum_congr rfl
  intro u _
  have g : LocalPhase.node M (jump u.val l) = clockStep M (16*(u.val:ℤ)+l) := by
    rw [jump_site,clock_add]
    have e : Chart.span 7 u.val = 16*u.val := by unfold Chart.span;ring
    simp only [displacement,e,clockStep,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,
      Int.cast_ofNat,Nat.cast_ofNat]
  rw [travel_input,g]
  apply congrArg (· ^ 2)
  apply dep_limit
  intro j z
  rw [same_blades w v]
  simp only [blades,leaf,path_slide,face_slide,addr_back]
  rfl

set_option maxHeartbeats 500000 in
lemma levels_block (w : Wide N) (i : Axis) (β T : ℝ) (d : Spec) (n l : ℕ)
    (a : Axis) (b : a ≠ 2) (U V : Input)
    (g : ∀ (y : Chart.Index) (j : Axis), y a ≤ 7 → (j = a → y a < 7) →
      U (y,j) = V (y,j)) :
    levels N β T d n i l U = levels N β T d n i l V := by
  apply sum_congr rfl
  intro u _
  apply congrArg (· ^ 2)
  apply dep_limit
  intro j z
  rw [tile_blade w,tile_blade w,inner_unpack w,inner_unpack w]
  have k : Unpaired.inner (Unpaired.travel (jump u.val l) U) =
      Unpaired.inner (Unpaired.travel (jump u.val l) V) := by
    funext c
    refine g (jump u.val l + fun r => (c.1.2 r).val) c.2 ?_ ?_ <;>
      simp only [Pi.add_apply,jump,Pi.single_eq_of_ne b,zero_add] <;>
      have := (c.1.2 a).isLt <;> omega
  rw [k]

lemma levels_meas (_w : Wide N) (β T : ℝ) (d : Spec) (n l : ℕ) (i : Axis) :
    Measurable (levels N β T d n i l) := by
  apply Finset.measurable_sum
  intro u _
  exact ((lim_ct ..).pow 2).measurable.comp (unpack_meas.comp
    (show Measurable (Unpaired.travel (jump u.val l)) by unfold Unpaired.travel;fun_prop))

lemma levels_bound (N : Shape) (i : Axis) (b : 0 < T) (l : Valid β T d) (n s : ℕ)
    (U : Input) : |levels N β T d n i s U| ≤ n * T^2 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => T^2) (fun u _ => ?_)).trans_eq ?_)
  · exact (abs_pow ..).le.trans (pow_le_pow_left₀ (abs_nonneg _) (safe_bound i β b l _ _) 2)
  simp

lemma variance_bound (w : Wide N) (i : Axis) (b : 0 < T) (l : Valid β T d) (n s : ℕ)
    (U : Field N) : |variance β T d n s i U| ≤ (n * T^2)^2 := by
  rw [variance,← levels_eq w w i,← levels_eq w w i,abs_mul,sq]
  exact mul_le_mul (levels_bound N i b l n s _) (levels_bound N i b l n s _)
    (abs_nonneg _) (by positivity)

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Scalar -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

/-- The two prices for the real square-compensated probe. -/
def tollPart (j : Bool) (a : ℝ) := if j then 240*a else 1+a

lemma tollPart_pos (j : Bool) (p : 0 < a) : 0 < tollPart j a := by
  unfold tollPart;split <;> positivity

lemma raise_bound {z w b : ℝ} (h : |w| ≤ b) :
    (Ward.part false (w-z))^2 ≤ (1 + (2*z-2*w)) + (2*z^2 + 2*b^2) := by
  have e := pow_le_pow_left₀ (abs_nonneg w) h 2
  rw [sq_abs] at e
  have g : (Ward.part false (w-z))^2 ≤ (1-(w-z))^2 := by
    simp only [Ward.part,Bool.false_eq_true,if_false]
    rcases le_total 0 (1-(w-z)) with a|a
    · rw [max_eq_right a]
    rw [max_eq_left a,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact sq_nonneg _
  exact g.trans (by linarith only [sq_nonneg (z+w),e])

lemma lower_bound {z w : ℝ} (h : w ≤ 1/2) :
    (Ward.part true (w-z))^2 ≤ 16*z^6 := by
  simp only [Ward.part,if_true]
  rcases le_total (w-z-1) 0 with u|u
  · rw [max_eq_left u,zero_pow (by decide : (2:ℕ) ≠ 0)]; positivity
  rw [max_eq_right u]
  have v : (w-z-1)^2 ≤ (-z)^2 :=
    pow_le_pow_left₀ u (by linarith only [h]) _
  rw [neg_sq] at v
  have g : (1/2:ℝ)^4 ≤ (-z)^4 := pow_le_pow_left₀ (by norm_num) (by linarith only [h,u]) _
  linarith only [v,mul_le_mul_of_nonneg_right g (sq_nonneg z)]

structure SmallTilt (a t v : ℝ) : Prop where
  half : t^2 * v^2 ≤ 1/2
  square : (t^2 * v^2)^2 ≤ a
  cube : (t^2 * v^2)^3 ≤ a^2

variable {A Z W : Field N → ℝ} {t v : ℝ}

def adjust (t : ℝ) (Z W : Field N → ℝ) (U : Field N) := t^2*W U - t*Z U

lemma adjust_cont (c : Continuous Z) (w : Continuous W) (t : ℝ) :
    Continuous (adjust t Z W) := by unfold adjust;fun_prop

/-- Cancellation of the entire conditional variance. The sixth moment is
only needed for the second positive test. -/
theorem adjusted_price (ca : Continuous A) (pa : ∀ U, 0 ≤ A U)
    (c : Continuous Z) (w : Continuous W) (q : ∀ U, |W U| ≤ v^2)
    (z : Ward.weigh A Z = 0)
    (e : Ward.weigh A (fun U => Z U^2) = Ward.weigh A W)
    (r : Ward.weigh A (fun U => Z U^6) ≤ 3600*v^6 * Ward.weigh A 1)
    (s : SmallTilt a t v) (j : Bool) :
    Ward.weigh A (fun U => (Ward.part j (adjust t Z W U))^2) ≤
      (tollPart j a)^2 * Ward.weigh A 1 := by
  have y (U) : |t^2 * W U| ≤ t^2*v^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg t)]
    exact mul_le_mul_of_nonneg_left (q U) (sq_nonneg _)
  have g : 0 ≤ Ward.weigh A 1 := wt_nonneg pa (fun _ => zero_le_one)
  have k : Continuous (fun U => (Ward.part j (adjust t Z W U))^2) :=
    ((part_cont j).comp (adjust_cont c w t)).pow 2
  cases j
  · apply le_trans (b:=Ward.weigh A (fun U =>
      (1 + ((2*t)*Z U + (-2*t^2)*W U)) + ((2*t^2)*Z U^2 + 2*(t^2*v^2)^2)))
    · refine weigh_le ca pa k (by fun_prop) fun U => ?_
      exact (raise_bound (z:=t*Z U) (y U)).trans_eq (by ring)
    rw [weigh_add ca (by fun_prop) (by fun_prop),
        weigh_add ca continuous_const (by fun_prop),
        weigh_add ca (by fun_prop) (by fun_prop),
        weigh_add ca (by fun_prop) continuous_const,
        weigh_scale,weigh_scale,weigh_scale,weigh_const,weigh_const,z,e]
    simp only [tollPart,Bool.false_eq_true,if_false]
    linarith only [mul_le_mul_of_nonneg_right s.square g,mul_nonneg (sq_nonneg a) g]
  apply le_trans (b:=Ward.weigh A (fun U => (16*t^6)*Z U^6))
  · refine weigh_le ca pa k (by fun_prop) fun U => ?_
    exact (lower_bound (z:=t*Z U) ((le_abs_self _).trans ((y U).trans s.half))).trans_eq (by ring)
  rw [weigh_scale]
  simp only [tollPart,if_true]
  linarith only [mul_le_mul_of_nonneg_left r (show 0 ≤ 16*t^6 by positivity),
    mul_le_mul_of_nonneg_right s.cube g]

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Compensate -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

open Ward.Full
variable {d : Spec}

def ceiling (t T : ℝ) (n : ℕ) := 1 + (t^2*((n:ℝ)*T^2)^2 + |t| *((n:ℝ)*T)^2)

lemma ceiling_pos (t T : ℝ) (n : ℕ) : 0 < ceiling t T n := by unfold ceiling; positivity

def compensated (w : Wide N) (i : Axis) (β : ℝ) (b : 0 < T) (l : Valid β T d)
    (n s : ℕ) (t : ℝ) (j : Bool) : Chart.Probe where
  f U := Ward.part j (t^2*(levels N β T d n i s U * levels N β T d n i s (reflected (N 2).val U)) -
      t*(wires N β T d n i s U * wires N β T d n i s (reflected (N 2).val U))) / ceiling t T n
  meas := ((part_cont j).measurable.comp
    ((measurable_const.mul ((levels_meas w ..).mul
       ((levels_meas w ..).comp (reflected_cont _).measurable))).sub
     (measurable_const.mul ((wires_meas w ..).mul
       ((wires_meas w ..).comp (reflected_cont _).measurable))))).div_const _
  pos _ := div_nonneg (part_nonneg ..) (ceiling_pos ..).le
  hi U := by
    rw [div_le_one (ceiling_pos ..)]
    apply (part_small ..).trans
    refine add_le_add_right ((abs_sub _ _).trans ?_) _
    simp only [abs_mul,abs_of_nonneg (sq_nonneg t)]
    change _ ≤ t^2*((n:ℝ)*T^2)^2 + |t| *((n:ℝ)*T)^2
    rw [sq ((n:ℝ)*T^2),sq ((n:ℝ)*T)]
    refine add_le_add ?_ ?_
    · exact mul_le_mul_of_nonneg_left (mul_le_mul
        (levels_bound N i b l n s U) (levels_bound N i b l n s _)
        (abs_nonneg _) (by positivity)) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (wires_bound N i b l n s U) (wires_bound N i b l n s _)
      (abs_nonneg _) (by positivity)) (abs_nonneg _)

lemma compensated_block (w : Wide N) (i : Axis) (β : ℝ) (b : 0 < T) (l : Valid β T d)
    (n s : ℕ) (t : ℝ) (j : Bool) {a : Axis} (e : a ≠ 2) :
    block 7 a (compensated w i β b l n s t j) := by
  intro U V h
  simp only [compensated,levels_block w i β T d n s a e U V h,
    levels_block w i β T d n s a e _ _ (reflect_block e (N 2).val U V h),
    wires_block w i β T d n s a e U V h,
    wires_block w i β T d n s a e _ _ (reflect_block e (N 2).val U V h)]

lemma compensated_eq (e : (N 2).val = (M 2).val) (w : Wide N) (v : Wide M) (i : Axis) (β : ℝ) (b : 0 < T) (l : Valid β T d)
    (n s : ℕ) (t : ℝ) (j : Bool) (U : Field M) :
    (compensated w i β b l n s t j).f (input U) =
      Ward.part j (adjust t (folded β T d n s i) (variance β T d n s i) U) / ceiling t T n := by
  simp only [compensated,adjust,folded,variance,levels_eq w v i,mirrored e,wired w v i]

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Six -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

open Ward.Full
variable {q : Spec}

lemma algebra6 {X Y : ℝ} (h : |Y| ≤ T) :
    (Y + X)^6 ≤ X^6 + 6*(X^5*Y) + 39*T^2*X^4 + 18*T^6 := by
  have g : Y^2 ≤ T^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg Y) h 2
  have m : Y^6 ≤ T^6 := by
    rw [show (6:ℕ) = 2*3 by decide,pow_mul,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) g _
  linarith only [sq_nonneg (X^2*Y - X*Y^2),sq_nonneg (X*Y^2-Y^3),
    sq_nonneg (X^2*Y-Y^3),m,mul_le_mul_of_nonneg_right g (show 0 ≤ X^4 by positivity)]

lemma increment_six (w : Regular N) (b : 0 < β) (t : 0 < T) (l : Valid β T q)
    (v : Continuous P) (u : ∀ U, 0 ≤ P U) (f : Off x i P)
    (c : Continuous Q) (e : Off x i Q) :
    let A := density0 β P
    let Y := limitedR β T q x i
    Ward.weigh A (fun U => (Y U + Q U)^6) ≤ Ward.weigh A (fun U => Q U^6) +
      39*T^2 * Ward.weigh A (fun U => Q U^4) + 18*T^6 * Ward.weigh A 1 := by
  intro A Y
  have a : Continuous A := density_cont v β
  have y : Continuous Y := lim_ct ..
  have m : ∀ U, 0 ≤ A U := real_density u β
  have h : Ward.weigh A (fun U => Q U^5 * Y U) = 0 :=
    wt_cross w b t _ v f (c.pow 5) (fun r U => by simp only [e r U])
  apply le_trans (b:=Ward.weigh A (fun U => Q U^6 + 6*(Q U^5*Y U) + 39*T^2*Q U^4 + 18*T^6))
  · exact weigh_le a m (by fun_prop) (by fun_prop) fun U => algebra6 (safe_bound i β t l x U)
  rw [weigh_add a (by fun_prop) continuous_const,weigh_add a (by fun_prop) (by fun_prop),
    weigh_add a (by fun_prop) (by fun_prop),weigh_const,weigh_scale,weigh_scale,h,mul_zero,add_zero]
variable {ι : Type} {p : ι → Site N}

lemma sixth (w : Regular N) (b : 0 < β) (t : 0 < T) (l : Valid β T q)
    (i : Axis) (v : Continuous P) (u : ∀ U, 0 ≤ P U)
    (e : ∀ j k, j ≠ k → Clear (p j) i (p k))
    (f : ∀ j, Off (p j) i P) (s : Finset ι) :
    Ward.weigh (density0 β P) (fun U => Full.line β T q i p s U ^ 6) ≤
      60*(s.card:ℝ)^3*T^6 * Ward.weigh (density0 β P) 1 := by
  have r : 0 ≤ Ward.weigh (density0 β P) 1 := wt_nonneg (real_density u β) (fun _ => zero_le_one)
  induction s using Finset.induction_on with
  | empty => simp [Full.line,Ward.weigh]
  | @insert z s h ih =>
    have a := increment_six w b t l v u (f z) (line_cont w β T q i p s)
      (line_fixed (fun y g => e z y (fun r => h (r.symm ▸ g))) β T q i)
    have m : Full.line β T q i p (insert z s) =
        fun U => limitedR β T q (p z) i U + Full.line β T q i p s U := by
      funext U
      simp only [Full.line,sum_insert h]
    simp only [m,card_insert_of_notMem h,Nat.cast_add,Nat.cast_one]
    refine a.trans ?_
    have j := (line_moments w b t l i v u e f s).2
    have y := mul_le_mul_of_nonneg_left j (show 0 ≤ 39*T^2 by positivity)
    have k₀ : 0 ≤ T^6 * Ward.weigh (density0 β P) 1 := by positivity
    have k₁ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) s.card) k₀
    have k₂ := mul_nonneg (sq_nonneg (s.card:ℝ)) k₀
    linarith only [ih,y,k₀,k₁,k₂]

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Fold -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

open Ward.Full
variable {d : Spec} {s : ℕ}

/-- Pure comparison cost of the mirrored product conditional on the
column exterior. Neither index is restricted. -/
lemma folded_six (w : Wide N) (b : 0 < β) (t : 0 < T) (l : Valid β T d)
    (i : Axis) (v : Continuous P) (u : ∀ U, 0 ≤ P U)
    (g : First N n s) (o : Outside pillar P) :
    let A := density0 β P
    let X := samples β T d n i s
    let Y := X ∘ reflectField
    let Z := fun U => X U * Y U
    Ward.weigh A Z = 0 ∧
    Ward.weigh A (fun U => Z U^6) ≤ 3600*((n:ℝ)*T^2)^6 * Ward.weigh A 1 := by
  intro A X Y Z
  have f (j : Fin n) := outside_fixed w o j s i
  have j := wide_regular w
  have c₀ : Continuous X := line_cont j ..
  have c : Continuous Y := c₀.comp reflect_cont
  have e (a) : Off (post N a s) i Y := mirror_fixed w g β T d a i
  refine ⟨cross_zero j b t d v f c e,?_⟩
  have p := outside_turn o
  have a := sixth j b t l i (v.comp reflect_cont) (fun U => u _)
    (disjoint w i g) (fun a => outside_fixed w p a s i) univ
  have step (m : ℕ) := turn_weight v (show Continuous (fun U => X U^m) from c₀.pow m) β
  unfold X samples at step
  rw [step 6,turn_weight v (Q:=1) continuous_const] at a
  have E : ((1 : Field N → ℝ) ∘ reflectField) = 1 := rfl
  rw [E] at a
  have z (s : ℕ) (o : Even s) :=
    sixth j b t l i (P:=fun U => P U * Y U ^ s) (v.mul (c.pow s))
      (fun U => mul_nonneg (u U) (o.pow_nonneg _)) (disjoint w i g)
      (fun a r U => by simp only [f a r U,e a r U]) univ
  have r := z 6 (by decide)
  simp only [product_weight,Pi.one_apply,one_mul,card_univ,Fintype.card_fin] at r a
  dsimp only [Z]
  simp only [mul_pow]
  refine r.trans ((mul_le_mul_of_nonneg_left a (show 0 ≤ 60*(n:ℝ)^3*T^6 by positivity)).trans_eq ?_)
  dsimp only [A]
  ring

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Paid -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

open Ward.Full
variable {d : Spec} {S : ℕ}
lemma compensated_cond (w : Wide N) (v : Wide M) (h : First M n S) (v₀ : (N 2).val = (M 2).val)
    (i : Axis) (b : 0 < β) (e : 0 < T) (l : Valid β T d)
    {t : ℝ} (r : SmallTilt a t ((n:ℝ)*T^2)) (j : Bool) :
    Cond β pillar (sqRead M (compensated w i β e l n S t j)) ((tollPart j a / ceiling t T n)^2) := by
  have f : Continuous (folded (N:=M) β T d n S i) := folded_cont v ..
  have y : Continuous (fun U : Field M => (Ward.part j (adjust t (folded β T d n S i) (variance β T d n S i) U))^2) :=
    ((part_cont j).comp (adjust_cont f (var_cont ..) t)).pow _
  unfold sqRead
  simp only [compensated_eq v₀ w v i β e l n S t j]
  refine ⟨?_,fun _ => sq_nonneg _,?_⟩
  · simp only [div_pow]
    exact y.div_const _
  intro P pc pp po
  obtain ⟨z,q⟩ := folded_six v b e l i pc pp h po
  have u := adjusted_price (Z:=folded β T d n S i) (density_cont pc β) (real_density pp β)
    f (var_cont ..) (variance_bound v i e l n S) z (conditional_variance v b e d i pc h po) q r j
  simp only [Ward.weigh,div_pow,← mul_div_assoc,integral_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right u (sq_nonneg _)

variable {X t : ℝ}

lemma compensated_transfer (w : Wide N) (v : Wide (testBox N n)) (h : First N n S)
    (i : Axis) (b : 0 < β) (e : 0 < T) (l : Valid β T d) (m : 0 < n)
    (r : SmallTilt a t ((n:ℝ)*T^2)) (g : 0 < a) (j : Bool)
    (u : Toll β k N n X) :
    ‖expectation β k (fun U : Field N => (Ward.part j (adjust t (folded β T d n S i) (variance β T d n S i) U) : ℂ))‖ ≤ X * tollPart j a := by
  have z := ceiling_pos t T n
  have q := u (compensated w i β e l n S t j)
    (compensated_block w i β e l n S t j (by decide)) (compensated_block w i β e l n S t j (by decide))
    _ (div_pos (tollPart_pos j g) z) (compensated_cond w v (by unfold First; rw [(board_axes N m).2.2];exact h)
      (board_axes N m).2.2.symm i b e l r j)
  simp only [readout,compensated_eq rfl w w i β e l n S t j,← inv_mul_eq_div,Complex.ofReal_mul,Complex.ofReal_inv] at q
  rw [expect_factor,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg z.le,
    inv_mul_eq_div,inv_mul_eq_div,← mul_div_assoc] at q
  exact (div_le_div_iff_of_pos_right z).mp q

lemma combined {Z W : Field N → ℝ} (b : 0 < β) (k : ℤ) (z : Continuous Z) (w : Continuous W)
    (p : ∀ j : Bool, ‖expectation β k (fun U => (Ward.part j (adjust t Z W U) : ℂ))‖ ≤
      X * tollPart j a) :
    1 + t*(expectation β k (fun U => (Z U : ℂ))).re -
      t^2*(expectation β k (fun U => (W U : ℂ))).re ≤ X*(1+241*a) := by
  let R (j : Bool) (U : Field N) : ℂ := Ward.part j (adjust t Z W U)
  have c (j : Bool) : Continuous (R j) := Complex.continuous_ofReal.comp
    ((part_cont j).comp (adjust_cont z w t))
  have q := (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans (add_le_add (p false) (p true)))
  rw [lin_sub β k (c false) (c true)] at q
  simp only [R,← Complex.ofReal_sub,part_diff,adjust] at q
  simp only [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_pow,
    tollPart,if_true,Bool.false_eq_true,if_false] at q
  have y : Continuous (fun U : Field N => (t:ℂ)*(Z U : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp z)
  have x : Continuous (fun U : Field N => (t:ℂ)^2*(W U : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp w)
  rw [← lin_sub β k (continuous_const (y:=(1:ℂ))) (show Continuous (fun U => (t:ℂ)^2*(W U:ℂ) - (t:ℂ)*(Z U:ℂ)) from x.sub y),← lin_sub β k x y,
    normalized b.le,expect_factor,expect_factor,← Complex.ofReal_pow] at q
  simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
    zero_mul,sub_zero] at q
  linarith only [q]

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Rate -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

variable {δ C D E t M₀ : ℝ}
lemma pay (m : 0 < n) (u : 0 < a) (v : a ≤ 1) (p : 0 < δ)
    (l : δ ≤ (n:ℝ)*a) (c : 0 ≤ C) (d : 0 ≤ D)
    (r : t = Real.sqrt a / (n:ℝ))
    (x : 1 + t*((n:ℝ)^2*D) - t^2*E ≤ (1+C*a)*(1+241*a))
    (y : E ≤ (n:ℝ)^2 * M₀) :
    D ≤ (241+242*C+M₀)/δ * (a*Real.sqrt a) := by
  have s : 0 < Real.sqrt a := Real.sqrt_pos.mpr u
  have j : t*(n:ℝ) = Real.sqrt a := by rw [r,div_mul_cancel₀ _ (by positivity)]
  have k : t^2*(n:ℝ)^2 = a := by rw [← mul_pow,j,Real.sq_sqrt u.le]
  have g : t*((n:ℝ)^2 * D) ≤ (241+242*C+M₀)*a := by
    linarith only [x,mul_le_mul_of_nonneg_left y (sq_nonneg t),
      congrArg (fun z => z*M₀) k,mul_le_mul_of_nonneg_left v (mul_nonneg c u.le)]
  rw [div_mul_eq_mul_div,le_div_iff₀ p,mul_comm D]
  refine (mul_le_mul_of_nonneg_right l d).trans ?_
  refine le_trans (b:=t*((n:ℝ)^2 * D) * Real.sqrt a) (le_of_eq ?_) ?_
  · calc
      _ = Real.sqrt a * ((n:ℝ)*D) * Real.sqrt a := by
        rw [show Real.sqrt a * ((n:ℝ)*D) * Real.sqrt a =
          (n:ℝ)*Real.sqrt a^2*D by ring,Real.sq_sqrt u.le]
      _ = _ := by nth_rw 1 [← j];ring
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right g s.le

def level (a : ℝ) := a ^ (-(1:ℝ)/12)

lemma level_ge (p : 0 < a) (q : a ≤ 1) : 1 ≤ level a :=
  Real.one_le_rpow_of_pos_of_le_one_of_nonpos p q (by norm_num)

lemma level_small (p : 0 < a) (q : a ≤ 1/8) (m : 0 < n) :
    SmallTilt a (Real.sqrt a / n) ((n:ℝ) * (level a)^2) := by
  have h : (Real.sqrt a / n)^2 * ((n:ℝ) * (level a)^2)^2 = a^((2:ℝ)/3) := by
    rw [div_pow,Real.sq_sqrt p.le,mul_pow,div_mul_eq_mul_div,← pow_mul,
      show a*((n:ℝ)^2*level a^(2*2)) = (a*level a^(2*2))*(n:ℝ)^2 by ring,
      mul_div_cancel_right₀ _ (by positivity),level,← Real.rpow_mul_natCast p.le]
    nth_rw 1 [← Real.rpow_one a]
    rw [← Real.rpow_add p]
    norm_num
  constructor
  · rw [h]
    have z := Real.rpow_le_rpow p.le q (show (0:ℝ) ≤ 2/3 by norm_num)
    refine z.trans ?_
    rw [show (1/8:ℝ) = (1/2:ℝ)^3 by norm_num,← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  · rw [h,← Real.rpow_mul_natCast p.le]
    exact (Real.rpow_le_rpow_of_exponent_ge p (by linarith) (show (1:ℝ) ≤ 2/3*↑(2:ℕ) by norm_num)).trans_eq (Real.rpow_one _)
  rw [h,← Real.rpow_mul_natCast p.le]
  norm_num

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Fourth -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

variable {B : ℝ}

/-- A fourth order signed product, with repetitions allowed. Reflections
remain in the same class by the local loss identity. -/
lemma pair_four {f : Site N → Field N → ℝ} (b : 0 < β) (w : Wide N) (g : Rated β f)
    (a : Products β k N 4 B) (x y : Site N) :
    ‖expectation β k (fun U => (f x U:ℂ)^2 * (f y (reflectField U):ℂ)^2)‖ ≤ Ward.fee 4 B := by
  have v := hot_add w b g x (power_pair w b g.opposite g g.opposite (reflectSite y) x 1)
  have p := hot_price v a b (by decide)
  refine le_trans (le_of_eq ?_) p
  congr 2
  funext U
  simp only [Ward.opposite,site_twice]
  ring

theorem variance_signed (b : 1 ≤ β) (w : Wide N) (e : 1 ≤ T)
    (a : Products β k N 4 B) (q : Spec) (n s : ℕ) (i : Axis) :
    ‖expectation β k (fun U : Field N => (variance β T q n s i U:ℂ))‖ ≤
      (n:ℝ)^2 * |Ward.fee 4 B| := by
  let f := fun x : Site N => limitedR β T q x i
  let c := fun u : Fin n => post N u s
  let D (u v : Fin n) (U : Field N) := (f (c u) U:ℂ)^2 * (f (c v) (reflectField U):ℂ)^2
  have l (u v) : Continuous (D u v) :=
    ((Complex.continuous_ofReal.comp (lim_ct ..)).pow 2).mul
      ((Complex.continuous_ofReal.comp ((lim_ct ..).comp reflect_cont)).pow 2)
  have r : (fun U : Field N => (variance β T q n s i U:ℂ)) = fun U => ∑ u, ∑ v, D u v U := by
    funext U
    simp only [variance,diag,squares,Complex.ofReal_mul,Complex.ofReal_sum,
      Complex.ofReal_pow,sum_mul,mul_sum,D,c,f]
    exact sum_comm
  rw [r,← sum_mean β k _ (fun u => continuous_finsetSum univ (fun v _ => l u v))]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => ∑ _v : Fin n, |Ward.fee 4 B|)
    (fun u _ => ?_)).trans_eq ?_)
  · rw [← sum_mean β k _ (l u)]
    exact (norm_sum_le _ _).trans (sum_le_sum fun v _ =>
      (pair_four (by linarith : 0 < β) w (limited_rate b e q i) a (c u) (c v)).trans
        (le_abs_self _))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Bound -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

open Ward.Full
variable {q : Spec} {s : ℕ}

/-- The real bounded force in the units used by the conditional estimate. -/
def clipped (β T : ℝ) (q : Spec) (i : Axis) : LeafTest where
  value x := cutLeg β T q i x
  cont _ := Complex.continuous_ofReal.comp (lim_ct ..)
  shift x v U := by
    unfold cutLeg
    rw [dep_limit (x:=x) (y:=x+v) (U:=slide v U) (V:=U) ?_]
    intro j z
    simp only [blades,leaf,path_slide,face_slide,addr_back]
    rfl
  localize x y U V h := by unfold cutLeg;rw [dep_limit h]

lemma exactly (β T : ℝ) (q : Spec) (i : Axis) (n s : ℕ) (U : Field N) :
    bar (clipped β T q i) n s U = (n:ℂ)⁻¹ * (samples β T q n i s U : ℂ) := by
  simp only [bar,clipped,cutLeg,samples,Full.line,Complex.ofReal_sum]

lemma folded_norm (e : Cut N r) (b : 0 ≤ β) (k : ℤ) (f : 0 < n)
    (c : Early e (bar (clipped β T q i) n s)) :
    (expectation β k (fun U : Field N => (folded β T q n s i U : ℂ))).re =
      (n:ℝ)^2 * normRP β k (bar (N:=N) (clipped β T q i) n s)^2 := by
  rw [c.square b k,innerRP]
  have y (U : Field N) :
      bar (clipped β T q i) n s U * conj (bar (clipped β T q i) n s (reflectField U)) =
      ((↑((n:ℝ)^2) : ℂ))⁻¹ * ↑(folded β T q n s i U) := by
    simp only [exactly,folded,map_mul,map_inv₀,map_natCast,Complex.conj_ofReal,
      Complex.ofReal_pow,Complex.ofReal_natCast,Complex.ofReal_mul,← inv_pow]
    ring
  simp only [y,expect_factor,← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  rw [← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

variable {δ C : ℝ}

def coefficient (C B δ : ℝ) := (241+242*C+|Ward.fee 4 B|)/δ

lemma coeff_nn (c : 0 ≤ C) (B : ℝ) (p : 0 < δ) : 0 ≤ coefficient C B δ := by
  unfold coefficient;positivity

/-- The cutoff no longer occurs in the right side. -/
theorem cost {B : ℝ} (b : 1 ≤ β) (w : Wide N) (h : Cut N r)
    (i : Axis) (l : 0 < q.order) (m : LinkRP.margin r (16*n) x) (f : 0 < n)
    (z : 0 < δ) (u : 0 < a) (v₀ : a ≤ 1) (v : δ ≤ (n:ℝ)*a)
    (c : 0 ≤ C) (g : Toll β k N n (1+C*a)) (e : 1 ≤ T)
    (y : SmallTilt a (Real.sqrt a / n) ((n:ℝ) * T^2)) (p₀ : Products β k N 4 B) :
    normRP β k (cutLeg β T q i x)^2 ≤ coefficient C B δ * (a*Real.sqrt a) := by
  have b₀ : 0 < β := by linarith
  have e₀ : 0 < T := by linarith
  obtain ⟨s,p,a₁⟩ := dominate h m f b₀.le k
  obtain ⟨o,j⟩ := a₁ (clipped β T q i)
  have t := combined b₀ k (folded_cont w β T q n s i) (var_cont ..)
    (fun r => compensated_transfer w (test_wide w f) p i b₀ e₀
      (show Valid β T q from ⟨b,e,l⟩) f y u r g)
  rw [folded_norm h b₀.le k f o] at t
  have d := (Complex.re_le_norm _).trans (variance_signed b w e p₀ q n s i)
  exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) j 2).trans (pay f u v₀ z v c (sq_nonneg _) rfl t d)

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Unclip -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

variable {δ C B : ℝ} {q : Spec}

lemma raw_early (b : 1 ≤ β) (h : Cut N r) (m : LinkRP.margin r 2 x)
    (q : Spec) (i : Axis) : Early h (rawLeg β q i x) := by
  have p := full_rate (N:=N) b q i
  exact ⟨Complex.continuous_ofReal.comp (p.cont x),fun U => congrArg Complex.ofReal
    (p.dep (fun _ _ => leaf_same h U m _ _ _ _))⟩

lemma unclip (b : 1 ≤ β) (w : Wide N) (h : Cut N r)
    (i : Axis) (m : LinkRP.margin r 2 x) (e : 1 ≤ T)
    (p : Products β k N (2+q.order) B) :
    normRP β k (rawLeg β q i x)^2 ≤ 8*(|Ward.fee (2+q.order) B| / T^q.order) +
      2*normRP β k (cutLeg β T q i x)^2 := by
  have a : 0 < β := by linarith
  have t : 0 < T := by linarith
  have f : Early h (cutLeg β T q i x) := (clipped β T q i).supported h m
  have v := norm_difference a.le k f (f.sub (raw_early b h m q i))
  simp only [sub_sub_cancel] at v
  have y : (fun U => cutLeg β T q i x U - rawLeg β q i x U) =
      fun U => (-2:ℂ) * ↑(err β T q i x U) := by
    funext U
    simp only [cutLeg,rawLeg,err,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_ofNat]
    ring
  rw [y,normRP_mul,norm_neg,Complex.norm_ofNat] at v
  let z := |Ward.fee (2+q.order) B| / T^q.order
  have h₀ : 0 ≤ z := by unfold z; positivity
  have l := (err_rp w b e q i p x).trans (Real.sqrt_le_sqrt
    (show Ward.fee (2+q.order) B / T^q.order ≤ z from
    div_le_div_of_nonneg_right (le_abs_self _) (by positivity)))
  have h₁ := v.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 2)))
  refine (pow_le_pow_left₀ (Real.sqrt_nonneg _) h₁ 2).trans ?_
  change _ ≤ 8*z + _
  linarith only [Real.sq_sqrt h₀,sq_nonneg (normRP β k (cutLeg β T q i x) - 2*Real.sqrt z)]

lemma level_tail (p : 0 < a) (v : ℝ) :
    v / (level a)^18 = v * a^((3:ℝ)/2) := by
  rw [level,div_eq_mul_inv,← Real.rpow_mul_natCast p.le,← Real.rpow_neg p.le]
  norm_num

lemma spacing_power (p : 0 < a) : a * Real.sqrt a = a^((3:ℝ)/2) := by
  rw [Real.sqrt_eq_rpow]
  nth_rw 1 [← Real.rpow_one a]
  rw [← Real.rpow_add p]
  norm_num

theorem finite {A : ℝ} (b : 1 ≤ β) (w : Wide N) (h : Cut N r)
    (i : Axis) (l : q.order = 18) (p : Products β k N 20 B) (p₀ : Products β k N 4 A)
    (m : LinkRP.margin r (16*n) x) (f : 0 < n)
    (z : 0 < δ) (u : 0 < a) (v₀ : a ≤ 1/8) (v : δ ≤ (n:ℝ)*a)
    (c : 0 ≤ C) (g : Toll β k N n (1+C*a)) :
    normRP β k (rawLeg β q i x)^2 ≤
      (8 * |Ward.fee 20 B| + 2*coefficient C A δ) * a^((3:ℝ)/2) := by
  have a₀ : a ≤ 1 := by linarith
  have e := level_ge u a₀
  have y := cost (q:=q) b w h i (by omega) m f z u a₀ v c g e (level_small u v₀ f) p₀
  have v₁ : LinkRP.margin r 2 x := by unfold LinkRP.margin at *;omega
  have r := unclip (q:=q) (B:=B) (k:=k) b w h i v₁ e (by rw [l];exact p)
  rw [l,level_tail u] at r
  rw [spacing_power u] at y
  exact r.trans (by linarith only [y])

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Endpoint -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

/-- Uniform in the two indices of the Ward insertion, including time
links. The time count is even, the spatial counts are unrestricted. -/
theorem all_directions {ρ : ℝ} (k : ℤ) (h : L ∈ sizes) (p : 0 < ρ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ w : Mesh 1 in approach thermalNode L,
      ∀ r d : ℕ, Cut w.sides r → ρ ≤ (d:ℝ)*w.a →
      ∀ x : Site w.sides, LinkRP.margin r d x → ∀ i : Axis,
      ∀ side : Side,
      normRP (beta 1 w.a) k ((LeafTest.ward (beta 1 w.a) i side).value x)^2 ≤ K * w.a^((3:ℝ)/2) := by
  obtain ⟨δ,C,b,c,e⟩ := thin_toll k h (show 0 < ρ/2 by positivity)
  obtain ⟨B,_,g⟩ := all_products k h (by decide : 0 < 20)
  obtain ⟨A,_,g₁⟩ := all_products k h (by decide : 0 < 4)
  have k₀ := coeff_nn c A b
  have pos := Ward.factor_pos 18
  refine ⟨(factorD 18)^2 * (8 * |Ward.fee 20 B| + 2*coefficient C A δ),by positivity,?_⟩
  filter_upwards [wide_eventually h,e,g,g₁,(spacing L).eventually (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num))]
    with w v z y y₁ f r d a l x m i side
  have r₀ : 16*blocks δ w ≤ d := by
    have y₀ := le_of_mul_le_mul_right (show 16*(blocks δ w:ℝ)*w.a ≤ d*w.a by linarith only [z.2.2,l]) w.pos
    exact_mod_cast y₀
  have m₀ : LinkRP.margin r (16*blocks δ w) x := by unfold LinkRP.margin at m ⊢;omega
  let spec : Spec := ⟨18,side⟩
  have z₁ := finite (q:=spec) (small_step (by linarith : w.a ≤ 1)) v a i
    rfl y y₁ m₀ (blocks_pos δ w) b w.pos f.le (block_inside w δ) c z.1
  have g₀ : (LeafTest.ward (beta 1 w.a) i side).value x =
      fun U => (↑(factorD 18) : ℂ) * rawLeg (beta 1 w.a) spec i x U := by
    funext U
    simp only [LeafTest.ward,LeafTest.response,rawLeg,fullR,responseR,spec,← Complex.ofReal_mul]
    rw [mul_div_cancel₀ _ pos.ne']
  rw [g₀,normRP_mul,Complex.norm_real,Real.norm_of_nonneg pos.le,mul_pow,
    mul_assoc ((factorD 18)^2)]
  exact mul_le_mul_of_nonneg_left z₁ (sq_nonneg _)

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Every -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

open LeafTest
variable {ρ s K B D : ℝ} {w : Mesh 1}
def EveryLeg (k : ℤ) (ρ s K : ℝ) (w : Mesh 1) :=
  ∀ p : Detector, normRP (beta 1 w.a) k
    ((LeafTest.ward (beta 1 w.a) p.dir p.side).value (edgeSite ρ w)) ≤
    K * w.a ^ s

lemma every_leg (k : ℤ) (h : L ∈ sizes) (p : 0 < ρ) (t : s ≤ 3/4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ w : Mesh 1 in approach thermalNode L, EveryLeg k ρ s K w := by
  let A := doubleArm L p
  let U := physicalArm h 0
  let V := physicalArm h 1
  have v := rect_limit A U V (spacing L)
  obtain ⟨K,a,u⟩ := all_directions k (rect_pos A U V) p
  refine ⟨Real.sqrt K,Real.sqrt_nonneg _,?_⟩
  filter_upwards [v.eventually u,(spacing L).eventually (gt_mem_nhds zero_lt_one)] with w e f i
  have m : (shortShape ρ w 2).val = Plane.gap (2*blocks ρ w+7) 0 := paired_panel ..
  have o : LinkRP.margin (2*blocks ρ w+8) (blocks ρ w) (edgeSite ρ w) := by
    have y := LeafTest.edge_room (N:=shortShape ρ w) (d:=blocks ρ w) (paired_time ..)
    unfold edgeSite LinkRP.margin;unfold LinkRP.margin at y;omega
  have y := e _ _ (panel_cut m) (block_inside w ρ) _ o i.dir i.side
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg K) (Real.rpow_nonneg w.pos.le s))
  rw [mul_pow,Real.sq_sqrt a,← Real.rpow_mul_natCast w.pos.le,Nat.cast_ofNat]
  exact y.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge w.pos f.le
    (show s*2 ≤ 3/2 by linarith)) a)

lemma all_current (z : EveryLeg k ρ s K w) (p : Detector) :
    sharpAt k ρ w (LeafTest.ward (beta 1 w.a) p.dir p.side) ≤ K * w.a ^ s :=
  (sharp_center ..).trans (z p)

lemma all_residual (u : Match.Panel k ρ D B w) (z : EveryLeg k ρ s K w)
    (t : s ≤ 3/4) (p : Detector) :
    sharpAt k ρ w (rawGap (beta 1 w.a) k p) ≤
      (K + Ward.correction k B) * w.a^s := by
  refine (sharp_sub k ρ w (LeafTest.ward _ p.dir p.side) _).trans ?_
  rw [add_mul]
  refine add_le_add (all_current z p) ?_
  rw [sharp_scale,norm_div,Complex.norm_real,Real.norm_of_nonneg (beta_pos w).le]
  have v : w.a ≤ w.a^s := by
    simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_ge w.pos u.fine
      (show s ≤ 1 by linarith))
  refine (mul_le_mul_of_nonneg_left (u.raw_clover p.label)
    (div_nonneg (norm_nonneg _) (beta_pos w).le)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left v (correction_nn ..))
  rw [beta,mul_one,div_div_eq_mul_div,Ward.correction]
  exact le_of_eq (by ring)

/-- Directly on the observable used for matching, including moving orientations. -/
theorem error_bound (k : ℤ) (h : L ∈ sizes) (p : 0 < ρ) (t : s ≤ 3/2) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ w : Mesh 1 in approach thermalNode L,
      ∀ J : Detector, residueSquare k ρ w J ≤ A*w.a^s := by
  have m : s/2 ≤ 3/4 := by linarith
  obtain ⟨D,B,_,_,g⟩ := panels k h p
  obtain ⟨K,_,e⟩ := every_leg k h p m
  refine ⟨(K+Ward.correction k B)^2,sq_nonneg _,?_⟩
  filter_upwards [g,e] with w u z J
  have a := pow_le_pow_left₀ (sharp_nn ..) (all_residual u z m J) 2
  rw [mul_pow,← Real.rpow_mul_natCast w.pos.le,Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at a
  exact a

/-- The raw matching square divided by any fixed power below 3/2 tends to zero for all detectors. -/
theorem error_limit {α : Type*} {G : Filter α} {w : α → Mesh 1}
    (k : ℤ) (h : L ∈ sizes) (p : 0 < ρ) (t : s < 3/2)
    (a : Tendsto w G (approach thermalNode L)) (J : α → Detector) :
    Tendsto (fun j => residueSquare k ρ (w j) (J j) / (w j).a^s) G (𝓝 0) := by
  obtain ⟨r,l,u⟩ := exists_between t
  obtain ⟨A,_,g⟩ := error_bound k h p u.le
  have q : Tendsto (fun j => A * (w j).a^(r-s)) G (𝓝 0) := by
    have d := (((spacing L).comp a).rpow_const (Or.inr (sub_pos.mpr l).le)).const_mul A
    simpa only [Function.comp_def,Real.zero_rpow (sub_pos.mpr l).ne',mul_zero] using d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds q ?_ ?_
  · exact Eventually.of_forall fun j => div_nonneg (sq_nonneg _) (Real.rpow_nonneg (w j).pos.le s)
  filter_upwards [a.eventually g] with j e
  rw [Real.rpow_sub (w j).pos,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (e _) (Real.rpow_nonneg (w j).pos.le s)

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Leg -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

open LeafTest
inductive Leg
  | clover (p : Label)
  | current (p : Detector)
  | mismatch (p : Detector)

namespace Leg
def test (β : ℝ) (k : ℤ) : Leg → LeafTest
  | .clover p => cloverAt β p
  | .current p => LeafTest.ward β p.dir p.side
  | .mismatch p => rawGap β k p

def cost (e : Axis) (a s : ℝ) : Leg → ℝ
  | .clover p => if parity e p = -1 then Real.sqrt a else 1
  | .current .. | .mismatch .. => a^s

def cycle : Leg → Leg
  | .clover p => .clover (backLabel p)
  | .current p => .current (roll p)
  | .mismatch p => .mismatch (roll p)

lemma cost_cycle (e : Axis) (a s : ℝ) (J : Leg) : cost e a s J.cycle = cost (cyc e) a s J := by
  cases J <;> simp [cost,cycle,parity_cycle]

variable {ι : Type}
lemma test_cycle (β : ℝ) (k : ℤ) (J : Leg) (x : Site N) (U : Field N) :
    (test β k J.cycle).value (rotateNode x) (axisMap cyc U) = (test β k J).value x U := by
  cases J with
  | clover p => exact Y_rotate β U x p
  | current p => exact response_cycle β p.side p.dir U x
  | mismatch p =>
    exact congrArg₂ (fun z t : ℂ => z - anomaly k / (β:ℂ) * t)
      (response_cycle β p.side p.dir U x) (Y_rotate β U x p.label)

lemma center_cycle (β : ℝ) (k : ℤ) (J : Leg) (x : Site N) (U : Field N) :
    (test β k J.cycle).centered β k (rotateNode x) (axisMap cyc U) =
      (test β k J).centered β k x U := by
  unfold LeafTest.centered center
  rw [test_cycle,same_expectation (axis_law cyc) (fun U => density_cycle U β k) _
    ((test β k J.cycle).cont _)]
  simp only [test_cycle]

def read (β : ℝ) (k : ℤ) (S : Finset ι) (x : ι → Site N) (J : ι → Leg) :=
  centeredProduct β k S x (fun i => test β k (J i))

lemma read_cycle (β : ℝ) (k : ℤ) (S : Finset ι) (x : ι → Site N) (J : ι → Leg) :
    read β k S (rotateNode ∘ x) (cycle ∘ J) = read β k S x J := by
  have c : Continuous (fun U => ∏ i ∈ S, (test β k (J i).cycle).centered β k (rotateNode (x i)) U) :=
    continuous_finsetProd _ fun i _ => (test β k (J i).cycle).center_cont _ _ _
  simp only [read,centeredProduct,moment,Function.comp_apply]
  rw [same_expectation (axis_law cyc) (fun U => density_cycle U β k) _ c]
  simp only [center_cycle]

end Leg

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Products -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

open LeafTest
variable {ρ s K B D : ℝ} {w : Mesh 1} {e : Axis}

lemma leg_bound (u : Match.Panel k ρ D B w) (z : EveryLeg k ρ s K w)
    (t : s ≤ 3/4) (c : 0 ≤ K) (b : 0 ≤ D) (j : Leg) :
    sharpAt k ρ w (Leg.test (beta 1 w.a) k j) ≤
      (K + Ward.correction k B + Entry.allowance k D B) * Leg.cost 2 w.a s j := by
  have p := correction_nn k B
  have l := Entry.allowance_nn k D B
  have q := Real.rpow_nonneg w.pos.le s
  cases j with
  | clover d =>
    have p₀ : Leg.cost 2 w.a s (.clover d) = Entry.rate w.a (.clover d) := by
      simp [Leg.cost,Entry.rate,Entry.gain]
    rw [p₀]
    exact (Entry.bound b u (.clover d)).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (add_nonneg c p)) (Entry.rate_pos w.pos _).le)
  | current d =>
    exact (all_current z d).trans (mul_le_mul_of_nonneg_right (by linarith) q)
  | mismatch d =>
    exact (all_residual u z t d).trans (mul_le_mul_of_nonneg_right (by linarith) q)

def Estimate (k : ℤ) (L : Period) (ρ s : ℝ) (e : Axis) :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ w : Mesh 1 in approach thermalNode L,
    ∀ (ι : Type) (S : Finset ι) (x : ι → Site w.sides), ClearAlong e (blocks ρ w) S x →
    ∀ J : ι → Leg,
      ‖Leg.read (beta 1 w.a) k S x J‖ ≤ A^S.card * ∏ i ∈ S, Leg.cost e w.a s (J i)

lemma time_products (k : ℤ) (h : L ∈ sizes) (p : 0 < ρ) (t : s ≤ 3/4) :
    Estimate k L ρ s 2 := by
  obtain ⟨D,B,b,_,g⟩ := panels k h p
  obtain ⟨K,q,e⟩ := every_leg k h p t
  obtain ⟨C,c,r⟩ := reduce_all k h p
  let Y := K + Ward.correction k B + Entry.allowance k D B
  refine ⟨C*Y,mul_nonneg c (add_nonneg (add_nonneg q (correction_nn ..))
    (Entry.allowance_nn ..)),?_⟩
  filter_upwards [r,g,e] with w v u z α S x y J
  refine (v _ _ x y (fun i => Leg.test (beta 1 w.a) k (J i))).trans ?_
  refine le_trans (b:=∏ i ∈ S, C * (Y * Leg.cost 2 w.a s (J i))) ?_ ?_
  · exact prod_le_prod (fun _ _ => mul_nonneg c (Real.sqrt_nonneg _))
      (fun i _ => mul_le_mul_of_nonneg_left (leg_bound u z t q b (J i)) c)
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,mul_pow,mul_assoc]

lemma Estimate.rotate (u : Estimate k (L ∘ cyc) ρ s e) :
    Estimate k L ρ s (cyc e) := by
  obtain ⟨A,c,g⟩ := u
  have y := rotate_period L
  refine ⟨A,c,?_⟩
  filter_upwards [y.eventually g] with w z ι S x m J
  have h := z ι S (rotateNode ∘ x) (clear_cycle w S x m) (Leg.cycle ∘ J)
  change ‖Leg.read (beta 1 w.a) k S (rotateNode ∘ x) (Leg.cycle ∘ J)‖ ≤
      A^S.card * ∏ i ∈ S, Leg.cost e w.a s ((J i).cycle) at h
  rw [Leg.read_cycle] at h
  simp only [Leg.cost_cycle] at h
  exact h

/-- Every detector may use either ordering, including an outgoing link
on the separation axis. The measured counts may have either parity. -/
theorem products (k : ℤ) (h : L ∈ sizes) (p : 0 < ρ) (t : s ≤ 3/4) (e : Axis) :
    Estimate k L ρ s e := by
  fin_cases e
  · exact (time_products k (L:=L ∘ cyc) (fun i => h (cyc i)) p t).rotate
  · exact (time_products k (L:=(L ∘ cyc) ∘ cyc) (fun i => h (cyc (cyc i))) p t).rotate.rotate
  exact time_products k h p t

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Sides -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Jet
open Torus.Vacuum.Forest (hit hit_off hit_self)
open LeafTest
variable {D E : Field N → ℂ} {p q : Detector} {l : Axis}
variable {e : Cut N r}

lemma distant (e : Cut N r) (m : LinkRP.margin r 2 x) (n : LinkRP.margin r 2 y)
    (i : Axis) : anchor x i ≠ y := by
  intro v
  have a := congrFun v 2
  rw [anchor_time] at a
  let b : ℕ := if i = 2 then 1 else 0
  have z : (((x 2).val + 1 + b + (y 2).val : ℕ) : ZMod (N 2).val) = 0 := by
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val,← a]
    simp only [b,Nat.cast_one,Nat.cast_ite,Nat.cast_zero]
    abel
  have h : b ≤ 1 := by unfold b; split <;> decide
  unfold Cut LinkRP.margin at *
  exact (not_le.mpr (show (x 2).val + 1 + b + (y 2).val < (N 2).val by omega))
    (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff ..).mp z))

lemma hit_late (m : LinkRP.margin r 2 x) (e : Cut N r) (i : Axis) (g : SU) (U : Field N) :
    late e (hit (x,i) g U) = late e U := by
  have a (j : Fin (r+1+r+1)) (h : r < j.val) (z : Base N) (k : Axis) :
      (point e (z,j),k) ≠ (x,i) := by
    intro f
    have v := congrArg (fun q : Ward.Edge N => (q.1 2).val) f
    change (point e (z,j) 2).val = (x 2).val at v
    change (clock e j).val = (x 2).val at v
    rw [clock_val] at v
    unfold LinkRP.margin at m;omega
  apply Prod.ext
  · funext j v
    change hit _ _ U (point e (v.1,bot r j),v.2.castSucc) = U _
    exact hit_off (a _ (by simp [bot];omega) _ _) _ _
  funext j z
  change (hit _ _ U (point e (z,botBond r j),2))⁻¹ = (U _)⁻¹
  rw [hit_off (a _ (by simp [botBond];omega) _ _)]
  rfl

lemma below (e : Cut N r) (m : LinkRP.margin r 2 x) (i : Axis) (f : Early e F) :
    Away x i (fun U => conj (F (reflectField U))) := by
  intro g U
  dsimp only
  rw [← f.2,← f.2 (reflectField U),patch_reflection,patch_reflection,hit_late m]

def other (y : Site N) (j : Axis) (b : SU) (U : Field N) :=
  reflectField (hit (y,j) b (reflectField U))

lemma other_off (h : (anchor x i,i) ≠ (y,j)) (b : SU) (U : Field N) :
    other y j b U (x,i) = U (x,i) := by
  unfold other
  rw [at_anchor,hit_off h,← at_anchor,twice]

lemma commutes (e : Cut N r) (m : LinkRP.margin r 2 x) (n : LinkRP.margin r 2 y)
    (i j : Axis) (a b : SU) (U : Field N) :
    other y j b (hit (x,i) a U) = hit (x,i) a (other y j b U) := by
  have f : (anchor x i,i) ≠ (y,j) := fun h => distant e m n i (congrArg Prod.fst h)
  funext ⟨z,k⟩
  by_cases c : (z,k) = (x,i)
  · rw [c,other_off f,hit_self,hit_self,other_off f]
  rw [hit_off c]
  by_cases v : (anchor z k,k) = (y,j)
  · have u : reflectField (hit (x,i) a U) (y,j) = reflectField U (y,j) := by
      have l : (anchor y j,j) ≠ (x,i) := fun h => distant e n m j (congrArg Prod.fst h)
      rw [at_anchor,at_anchor,hit_off l]
    unfold other
    rw [at_anchor,at_anchor,v,hit_self,hit_self,u]
  rw [other_off v,other_off v,hit_off c]

end Jet

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Weight -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Jet
open Torus.Vacuum.Forest (hit hit_off hit_self)
open LeafTest
variable {D E : Field N → ℂ} {p q : Detector} {l : Axis}
/-- Unnormalized gauge integration. The argument carries the full
determinant or its shifted values and any insertions. -/
def total (β : ℝ) (D : Field N → ℂ) := ∫ U, (Torus.gauge β U:ℂ) * D U ∂prior N

lemma total_add (β : ℝ) (c : Continuous D) (v : Continuous E) :
    total β (fun U => D U + E U) = total β D + total β E := by
  have a := Complex.continuous_ofReal.comp (gauge_continuous (N:=N) β)
  simp only [total,mul_add]
  exact integral_add ((a.mul c).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((a.mul v).integrable_of_hasCompactSupport (.of_compactSpace _))

lemma total_sub (β : ℝ) (c : Continuous D) (v : Continuous E) :
    total β (fun U => D U - E U) = total β D - total β E := by
  have a := Complex.continuous_ofReal.comp (gauge_continuous (N:=N) β)
  simp only [total,mul_sub]
  exact integral_sub ((a.mul c).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((a.mul v).integrable_of_hasCompactSupport (.of_compactSpace _))

lemma total_mul (β : ℝ) (z : ℂ) (D : Field N → ℂ) :
    total β (fun U => z * D U) = z * total β D := by
  unfold total
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun U => mul_left_comm ..)

lemma total_sum {ι : Type} [Fintype ι] (β : ℝ) (A : ι → Field N → ℂ)
    (h : ∀ i, Continuous (A i)) :
    total β (fun U => ∑ i, A i U) = ∑ i, total β (A i) := by
  have a := Complex.continuous_ofReal.comp (gauge_continuous (N:=N) β)
  simp only [total,mul_sum]
  exact integral_finsetSum _ (fun i _ => (a.mul (h i)).integrable_of_hasCompactSupport (.of_compactSpace _))

def turn (D : Field N → ℂ) (U : Field N) := conj (D (reflectField U))

lemma turn_cont (v : Continuous D) : Continuous (turn D) :=
  Complex.continuous_conj.comp (v.comp reflect_cont)

lemma turn_total (β : ℝ) (c : Continuous D) : total β (turn D) = conj (total β D) := by
  have m := actor_law N 2 0 true
  unfold total
  rw [← integral_conj]
  let H := fun U => conj ((Torus.gauge β U:ℂ) * D U)
  have a : Continuous H := Complex.continuous_conj.comp
    ((Complex.continuous_ofReal.comp (gauge_continuous β)).mul c)
  change _ = ∫ U, H U ∂prior N
  conv_rhs => rw [← m.map_eq,integral_map m.measurable.aemeasurable a.aestronglyMeasurable]
  simp only [H,actor_gauge]
  simp only [map_mul,Complex.conj_ofReal,reflect_actor,turn]

lemma turn_det (k : ℤ) : turn (N:=N) (determinant k) = determinant k := by
  funext U
  have h : star (density 0 k (reflectField U)) = density 0 k U := by
    rw [← Torus.reversal,reflectField,density_mirror,density_rev]
  simpa only [turn,density,Torus.gauge,zero_mul,neg_zero,Real.exp_zero,Complex.ofReal_one,
    one_mul,Complex.star_def] using h

lemma total_right (β : ℝ) (z : ℂ) (D : Field N → ℂ) :
    total β (fun U => D U * z) = total β D * z := by
  simp only [total,← mul_assoc,integral_mul_const]

lemma total_det (β : ℝ) (k : ℤ) (F : Field N → ℂ) :
    total β (fun U => determinant k U * F U) / Z N β k = expectation β k F := by
  simp only [total,expectation,density,mul_assoc]

lemma real_partition (N : Shape) (β : ℝ) (k : ℤ) : conj (Z N β k) = Z N β k := by
  have e := turn_total β (determinant_continuous (N:=N) k)
  rw [turn_det] at e
  exact e.symm

lemma turn_mean (β : ℝ) (k : ℤ) (h : Continuous F) :
    expectation β k (turn F) = conj (expectation β k F) := by
  have a := turn_total β (show Continuous (fun U => determinant k U * F U) from
    (determinant_continuous k).mul h)
  have e : turn (fun U => determinant k U * F U) = fun U => determinant k U * turn F U := by
    funext U
    simp only [turn,map_mul]
    rw [show conj (determinant k (reflectField U)) = determinant k U from congrFun (turn_det k) U]
  rw [← total_det,← total_det β k F,map_div₀,real_partition,← a,e]

lemma hermitian (β : ℝ) (k : ℤ) (h : Continuous F) (g : Continuous G) :
    innerRP β k F G = conj (innerRP β k G F) := by
  rw [innerRP,innerRP,← turn_mean β k (inner_cont g h)]
  apply congrArg (expectation β k)
  funext U
  simp only [turn,map_mul,starRingEnd_self_apply,twice,mul_comm]

end Jet

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Change -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Jet
open Torus.Vacuum.Forest (hit hit_off hit_self)
open LeafTest
variable {D E : Field N → ℂ} {p q : Detector} {l : Axis}
variable {R : Field N → ℝ}

lemma kick_cont (x : Site N) (i l : Axis) (t : ℝ) : Continuous (kick x i l t) :=
  (hit_cont _).comp (continuous_const.prodMk continuous_id)

/-- Push one fixed-color kick through an arbitrary continuous weight.
The derivative is taken after integration. -/
lemma move (w : Regular N) (β : ℝ) (f : Continuous D)
    (p : Continuous P) (q : Continuous Q) (b : Transport x i l P Q R) :
    (fun t => total β (fun U => (↑(P U + Q U) : ℂ) * D (kick x i l t U))) = fun t =>
      ∫ U, ((Torus.gauge β U:ℂ)*D U) * (orbitFactor β (componentForce x i l U) (scalar x i U)
        (P U) (Q U) (R U) t:ℂ) ∂prior N := by
  funext t
  let A (U : Field N) := (Torus.gauge β U:ℂ) * ((↑(P U + Q U):ℂ) * D (kick x i l t U))
  have c : Continuous A := (Complex.continuous_ofReal.comp (gauge_continuous β)).mul
    ((Complex.continuous_ofReal.comp (p.add q)).mul (f.comp (kick_cont ..)))
  refine (fixed_turn (x,i) (axisTurn l (-t)) c).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with U
  dsimp only [A,kick]
  rw [fixed_gauge w,b,hit_twice,axis_turn_inv,mul_inv_cancel,hit_one]
  simp only [orbitFactor,Complex.ofReal_mul]
  ring

lemma speed (w : Regular N) (β : ℝ) (f : Continuous D)
    (p : Continuous P) (q : Continuous Q) (r : Continuous R) (b : Transport x i l P Q R) :
    HasDerivAt (fun t => total β (fun U => (↑(P U + Q U) : ℂ) * D (kick x i l t U)))
      (total β (fun U => D U * (↑(β * componentForce x i l U * (P U + Q U) - R U):ℂ))) 0 := by
  have h := force_cont_chan x i l
  have c := scalar_cont x i
  have a := (Complex.continuous_ofReal.comp (gauge_continuous (N:=N) β)).mul f
  have v := compact_diff (f:=fun t U => (Torus.gauge β U:ℂ) * D U *
    (orbitFactor β (componentForce x i l U) (scalar x i U) (P U) (Q U) (R U) t:ℂ))
    (g:=fun t U => (Torus.gauge β U:ℂ) * D U *
      (orbitSpeed β (componentForce x i l U) (scalar x i U) (P U) (Q U) (R U) t:ℂ))
    (fun t => a.mul (Complex.continuous_ofReal.comp (orbit_con β t h c p q r)))
    ((a.comp (f:=fun z : ℝ × Field N => z.2) continuous_snd).mul
      (Complex.continuous_ofReal.comp (speed_con β h c p q r)))
    (fun U t => (orbit_diff β _ _ _ _ _ t).ofReal_comp.const_mul _) 0
  rw [move w β f p q b]
  simpa only [total,orbit_origin,mul_assoc,Function.comp_apply] using v

end Jet

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Sample -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Jet
open Torus.Vacuum.Forest (hit hit_off hit_self)
open LeafTest
variable {D E : Field N → ℂ} {p q : Detector} {l : Axis}

/-- The degree hypothesis is local to the one bond under differentiation. -/
structure Admissible (k : ℤ) (x : Site N) (i : Axis) (D : Field N → ℂ) : Prop where
  cont : Continuous D
  poly : ∀ l U, Poly (count k) (fun t => pad t ^ (8*k.natAbs) * D (kick x i l t U))

lemma det_ok (w : Regular N) (k : ℤ) (x : Site N) (i : Axis) :
    Admissible k x i (determinant k) :=
  ⟨determinant_continuous k,kick_degree w k x i⟩

lemma outside (a : Admissible k x i D) (h : Continuous F) (e : Away x i F) :
    Admissible k x i (fun U => F U * D U) := by
  refine ⟨h.mul a.cont,fun l U => ((a.poly l U).scale (F U)).equiv ?_⟩
  intro t
  rw [kick,e _ _]
  ring

/-- Finite evaluations of a single color component. No Dirac inverse is used. -/
def component (k : ℤ) (x : Site N) (i l : Axis) (D : Field N → ℂ) (U : Field N) :=
  ∑ j : SlotsAt k, (pad (taps k j) ^ (8*k.natAbs) * D (kick x i l (taps k j) U)) *
    XJ.fee (taps k) j

lemma component_cont (k : ℤ) (x : Site N) (i l : Axis) (h : Continuous D) :
    Continuous (component k x i l D) :=
  continuous_finsetSum _ fun _ _ => (continuous_const.mul (h.comp (kick_cont ..))).mul continuous_const

lemma integrate_sample (a : Admissible k x i D) (β : ℝ) (l : Axis) (h : Continuous F) :
    HasDerivAt (fun t => pad t ^ (8*k.natAbs) *
      total β (fun U => F U * D (kick x i l t U)))
      (total β (fun U => F U * component k x i l D U)) 0 := by
  let B (t : ℝ) (U : Field N) := F U * (pad t ^ (8*k.natAbs) * D (kick x i l t U))
  have c (t : ℝ) : Continuous (B t) := h.mul (continuous_const.mul (a.cont.comp (kick_cont ..)))
  have m (t : ℝ) : pad t ^ (8*k.natAbs) * total β (fun U => F U * D (kick x i l t U)) =
      ∑ j, total β (B (taps k j)) * (li (taps k) j).eval (t:ℂ) := by
    have y : (fun U => pad t ^ (8*k.natAbs) * (F U * D (kick x i l t U))) =
        fun U => ∑ j, B (taps k j) U * (li (taps k) j).eval (t:ℂ) := by
      funext U
      rw [mul_left_comm]
      exact sample_poly ((a.poly l U).scale (F U)) (taps_ok k) t
    rw [← total_mul,y,total_sum β (fun j U => B (taps k j) U * (li (taps k) j).eval (t:ℂ)) (fun j => (c _).mul continuous_const)]
    simp only [total_right]
  rw [funext m]
  have r : (fun U => F U * component k x i l D U) =
      fun U => ∑ j, B (taps k j) U * XJ.fee (taps k) j := by
    funext U
    simp only [component,B,mul_sum,mul_assoc]
  rw [r,total_sum β (fun j U => B (taps k j) U * XJ.fee (taps k) j) (fun j => (c _).mul continuous_const)]
  simp only [total_right]
  exact sample_rate (taps k) (fun j => total β (B (taps k j)))

end Jet

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Current -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Jet
open Torus.Vacuum.Forest (hit hit_off hit_self)
open LeafTest
variable {D E : Field N → ℂ} {p q : Detector} {l : Axis}

def chargeAt (x : Site N) (p : Detector) (l : Axis) (U : Field N) : ℂ :=
  color x (perpendicular p.dir p.side) l U

lemma charge_cont (x : Site N) (p : Detector) (l : Axis) : Continuous (chargeAt x p l) :=
  Complex.continuous_ofReal.comp (color_cont ..)

/-- A linear operation on weights. It is defined even at a determinant zero. -/
def insert (k : ℤ) (x : Site N) (p : Detector) (D : Field N → ℂ) (U : Field N) :=
  ∑ l, chargeAt x p l U * component k x p.dir l D U

lemma insert_cont (k : ℤ) (x : Site N) (p : Detector) (d : Continuous D) :
    Continuous (insert k x p D) :=
  continuous_finsetSum _ fun _ _ => (charge_cont ..).mul (component_cont _ _ _ _ d)

lemma one_color (w : Regular N) (β : ℝ) (a : Admissible k x p.dir D) (l : Axis) :
    total β (fun U => chargeAt x p l U * component k x p.dir l D U) =
      total β (fun U => D U * (tick β x p.dir p.side 1 1 l U:ℂ)) := by
  have o : Transport x p.dir l (rearWeight 1 x p.dir l p.side)
      (faceWeight 1 x p.dir l p.side) (flux x p.dir p.side) := by
    intro t U
    rw [rearWeight,faceWeight,rearWeight,faceWeight,front_turn w,rear_same w]
    simp only [sweep,c,b,show denom 1 (-t) = denom 1 t by simp [denom],neg_sq]
    ring
  have y := speed w β a.cont (rear_cont ..) (face_cont ..) (flux_cont ..) o
  have v := (pad_origin (8*k.natAbs)).fun_mul y
  have m := integrate_sample a β l (charge_cont x p l)
  have h : pad 0 = 1 := by norm_num [pad,shield,denom]
  simp only [h,one_pow,zero_mul,zero_add,one_mul,rearWeight,faceWeight,
    backPart,sub_add_cancel] at v
  simp only [tick,rearWeight,faceWeight,one_mul,backPart,sub_add_cancel]
  exact m.unique v

theorem ward_weight (w : Regular N) (β : ℝ) (p : Detector) (a : Admissible k x p.dir D) :
    total β (insert k x p D) =
      total β (fun U => D U * (LeafTest.ward β p.dir p.side).value x U) := by
  let B (l : Axis) (U : Field N) := D U * (tick β x p.dir p.side 1 1 l U:ℂ)
  have e : (fun U => D U * (LeafTest.ward β p.dir p.side).value x U) = fun U => ∑ l, B l U := by
    funext U
    simp only [B,← mul_sum,← Complex.ofReal_sum,LeafTest.ward,LeafTest.response]
    congr 2
    simp only [tick,sum_sub_distrib,sum_const,card_univ,Torus.Axis,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_ofNat,rearWeight,faceWeight,one_mul,backPart,sub_add_cancel,
      ← contract_eq,Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun l _ => by ring
  unfold insert
  rw [e,total_sum β (fun l U => chargeAt x p l U * component k x p.dir l D U)
    (fun l => (charge_cont ..).mul (component_cont _ _ _ _ a.cont)),
    total_sum β B (fun l => a.cont.mul (Complex.continuous_ofReal.comp (tick_cont ..)))]
  exact sum_congr rfl fun l _ => one_color w β a l

end Jet

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Law -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Jet
open Torus.Vacuum.Forest (hit hit_off hit_self)
open LeafTest
variable {D E : Field N → ℂ} {p q : Detector} {l : Axis}

lemma insert_away (k : ℤ) (x : Site N) (p : Detector) (h : Away x p.dir F)
    (D : Field N → ℂ) (U : Field N) :
    insert k x p (fun V => F V * D V) U = F U * insert k x p D U := by
  simp only [insert,component,kick,h _ U,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The multiplier P on a determinant variation represents the insertion Q
after integrating the gauge field. The law works for every admissible weight. -/
structure Law (β : ℝ) (k : ℤ) (x : Site N) (p : Detector) (P Q : Field N → ℝ) : Prop where
  left : Continuous P
  right : Continuous Q
  act : ∀ D, Admissible k x p.dir D →
    total β (fun U => (P U:ℂ) * insert k x p D U) = total β (fun U => (Q U:ℂ) * D U)

lemma original (w : Regular N) (β : ℝ) (k : ℤ) (x : Site N) (p : Detector) :
    Law β k x p (fun _ => 1) (responseR β x p.dir p.side) := by
  refine ⟨continuous_const,resp_ct ..,fun D a => ?_⟩
  simp only [Complex.ofReal_one,one_mul]
  rw [ward_weight w β p a]
  exact congrArg (total β) (funext fun _ => mul_comm ..)

variable {R S : Field N → ℝ}

lemma Law.sub (a : Law β k x p P Q) (b : Law β k x p R S) :
    Law β k x p (fun U => P U - R U) (fun U => Q U - S U) := by
  refine ⟨a.left.sub b.left,a.right.sub b.right,fun D d => ?_⟩
  have ca := a.left
  have cb := b.left
  have f := insert_cont k x p d.cont
  simp only [Complex.ofReal_sub,sub_mul]
  rw [total_sub β (by fun_prop)
      (by fun_prop),a.act D d,b.act D d]
  exact (total_sub β ((Complex.continuous_ofReal.comp a.right).mul d.cont)
    ((Complex.continuous_ofReal.comp b.right).mul d.cont)).symm

def exterior (μ : ℝ) (x : Site N) (U : Field N) : ℂ :=
  Real.exp (μ*(energy U-localLoss x U))

lemma total_tilt (β μ : ℝ) (x : Site N) (F : Field N → ℂ) :
    total β (fun U => (dampLoss μ x U:ℂ) * F U) =
    total (β+μ) (fun U => exterior μ x U * F U) := by
  apply integral_congr_ae
  filter_upwards with U
  have v : Torus.gauge β U * dampLoss μ x U =
      Torus.gauge (β+μ) U * Real.exp (μ*(energy U - localLoss x U)) := by
    rw [dampLoss,Torus.gauge,Torus.gauge,← Real.exp_add,← Real.exp_add]
    congr 1;ring
  rw [← mul_assoc,← Complex.ofReal_mul,v,Complex.ofReal_mul,mul_assoc]
  rfl

lemma Law.shift {μ : ℝ} (w : Regular N) (a : Law (β+μ) k x p P Q) :
    Law β k x p (fun U => dampLoss μ x U * P U) (fun U => dampLoss μ x U * Q U) := by
  refine ⟨(exp_ct ..).mul a.left,(exp_ct ..).mul a.right,fun D d => ?_⟩
  have c : Continuous (exterior μ x) := Complex.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul (energy_continuous.sub (loss_ct x))))
  have z : Away x p.dir (exterior μ x) := by
    intro g U
    simp only [exterior,outside_energy w]
  have u := a.act _ (outside d c z)
  simp only [Complex.ofReal_mul,mul_assoc]
  rw [total_tilt,total_tilt]
  simp only [insert_away k x p z] at u
  simpa only [mul_left_comm,mul_comm,mul_assoc] using u

end Jet

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Damp -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Jet
open Torus.Vacuum.Forest (hit hit_off hit_self)
open LeafTest
variable {D E : Field N → ℂ} {p q : Detector} {l : Axis}

lemma tail_law (w : Regular N) (β μ : ℝ) (k : ℤ) (x : Site N) (p : Detector) (d : ℕ) :
    Law β k x p (fun U => (1 - dampLoss μ x U)^(d+1)) (Ward.rest β μ d x p.dir p.side) := by
  induction d generalizing β with
  | zero =>
    have e : Ward.rest β μ 0 x p.dir p.side = fun U =>
        responseR β x p.dir p.side U - dampLoss μ x U * responseR (β+μ) x p.dir p.side U := by
      funext U;unfold Ward.rest responseR;push_cast;ring
    rw [e]
    simpa only [Nat.zero_add,pow_one,mul_one] using (original w β k x p).sub
      (Law.shift w (original w (β+μ) k x p))
  | succ d ih =>
    have e : Ward.rest β μ (d+1) x p.dir p.side = fun U =>
        Ward.rest β μ d x p.dir p.side U - dampLoss μ x U * Ward.rest (β+μ) μ d x p.dir p.side U := by
      funext U;unfold Ward.rest responseR;push_cast;rw [pow_succ];ring
    have r : (fun U => (1 - dampLoss μ x U)^(d+1+1)) = fun U =>
        (1-dampLoss μ x U)^(d+1) - dampLoss μ x U * (1-dampLoss μ x U)^(d+1) := by
      funext U;rw [pow_succ];ring
    rw [e,r]
    exact (ih β).sub (Law.shift w (ih (β+μ)))

/-- Damping the color coefficients by this scalar incorporates the
cutoff correction into the determinant source. -/
def attenuator (β T : ℝ) (d : ℕ) (x : Site N) (U : Field N) :=
  1 - (1 - dampLoss (β/T) x U)^(d+1)

lemma attenuator_ct (β T : ℝ) (d : ℕ) (x : Site N) :
    Continuous (attenuator β T d x) :=
  continuous_const.sub ((continuous_const.sub (exp_ct ..)).pow _)

lemma between (b : 0 ≤ β) (e : 0 < T) (d : ℕ) (x : Site N) (U : Field N) :
    0 ≤ attenuator β T d x U ∧ attenuator β T d x U ≤ 1 := by
  have v := exp_basic (mul_nonneg (div_nonneg b e.le) (loss_nn x U))
  have r : dampLoss (β/T) x U ≤ 1 := v.2.1
  have p : 0 ≤ dampLoss (β/T) x U := v.1
  exact ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr r) (by linarith)),
    sub_le_self _ (pow_nonneg (sub_nonneg.mpr r) _)⟩

theorem bounded_weight (w : Regular N) (β T : ℝ) (d : ℕ) (p : Detector)
    (a : Admissible k x p.dir D) :
    total β (fun U => (attenuator β T d x U:ℂ) * insert k x p D U) =
      total β (fun U => (boundedWard β T d p).value x U * D U) := by
  have r := (original w β k x p).sub (tail_law w β (β/T) k x p d)
  have z := r.act _ a
  have f (U : Field N) : (boundedWard β T d p).value x U =
      ↑(responseR β x p.dir p.side U - Ward.rest β (β/T) d x p.dir p.side U) := by
    simp only [boundedWard,cutLeg,limitedR,← Complex.ofReal_mul]
    rw [mul_div_cancel₀ _ (Ward.factor_pos d).ne']
  simp only [f]
  exact z

end Jet

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Between -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Jet
open Torus.Vacuum.Forest (hit hit_off hit_self)
open LeafTest
variable {D E : Field N → ℂ} {p q : Detector} {l : Axis}
variable {e : Cut N r}

lemma Admissible.sub (a : Admissible k x i D) (b : Admissible k x i E) :
    Admissible k x i (fun U => D U - E U) :=
  ⟨a.cont.sub b.cont,fun l U => ((a.poly l U).sub (b.poly l U)).equiv fun _ => (mul_sub ..).symm⟩

lemma turned_product (a : Admissible k x i (turn D))
    (m : LinkRP.margin r 2 x) (f : Early e F) :
    Admissible k x i (turn (fun U => F U * D U)) := by
  have v : turn (fun U => F U * D U) = fun U => turn F U * turn D U := by
    funext U;simp only [turn,map_mul]
  rw [v]
  exact outside a (turn_cont f.1) (below e m i f)

lemma turned_sum {ι : Type} [Fintype ι] {A : ι → Field N → ℂ}
    (a : ∀ j, Admissible k x i (turn (A j))) :
    Admissible k x i (turn (fun U => ∑ j, A j U)) := by
  have v : turn (fun U => ∑ j, A j U) = fun U => ∑ j, turn (A j) U := by
    funext U;simp only [turn,map_sum]
  rw [v]
  refine ⟨continuous_finsetSum _ fun j _ => (a j).cont,fun l U => ?_⟩
  simp only [mul_sum]
  exact poly_sum (v:=fun j t => pad t ^ (8*k.natAbs) * turn (A j) (kick x i l t U)) univ
    fun j => (a j).poly l U

lemma reflected_sample (w : Regular N) (e : Cut N r) (m : LinkRP.margin r 2 x)
    (n : LinkRP.margin r 2 y) (k : ℤ) (i j l : Axis) (t : ℝ) (z u : ℂ) :
    Admissible k x i (turn (fun U => z * determinant k (kick y j l t U) * u)) := by
  refine ⟨turn_cont ((continuous_const.mul ((determinant_continuous k).comp
    (kick_cont ..))).mul continuous_const),?_⟩
  intro a U
  have f (V : Field N) : conj (determinant k (kick y j l t (reflectField V))) =
      determinant k (other y j (axisTurn l t) V) := by
    have c := congrFun (turn_det (N:=N) k) (other y j (axisTurn l t) V)
    simpa only [turn,other,twice,kick] using c
  refine ((kick_degree w k x i a (other y j (axisTurn l t) U)).scale (conj z * conj u)).equiv ?_
  intro s
  simp only [turn,map_mul,f,kicked]
  simp only [kick,commutes e m n]
  ring

lemma reflected_component (w : Regular N) (e : Cut N r) (m : LinkRP.margin r 2 x)
    (n : LinkRP.margin r 2 y) (k : ℤ) (i j l : Axis) :
    Admissible k x i (turn (component k y j l (determinant k))) := by
  unfold component
  exact turned_sum (A:=fun t U =>
    (pad (taps k t) ^ (8*k.natAbs) * determinant k (kick y j l (taps k t) U)) *
        XJ.fee (taps k) t) (fun t => reflected_sample w e m n k i j l _ _ _)

lemma charge_early (e : Cut N r) (n : LinkRP.margin r 2 y) (q : Detector) (l : Axis) :
    Early e (chargeAt y q l) := by
  refine ⟨charge_cont ..,fun U => ?_⟩
  have h (j : Axis) (z : Corners) : blades (LinkRP.fill (early e U)) y j z =
      blades U y j z := leaf_same e U n _ _ _ _
  simp only [chargeAt,color_sum,h]

lemma reflected_insert (w : Regular N) (e : Cut N r) (m : LinkRP.margin r 2 x)
    (n : LinkRP.margin r 2 y) (k : ℤ) (i : Axis) (q : Detector) :
    Admissible k x i (turn (insert k y q (determinant k))) :=
  turned_sum (A:=fun l U => chargeAt y q l U * component k y q.dir l (determinant k) U)
    (fun l => turned_product (reflected_component w e m n k i q.dir l) m (charge_early e n q l))

end Jet

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Action -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Jet
open Torus.Vacuum.Forest (hit hit_off hit_self)
open LeafTest
variable {D E : Field N → ℂ} {p q : Detector} {l : Axis}

/-- A weight operation with a local Ward representative. The last
condition allows evaluation against a second, reflected source. -/
structure Source (β : ℝ) (k : ℤ) where
  field : LeafTest
  act : ∀ {N : Shape}, Site N → (Field N → ℂ) → Field N → ℂ
  cont : ∀ {N : Shape} (x : Site N) {D}, Continuous D → Continuous (act x D)
  external : ∀ {N : Shape} (x : Site N) (F D : Field N → ℂ),
    (∀ i, Away x i F) → act x (fun U => F U * D U) = fun U => F U * act x D U
  value : ∀ {N : Shape} (_w : Regular N) (x : Site N) (D : Field N → ℂ),
    (∀ i, Admissible k x i D) →
    total β (act x D) = total β (fun U => field.value x U * D U)
  valid : ∀ {N : Shape} {r : ℕ} (_w : Regular N) (_e : Cut N r) {x y : Site N},
    LinkRP.margin r 2 x → LinkRP.margin r 2 y → ∀ i,
    Admissible k x i (turn (act y (determinant k)))

namespace Source
def scalar (β : ℝ) (k : ℤ) (A : LeafTest) : Source β k where
  field := A
  act x D U := A.value x U * D U
  cont x _ h := (A.cont x).mul h
  external x F D _ := funext fun U => mul_left_comm _ _ _
  value _ _ _ _ := rfl
  valid w e x y m n i := turned_product (D:=determinant k) (by rw [turn_det]; exact det_ok w k _ i) m (A.supported e n)

def sub (S J : Source β k) : Source β k where
  field := S.field.sub J.field
  act x D U := S.act x D U - J.act x D U
  cont x _ h := (S.cont x h).sub (J.cont x h)
  external x F D h := by
    funext U
    rw [S.external x F D h,J.external x F D h,mul_sub]
  value w x D a := by
    have u := (a 0).cont
    rw [total_sub β (S.cont x u) (J.cont x u),S.value w x D a,J.value w x D a]
    simp only [LeafTest.sub,sub_mul]
    exact (total_sub β ((S.field.cont x).mul u) ((J.field.cont x).mul u)).symm
  valid w e x y m n i := by
    have r : turn (fun U => S.act y (determinant k) U - J.act y (determinant k) U) =
        fun U => turn (S.act y (determinant k)) U - turn (J.act y (determinant k)) U := by
      funext U;simp only [turn,map_sub]
    rw [r]
    exact (S.valid w e m n i).sub (J.valid w e m n i)
end Source

end Jet

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Sources -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Jet
open Torus.Vacuum.Forest (hit hit_off hit_self)
open LeafTest
variable {D E : Field N → ℂ} {p q : Detector} {l : Axis}

lemma attenuator_early (β T : ℝ) (d : ℕ) (e : Cut N r) (m : LinkRP.margin r 2 x) :
    Early e (fun U => (attenuator β T d x U:ℂ)) := by
  refine ⟨Complex.continuous_ofReal.comp (attenuator_ct ..),fun U => ?_⟩
  have h (j : Axis) (z : Corners) : blades (LinkRP.fill (early e U)) x j z =
      blades U x j z := leaf_same e U m _ _ _ _
  simp only [attenuator,dampLoss,localLoss,h]

namespace Source

def bare (β : ℝ) (k : ℤ) (p : Detector) : Source β k where
  field := LeafTest.ward β p.dir p.side
  act x D := insert k x p D
  cont x _ h := insert_cont k x p h
  external x F D h := funext (insert_away k x p (h _) D)
  value w x D a := by
    rw [ward_weight w β p (a _)]
    exact congrArg (total β) (funext fun _ => mul_comm ..)
  valid w e _ _ m n i := reflected_insert w e m n k i p

def cut (β T : ℝ) (d : ℕ) (k : ℤ) (p : Detector) : Source β k where
  field := boundedWard β T d p
  act x D U := (attenuator β T d x U:ℂ) * insert k x p D U
  cont x _ h := (Complex.continuous_ofReal.comp (attenuator_ct ..)).mul (insert_cont k x p h)
  external x F D h := by
    funext U;rw [insert_away k x p (h _),mul_left_comm]
  value w _ _ a := bounded_weight w β T d p (a _)
  valid w e _ _ m n i := turned_product (reflected_insert w e m n k i p) m
    (attenuator_early β T d e n)

/-- Dressed source for a matching test, with the predicted coefficient
kept inside the same operation on the weight. -/
def mismatch (β T : ℝ) (d : ℕ) (k : ℤ) (p : Detector) :=
  (cut β T d k p).sub (scalar β k ((cloverAt β p.label).scale (anomaly k / (β:ℂ))))

def uncut (β : ℝ) (k : ℤ) (p : Detector) :=
  (bare β k p).sub (scalar β k ((cloverAt β p.label).scale (anomaly k / (β:ℂ))))

end Source

end Jet

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Pair -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Jet
open Torus.Vacuum.Forest (hit hit_off hit_self)
open LeafTest
variable {D E : Field N → ℂ} {p q : Detector} {l : Axis}

lemma swap_turn (β : ℝ) (f : Continuous F) (g : Continuous G) :
    total β (fun U => F U * turn G U) = conj (total β (fun U => turn F U * G U)) := by
  rw [← turn_total β (show Continuous (fun U => turn F U * G U) from (turn_cont f).mul g)]
  apply congrArg (total β)
  funext U
  simp only [turn,map_mul,starRingEnd_self_apply,twice]

namespace Source
variable (S J : Source β k)

def mean (x : Site N) := total β (S.act x (determinant k)) / Z N β k

def paired (x y : Site N) :=
  total β (S.act x (turn (J.act y (determinant k)))) / Z N β k

def connected (x y : Site N) := S.paired J x y - S.mean x * conj (J.mean y)

lemma mean_value (w : Regular N) (x : Site N) :
    S.mean x = expectation β k (S.field.value x) := by
  rw [mean,S.value w x _ (det_ok w k x)]
  simpa only [mul_comm] using total_det β k (S.field.value x)

lemma with_spectator (w : Regular N) (y : Site N) (f : Continuous F)
    (o : ∀ i, Away y i F) :
    total β (fun U => F U * J.act y (determinant k) U) / Z N β k =
      expectation β k (fun U => J.field.value y U * F U) := by
  rw [← J.external y F _ o,J.value w y _ (fun i => outside (det_ok w k y i) f (o i)),
    ← total_det]
  apply congrArg (· / _)
  apply congrArg (total β)
  funext U;ring

theorem paired_value (w : Regular N) (e : Cut N r) (m : LinkRP.margin r 2 x)
    (n : LinkRP.margin r 2 y) :
    S.paired J x y = innerRP β k (S.field.value x) (J.field.value y) := by
  have f := S.field.supported e m
  rw [paired,S.value w _ _ (J.valid w e m n),
    swap_turn β f.1 (J.cont y (determinant_continuous k))]
  nth_rw 1 [← real_partition N β k]
  rw [← map_div₀,J.with_spectator w y (turn_cont f.1) (fun i => below e n i f)]
  exact (hermitian β k f.1 (J.field.cont y)).symm

end Source

end Jet

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Connect -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Jet
open Torus.Vacuum.Forest (hit hit_off hit_self)
open LeafTest
variable {D E : Field N → ℂ} {p q : Detector} {l : Axis}

theorem center_pair (b : 0 ≤ β) (k : ℤ) (f : Continuous F) (g : Continuous G) :
    innerRP β k (center β k F) (center β k G) =
      innerRP β k F G - expectation β k F * conj (expectation β k G) := by
  have z : Continuous (center β k F) := f.sub continuous_const
  change innerRP β k (center β k F) (fun U => G U - expectation β k G) = _
  rw [inner_sub_right β k g continuous_const z,center_orth b k f,sub_zero]
  unfold center
  rw [inner_sub_left β k f continuous_const g]
  have c : innerRP β k (fun _ => expectation β k F) G =
      expectation β k F * conj (expectation β k G) := by
    rw [← turn_mean β k g,innerRP,← expect_factor]
    rfl
  rw [c]

namespace Source
variable (S J : Source β k)

theorem connected_value (b : 0 ≤ β) (w : Regular N) (e : Cut N r)
    (m : LinkRP.margin r 2 x) (n : LinkRP.margin r 2 y) :
    S.connected J x y = innerRP β k (S.field.centered β k x) (J.field.centered β k y) := by
  rw [connected,paired_value S J w e m n,mean_value S w,mean_value J w,
    LeafTest.centered,LeafTest.centered,center_pair b k (S.field.cont x) (J.field.cont y)]

lemma connected_overlap (b : 0 ≤ β) (w : Regular N) (e : Cut N r)
    (m : LinkRP.margin r 2 x) (n : LinkRP.margin r 2 y) :
    S.connected J x y = overlap β k (S.field.centered β k x) (J.field.centered β k y) := by
  rw [connected_value S J b w e m n,overlap,← hermitian β k
    (S.field.center_cont ..) (J.field.center_cont ..)]
  ring

theorem square (b : 0 ≤ β) (w : Regular N) (e : Cut N r) (m : LinkRP.margin r 2 x) :
    S.connected S x x = (↑(normRP β k (S.field.centered β k x)^2) : ℂ) := by
  have h : Early e (S.field.centered β k x) := early_center β k (S.field.supported e m)
  rw [connected_value S S b w e m m,h.square b k]
  exact Complex.ext rfl (Complex.nonneg_iff.mp (h.pos b k)).2.symm
end Source

end Jet

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Balance -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Jet
open Torus.Vacuum.Forest (hit hit_off hit_self)
open LeafTest
variable {D E : Field N → ℂ} {p q : Detector} {l : Axis}

def predicted (β : ℝ) (k : ℤ) : ℝ := (k:ℝ)/Real.pi/β

lemma coefficient_complex (β : ℝ) (k : ℤ) :
    anomaly k / (β:ℂ) = Complex.I * (predicted β k:ℂ) := by
  simp only [anomaly,predicted,Complex.ofReal_div,Complex.ofReal_intCast,mul_div_assoc]

lemma predicted_norm (β : ℝ) (k : ℤ) :
    ‖anomaly k / (β:ℂ)‖^2 = predicted β k ^ 2 := by
  rw [coefficient_complex,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,sq_abs]

lemma projected (β : ℝ) (k : ℤ) (z : ℂ) :
    (conj (anomaly k / (β:ℂ)) * z).re = predicted β k * z.im := by
  simp [coefficient_complex,Complex.mul_re,Complex.mul_im]

/-- The only mixed term is the imaginary part of a single connected
source response. This identity is valid also for a marked time link. -/
theorem decomposition (b : 0 ≤ β) (w : Regular N) (e : Cut N r)
    (m : LinkRP.margin r 2 x) (T : ℝ) (d : ℕ) (k : ℤ) (p : Detector) :
    let S := Source.cut β T d k p
    let G := Source.scalar β k (cloverAt β p.label)
    let R := Source.mismatch β T d k p
    (R.connected R x x).re =
      (S.connected S x x).re + (predicted β k)^2 * (G.connected G x x).re -
        2 * (predicted β k * (S.connected G x x).im) := by
  intro S G R
  rw [R.square b w e m,S.square b w e m,G.square b w e m,
    S.connected_overlap G b w e m m,Complex.ofReal_re,Complex.ofReal_re,Complex.ofReal_re]
  change normRP β k ((S.field.sub (G.field.scale (anomaly k / (β:ℂ)))).centered β k x)^2 = _
  have f : Early e (S.field.centered β k x) := early_center β k (S.field.supported e m)
  have g : Early e (G.field.centered β k x) := early_center β k (G.field.supported e m)
  rw [center_sub,center_scale,rp_quadratic b k f g,predicted_norm,projected]

end Jet

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Test -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Jet
open Torus.Vacuum.Forest (hit hit_off hit_self)
open LeafTest
variable {D E : Field N → ℂ} {p q : Detector} {l : Axis}
variable {ρ η : ℝ} {α : Type*} {H : Filter α} {w : α → Mesh 1}

lemma wide_aux (h : L ∈ sizes) (r : 0 < ρ) :
    ∀ᶠ o : Mesh 1 in approach thermalNode L, Wide (shortShape ρ o) := by
  let A := doubleArm L r
  let U := physicalArm h 0
  let V := physicalArm h 1
  exact (rect_limit A U V (spacing L)).eventually (wide_eventually (rect_pos A U V))

/-- One real number computed solely with full determinants, clovers
and the local attenuation. The definition does not use the force. -/
def responseSquare (η : ℝ) (d : ℕ) (k : ℤ) (ρ : ℝ) (o : Mesh 1) (p : Detector) :=
  let z := Source.mismatch (beta 1 o.a) (o.a^(-η)) d k p
  (z.connected z (edgeSite ρ o) (edgeSite ρ o)).re

lemma response_value {o : Mesh 1} (h : Wide (shortShape ρ o)) (η : ℝ) (d : ℕ)
    (k : ℤ) (p : Detector) :
    responseSquare η d k ρ o p = sharpAt k ρ o (trimmed η d k o p)^2 := by
  unfold responseSquare
  dsimp only [edgeSite]
  rw [Source.square _ (beta_pos o).le (wide_regular h) (edge_cut ρ o) (edge_margin ρ o),
    Complex.ofReal_re]
  rfl

theorem matching_iff (k : ℤ) (h : L ∈ sizes) (p : 0 < ρ) (t : 0 < η)
    (y : 8 < η * d) (v : Tendsto w H (approach thermalNode L)) (J : α → Detector) :
    Tendsto (fun j => residueSquare k ρ (w j) (J j) / (w j).a^8) H (𝓝 0) ↔
    Tendsto (fun j => responseSquare η d k ρ (w j) (J j) / (w j).a^8) H (𝓝 0) := by
  rw [trim_iff k h p t y v J]
  refine tendsto_congr' ?_
  filter_upwards [v.eventually (wide_aux h p)] with j g
  rw [response_value g]

end Jet

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Distinct -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Jet
open Torus.Vacuum.Forest (hit hit_off hit_self)
open LeafTest
variable {D E : Field N → ℂ} {p q : Detector} {l : Axis}

lemma commute {g h : SU} (e : x ≠ y) (i j : Axis) (U : Field N) :
    hit (x,i) g (hit (y,j) h U) = hit (y,j) h (hit (x,i) g U) := by
  have m : (x,i) ≠ (y,j) := fun r => e (congrArg Prod.fst r)
  funext z
  by_cases a : z = (x,i)
  · rw [a,hit_self,hit_off m,hit_off m,hit_self]
  by_cases t : z = (y,j)
  · rw [t,hit_off m.symm,hit_self,hit_self,hit_off m.symm]
  rw [hit_off a,hit_off t,hit_off t,hit_off a]

lemma admissible_sum {ι : Type} [Fintype ι] {A : ι → Field N → ℂ}
    (a : ∀ j, Admissible k x i (A j)) :
    Admissible k x i (fun U => ∑ j, A j U) := by
  refine ⟨continuous_finsetSum _ fun j _ => (a j).cont,fun l U => ?_⟩
  simp only [mul_sum]
  exact poly_sum (v:=fun j t => pad t ^ (8*k.natAbs) * A j (kick x i l t U)) univ
    fun j => (a j).poly l U

lemma distinct_component (e : x ≠ y) (a : Admissible k x i D) (j l : Axis) :
    Admissible k x i (component k y j l D) := by
  refine admissible_sum (A:=fun t U => (pad (taps k t) ^ (8*k.natAbs) *
    D (kick y j l (taps k t) U)) * XJ.fee (taps k) t) ?_
  intro t
  refine ⟨(continuous_const.mul (a.cont.comp (kick_cont ..))).mul continuous_const,?_⟩
  intro c U
  refine ((a.poly c (kick y j l (taps k t) U)).scale
    (pad (taps k t) ^ (8*k.natAbs) * XJ.fee (taps k) t)).equiv ?_
  intro s
  simp only [kick,commute e i j]
  ring

lemma distinct_insert (e : x ≠ y) (c : Clear x i y) (a : Admissible k x i D) (q : Detector) :
    Admissible k x i (insert k y q D) := by
  refine admissible_sum (A:=fun l U => chargeAt y q l U * component k y q.dir l D U) ?_
  intro l
  refine outside (distinct_component e a q.dir l) (charge_cont ..) ?_
  intro g U
  simp only [chargeAt,color_sum,c g U]

end Jet

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Stable -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Jet
open Torus.Vacuum.Forest (hit hit_off hit_self)
open LeafTest
variable {D E : Field N → ℂ} {p q : Detector} {l : Axis}

namespace Source

/-- A source preserves the one-bond polynomial class at all distant marks. -/
def Stable (S : Source β k) :=
  ∀ {N : Shape} {x y : Site N} {i : Axis} {D : Field N → ℂ},
    x ≠ y → Clear x i y → Admissible k x i D → Admissible k x i (S.act y D)

lemma bare_stable (β : ℝ) (k : ℤ) (p : Detector) : Stable (bare β k p) := by
  intro N x y i D e c a
  exact distinct_insert e c a p

lemma cut_stable (β T : ℝ) (d : ℕ) (k : ℤ) (p : Detector) : Stable (cut β T d k p) := by
  intro N x y i D e c a
  refine outside (distinct_insert e c a p)
    (Complex.continuous_ofReal.comp (attenuator_ct ..)) ?_
  intro g U
  simp only [attenuator,dampLoss,localLoss,c g U]

lemma scalar_stable (β : ℝ) (k : ℤ) (A : LeafTest) : Stable (scalar β k A) := by
  intro N x y i D _ c a
  exact outside a (A.cont y) (fun g U => A.localize _ _ _ _ (c g U))

lemma Stable.sub {S J : Source β k} (h : S.Stable) (g : J.Stable) : (S.sub J).Stable := by
  intro N x y i D e c a
  exact (h e c a).sub (g e c a)

def constant (z : ℂ) : LeafTest where
  value _ _ := z
  cont _ := continuous_const
  shift _ _ _ := rfl
  localize _ _ _ _ _ := rfl

def centeredAt (S : Source β k) (x : Site N) :=
  S.sub (scalar β k (constant (S.mean x)))

lemma Stable.centeredAt {S : Source β k} (h : S.Stable) (x : Site N) :
    (S.centeredAt x).Stable := h.sub (scalar_stable β k _)

lemma center_field (w : Regular N) (S : Source β k) (x : Site N) :
    (S.centeredAt x).field.value x = S.field.centered β k x := by
  simp only [centeredAt,sub,scalar,LeafTest.sub,constant,mean_value S w,LeafTest.centered]
  rfl

lemma mismatch_stable (β T : ℝ) (d : ℕ) (k : ℤ) (p : Detector) :
    Stable (mismatch β T d k p) := by
  unfold mismatch
  apply Stable.sub
  · exact cut_stable β T d k p
  exact scalar_stable β k _

end Source

end Jet

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Word -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Jet
open Torus.Vacuum.Forest (hit hit_off hit_self)
open LeafTest
variable {D E : Field N → ℂ} {p q : Detector} {l : Axis}
variable {sites : Fin n → Site N} {J : Fin n → Source β k}
variable {u v : Fin n}

lemma unique_site (h : Shell.Fits sites) (q : u ≠ v) : sites u ≠ sites v := by
  intro z
  have l (i : Fin n) : atlas sites (i,fun _ => 3) = sites i := by
    funext d
    simp [Shell.atlas,Shell.offset,centerOffset]
  exact q (congrArg Prod.fst (h ((l u).trans (z.trans (l v).symm))))

/-- Apply one operation to the full weight for each listed mark. -/
def word (sites : Fin n → Site N) (J : Fin n → Source β k) :
    List (Fin n) → Field N → ℂ
  | [] => determinant k
  | u :: l => (J u).act (sites u) (word sites J l)

lemma word_cont (sites : Fin n → Site N) (J : Fin n → Source β k) (l : List (Fin n)) :
    Continuous (word sites J l) := by
  induction l with
  | nil => exact determinant_continuous _
  | cons i l ih => exact (J i).cont _ ih

lemma word_admissible (w : Wide N) (h : Shell.Fits sites) (s : ∀ j, (J j).Stable)
    (l : List (Fin n)) (q : u ∉ l) (i : Axis) :
    Admissible k (sites u) i (word sites J l) := by
  induction l with
  | nil => exact det_ok (wide_regular w) k _ _
  | cons j l ih =>
    have y : u ≠ j := fun r => q (by simp [r])
    exact s j (unique_site h y) (site_clear w h y i)
      (ih (fun e => q (List.mem_cons_of_mem _ e)))

lemma local_away (w : Wide N) (h : Shell.Fits sites) (q : u ≠ v)
    (i : Axis) (A : LeafTest) : Away (sites u) i (A.value (sites v)) :=
  fun g U => A.localize _ _ _ _ (site_clear w h q i g U)

theorem word_integral (w : Wide N) (h : Shell.Fits sites) (s : ∀ j, (J j).Stable)
    (l : List (Fin n)) (q : l.Nodup) (f : Continuous F)
    (o : ∀ j ∈ l, ∀ i, Away (sites j) i F) :
    total β (fun U => F U * word sites J l U) / Z N β k =
      expectation β k (fun U => F U * ∏ j ∈ l.toFinset, (J j).field.value (sites j) U) := by
  induction l generalizing F with
  | nil =>
    simp only [word,List.toFinset_nil,prod_empty,mul_one]
    simpa only [mul_comm] using total_det β k F
  | cons j l ih =>
    obtain ⟨z,v⟩ := List.nodup_cons.mp q
    have p := o j (by simp)
    have a (i : Axis) := outside (word_admissible w h s l z i) f (p i)
    rw [word,← (J j).external _ _ _ p,(J j).value (wide_regular w) _ _ a]
    let G (U : Field N) := (J j).field.value (sites j) U * F U
    have g : Continuous G := ((J j).field.cont _).mul f
    have t : ∀ b ∈ l, ∀ i, Away (sites b) i G := by
      intro b m i r U
      have y : b ≠ j := fun a => z (a ▸ m)
      simp only [G,local_away w h y i (J j).field r U,o b (List.mem_cons_of_mem _ m) i r U]
    simp only [← mul_assoc,List.toFinset_cons,prod_insert (by simpa using z : j ∉ l.toFinset)]
    rw [ih v g t]
    apply congrArg (expectation β k)
    funext U
    unfold G;ring

end Jet

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Many -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Jet
open Torus.Vacuum.Forest (hit hit_off hit_self)
open LeafTest
variable {D E : Field N → ℂ} {p q : Detector} {l : Axis}
variable {sites : Fin n → Site N} {J : Fin n → Source β k}
variable {u v : Fin n}

def mixedWord (sites : Fin n → Site N) (J : Fin n → Source β k) (l : List (Fin n)) :=
  total β (word sites (fun j => (J j).centeredAt (sites j)) l) / Z N β k

theorem mixed_value (w : Wide N) (h : Shell.Fits sites) (s : ∀ j, (J j).Stable)
    (l : List (Fin n)) (q : l.Nodup) :
    mixedWord sites J l = centeredProduct β k l.toFinset sites (fun j => (J j).field) := by
  let K := fun j => (J j).centeredAt (sites j)
  have t (j) : (K j).Stable := Source.Stable.centeredAt (s j) _
  have e := word_integral w h t l q (F:=fun _ => 1) continuous_const (fun _ _ _ _ _ => rfl)
  simp only [one_mul,K,Source.center_field (wide_regular w)] at e
  exact e

/-- Exact order independence is a theorem after gauge integration. -/
theorem mixed_order (w : Wide N) (h : Shell.Fits sites) (s : ∀ j, (J j).Stable)
    {l m : List (Fin n)} (a : l.Nodup) (b : m.Nodup) (e : l.toFinset = m.toFinset) :
    mixedWord sites J l = mixedWord sites J m := by
  rw [mixed_value w h s l a,mixed_value w h s m b,e]

def allRead (sites : Fin n → Site N) (J : Fin n → Source β k) :=
  mixedWord sites J (univ : Finset (Fin n)).toList

theorem all_value (w : Wide N) (h : Shell.Fits sites) (s : ∀ j, (J j).Stable) :
    allRead sites J = centeredProduct β k univ sites (fun j => (J j).field) := by
  unfold allRead
  rw [mixed_value w h s _ (nodup_toList _),toList_toFinset]

def onMesh (k : ℤ) (I : Fin n → Detector) (o : Observation 1 n) :=
  let β := beta 1 o.grid.a
  unitCurrent o.grid.a β k ^ n * allRead o.node (fun i => Source.bare β k (I i))

theorem currents (k : ℤ) (I : Fin n → Detector) (o : Observation 1 n)
    (t : Wide o.grid.sides) (h : Shell.Fits o.node) :
    onMesh k I o = currentMoment k o.grid univ o.node I := by
  dsimp only [onMesh]
  have s (j) : (Source.bare (beta 1 o.grid.a) k (I j)).Stable :=
    Source.bare_stable _ _ _
  rw [all_value t h s]
  unfold currentMoment trial centeredProduct moment
  rw [← expect_factor]
  apply congrArg (expectation _ _)
  funext U
  simp only [Jtest,LeafTest.insertion,center_scale,prod_mul_distrib,prod_const,card_univ,
    Fintype.card_fin]
  rfl

end Jet

end YMCS.Marked.XJ.Match.Cross
end

/-! ## Schedule -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart
open Ward
variable {N M : Shape} {β a T : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}
variable {P Q : Field N → ℝ}

namespace Jet
open Torus.Vacuum.Forest (hit hit_off hit_self)
open LeafTest
variable {D E : Field N → ℂ} {p q : Detector} {l : Axis}
variable {ρ δ η : ℝ} {B : Set Period} {D : ∀ n, Set (Locations n)} {F : ℝ → Prescription}

def Tested (η : ℝ) (d : ℕ) (k : ℤ) (δ : ℝ) (B : Set Period) (F : ℝ → Prescription) :=
  ∀ L ∈ B, L ∈ sizes → ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ε ∧ ∀ p : Label,
    Tendsto (fun a => responseSquare η d k ρ (referenceBox L a) ((F a).pick p) /
      (referenceBox L a).a^8) (schedule δ) (𝓝 0)

lemma six_iff (h : L ∈ sizes) (t : 0 < η) (y : 8 < η * d) (b : 0 < ρ)
    (k : ℤ) (δ : ℝ) (F : ℝ → Prescription) :
    Tendsto (batch k ρ F L) (schedule δ) (𝓝 0) ↔
    ∀ p : Label, Tendsto (fun a => responseSquare η d k ρ (referenceBox L a) ((F a).pick p) /
      (referenceBox L a).a^8) (schedule δ) (𝓝 0) := by
  have r := (reference_limit h).mono_left (show schedule δ ≤ 𝓝[>] 0 from inf_le_left)
  constructor
  · intro e p
    refine (matching_iff k h b t y r (fun a => (F a).pick p)).mp ?_
    have g (a : ℝ) (q : Label) :
        0 ≤ residueSquare k ρ (referenceBox L a) ((F a).pick q) / (referenceBox L a).a^8 :=
      div_nonneg (sq_nonneg _) (pow_nonneg (referenceBox L a).pos.le _)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e
      (fun a => g a p) (fun a => single_le_sum (fun q _ => g a q) (mem_univ p))
  intro e
  have z (p : Label) := (matching_iff k h b t y r (fun a => (F a).pick p)).mpr (e p)
  unfold batch
  simpa only [sum_const_zero] using tendsto_finsetSum univ (fun p _ => z p)

theorem tested_iff (t : 0 < η) (y : 8 < η * d) :
    Tested η d k δ B F ↔ Calibrated k δ B F := by
  constructor
  · intro e L m h ε p
    obtain ⟨ρ,b,l,r⟩ := e L m h ε p
    exact ⟨ρ,b,l,(six_iff h t y b k δ F).mpr r⟩
  intro e L m h ε p
  obtain ⟨ρ,b,l,r⟩ := e L m h ε p
  exact ⟨ρ,b,l,(six_iff h t y b k δ F).mp r⟩

def scheduled (k : ℤ) (F : ℝ → Prescription) (P : Fin n → Label)
    (L : Period) (A : Locations n) (a : ℝ) :=
  onMesh k ((F a).pick ∘ P) (rounded (referenceBox L a) A)

lemma scheduled_eq (k : ℤ) (F : ℝ → Prescription) (P : Fin n → Label)
    {X : Samples n} (h : X ∈ separated n) (δ : ℝ) :
    scheduled k F P X.1 X.2 =ᶠ[schedule δ] jointTrial k F P X.1 X.2 := by
  have m : Tendsto (referenceBox X.1) (schedule δ) (approach thermalNode X.1) :=
    (reference_limit h.1).mono_left inf_le_left
  have f := round_limit (X:=X) (A:=fun _ => X.2) h.1 m tendsto_const_nhds
  filter_upwards [m.eventually (wide_eventually h.1),f.eventually (tiles_fit h)] with a t w
  exact currents k _ _ t w

def Settled (k : ℤ) (δ : ℝ) (F : ℝ → Prescription) (B : Set Period)
    (D : ∀ n, Set (Locations n)) :=
  ∀ n, 2 ≤ n → ∀ P : Fin n → Label, ∀ L ∈ B, L ∈ sizes → ∀ A ∈ D n,
    ∃ z, Tendsto (scheduled k F P L A) (schedule δ) (𝓝 z)

theorem settled_iff (d : SampleLists D) :
    Settled k δ F B D ↔ WardLimits k δ F B D := by
  unfold Settled WardLimits
  refine forall_congr' fun n => forall_congr' fun _ => forall_congr' fun P =>
    forall_congr' fun L => forall_congr' fun _ => forall_congr' fun h =>
      forall_congr' fun A => forall_congr' fun f => exists_congr fun z => ?_
  exact tendsto_congr' (scheduled_eq k F P (strict_clear h ((d n).1 f)) δ)

/-- Under the six two-source limits, the remaining tests are the slice
regularity condition and convergence of full determinant readings for arbitrary
words, including off-diagonal clovers. The hypotheses are open. -/
theorem fixed_torus (k : ℤ) {g R : ℝ} (u : 0 < g) (v : 0 < R)
    (h : k ≠ 0) (b : BoxList B) (f : SampleLists D) (p : 0 < δ)
    (t : 0 < η) (y : 8 < η * d) (r : Tested η d k.natAbs δ B F) :
    FixedTorusLimit g k R ↔ OneMove k.natAbs ∧ Settled k.natAbs δ F B D := by
  rw [settled_iff f]
  exact ward_construction k u v h b f p ((tested_iff t y).mp r)

end Jet

end YMCS.Marked.XJ.Match.Cross
end
