import SignedFiveHeatedClover
import CloverShellGram
import HaarPivot
import Mathlib.Analysis.Calculus.ParametricIntegral
import YMCSOrbit
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Currents of the heavy Wilson regulator

The exact finite-source formula is in Cube and Linear. The weak contact criterion
is in Target. Positive and Rate give the remaining pair estimates. The last
section proves the cancellation of the transverse zero mode of the divergence.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half half_conj)
variable {N : Shape} {β t u s : ℝ} {k : ℤ} {L : Period}
variable {x y : Site N} {i j : Axis} {U V : Field N}
variable {r m n d : ℕ} {F G : Field N → ℂ}

/-! ## Fan -/
section
open Torus.Vacuum.Forest
/-- Four positive face loops, each starting with the marked outgoing link.
The two booleans select the transverse axis and the sign of that step. -/
def cross (i : Axis) (b : Bool) := if b then i+2 else i+1

def fan (U : Field N) (x : Site N) (i : Axis) (b : Corners) :=
  Half.loopAt U x i (cross i b.1) false b.2

lemma cross_ne (i : Axis) (b : Bool) : cross i b ≠ i := by
  fin_cases i <;> cases b <;> decide

lemma swap_loop (U : Field N) (x : Site N) (i j : Axis) (a b : Bool) :
    Half.loopAt U x i j a b = (Half.loopAt U x j i b a)⁻¹ := by
  unfold Half.loopAt
  group

lemma fan_next (U : Field N) (x : Site N) (i : Axis) (b : Bool) :
    fan U x i (false,b) =
      Half.orient false b (blades U x (i+2) (false,b)) := by
  have a : i+2+1=i := by fin_cases i <;> decide
  have c : i+2+2=i+1 := by fin_cases i <;> decide
  cases b <;> simp [fan,cross,blades,a,c,Half.oriented,Half.orient]

lemma fan_prev (U : Field N) (x : Site N) (i : Axis) (b : Bool) :
    fan U x i (true,b) =
      (Half.orient b false (blades U x (i+1) (b,false)))⁻¹ := by
  have a : i+1+1=i+2 := by fin_cases i <;> decide
  have c : i+1+2=i := by fin_cases i <;> decide
  cases b <;> simp [fan,cross,blades,a,c,Half.oriented,Half.orient] <;>
    exact swap_loop ..

lemma reverse_half (A : SU) : halfTrace A⁻¹ = halfTrace A := by
  unfold halfTrace
  rw [show (A⁻¹).val = Matrix.conjTranspose A.val from rfl,Matrix.trace_conjTranspose,real_trace]

lemma reverse_loss (A : SU) : loss A⁻¹ = loss A := by simp [loss,reverse_half]

lemma fan_origin (U : Field N) (x : Site N) (i : Axis) (b : Corners) :
    ∃ j c, loss (fan U x i b) = loss (blades U x j c) := by
  rcases b with ⟨_|_,t⟩
  · refine ⟨i+2,(false,t),?_⟩
    cases t <;> simp [fan_next,Half.orient,reverse_loss]
  · refine ⟨i+1,(t,false),?_⟩
    cases t <;> simp [fan_prev,Half.orient,reverse_loss]

lemma fan_lift {α : Type*} {A B : α → Field N} {x y : Site N}
    (e : ∀ a i c, blades (A a) x i c = blades (B a) y i c)
    (a : α) (i : Axis) : fan (A a) x i = fan (B a) y i := by
  funext b
  rcases b with ⟨_|_,t⟩ <;> simp only [fan_next,fan_prev,e]

/-- Wilson force contracted with a clover, before multiplying by β. -/
def force (x : Site N) (i : Axis) (U : Field N) : ℝ :=
  4 * Stencil.component (blades U x i) (fan U x i)

theorem cap (c : ∀ j z, loss (blades U x j z) ≤ s) :
    |force x i U| ≤ 8*s := by
  have h (b : Corners) : loss (fan U x i b) ≤ s := by
    obtain ⟨j,d,e⟩ := fan_origin U x i b
    exact e.le.trans (c j d)
  rw [force,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith only [local_cap _ _ (c i) h]

end


/-! ## Local -/
section
lemma force_dep (e : ∀ j z, blades U x j z = blades V y j z) (i : Axis) :
    force x i U = force y i V := by
  have h := fan_lift (A:=fun _ : Unit => U) (B:=fun _ => V) (x:=x) (y:=y)
    (fun _ => e) () i
  rw [force,force,h,funext (e i)]

lemma translate (v x : Site N) (i : Axis) (U : Field N) :
    force x i (slide v U) = force (addr v x) i U := by
  apply force_dep
  intro j z
  simp only [blades,leaf,path_slide,face_slide,addr_back]

lemma blade_cont (x : Site N) (i : Axis) (t : Corners) :
    Continuous (fun U : Field N => blades U x i t) :=
  leaf_continuous ..

lemma fan_cont (x : Site N) (i : Axis) (t : Corners) :
    Continuous (fun U : Field N => fan U x i t) := by
  rcases t with ⟨_|_,_|_⟩ <;> simp [fan_next,fan_prev,Half.orient]
  · exact blade_cont x (i+2) (false,false)
  · exact (blade_cont x (i+2) (false,true)).inv
  · exact (blade_cont x (i+1) (false,false)).inv
  · exact blade_cont x (i+1) (true,false)

lemma comp_cont {Ω : Type*} [TopologicalSpace Ω] {A B : Ω → Corners → SU}
    (a : ∀ t, Continuous (fun z => A z t)) (b : ∀ t, Continuous (fun z => B z t)) :
    Continuous (fun z => Stencil.component (A z) (B z)) := by
  have h : Continuous (fun z => ∑ s, ∑ t, (halfTrace (A z s) * halfTrace (B z t) -
        halfTrace ((A z s)⁻¹*B z t))) :=
    continuous_finsetSum _ fun s _ => continuous_finsetSum _ fun t _ =>
      ((continuous_half.comp (a s)).mul (continuous_half.comp (b t))).sub
        (continuous_half.comp ((a s).inv.mul (b t)))
  simp only [Stencil.joined] at h
  convert h.div_const (-16) using 1
  funext z
  ring

lemma force_cont (x : Site N) (i : Axis) : Continuous (force x i) :=
  continuous_const.mul (comp_cont (A:=fun U => blades U x i) (B:=fun U => fan U x i)
    (blade_cont x i) (fan_cont x i))

lemma tile_blade (w : Wide N) (U : Field N) (j : Axis) (z : Corners) :
    blades U (pivot N) j z =
      blades (model 0 (Unpaired.inner (Chart.input U))) 0 j z := by
  rw [inner_links]
  have e := align_leaf (tile_single w (pivot N))
    (extractLinks (fun _ : Fin 1 => pivot N) U) U 0 (j+1) (j+2) z.1 z.2
  rw [paste_extract] at e
  exact e

lemma tile_dep (w : Wide N) (i : Axis)
    (e : ∀ z : Site N, ∀ j : Axis, (∀ d : Axis, (z d).val < 7) →
      U (z,j) = V (z,j)) : force (pivot N) i U = force (pivot N) i V := by
  have h : Unpaired.inner (Chart.input U) = Unpaired.inner (Chart.input V) := by
    funext z
    refine e _ _ fun d => ?_
    change (((z.1.2 d).val : ZMod (N d).val)).val < 7
    rw [ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans_lt (z.1.2 d).isLt
  apply force_dep
  intro j z
  rw [tile_blade w U,tile_blade w V,h]

def mark (x : Site N) (i : Axis) (U : Field N) : ℂ := ↑(force x i U / 16)

lemma mark_heat (w : Wide N) (i : Axis) :
    HeatFactor (mark (pivot N) i) := by
  have a (U : Field N) : ‖mark (pivot N) i U‖ = |force (pivot N) i U|/16 := by
    simp [mark,Real.norm_eq_abs]
  refine ⟨⟨(Complex.continuous_ofReal.comp
    ((force_cont _ _).div_const 16)).measurable,fun U => ?_,fun U V e => ?_⟩,fun U => ?_⟩
  · rw [a]
    linarith only [cap (x:=pivot N) (i:=i) (U:=U) (s:=2) (fun _ _ => (loss_range _).2)]
  · rw [mark,mark,tile_dep w i e]
  · rw [a]
    linarith only [cap (i:=i) (blade_cost U),abs_nonneg (force (pivot N) i U)]

end


/-! ## Heat -/
section
lemma mark_insert (w : Wide N) (a : Heated m F) (x : Site N) (i : Axis) :
    Heated (m+1) (fun U => mark x i U * F U) := by
  have g := a.insert x (mark_heat w i)
  have v : addr (x-pivot N) (pivot N) = x := by
    change pivot N + (x-pivot N) = x
    abel
  simp only [mark,translate,v] at g
  exact g

abbrev Probe := Label ⊕ Axis

def piece (x : Site N) : Probe → Field N → ℂ
  | .inl p => baseY x p
  | .inr i => mark x i

def coeff : Probe → ℝ
  | .inl _ => 1
  | .inr _ => 16

/-- Ordinary Y and the new, unrescaled gauge-force insertion H. -/
def raw (β : ℝ) (x : Site N) (p : Probe) (U : Field N) :=
  (coeff p : ℂ) * (β:ℂ) * piece x p U

def H (β : ℝ) (x : Site N) (i : Axis) (U : Field N) : ℂ :=
  (β:ℂ) * (force x i U : ℂ)

lemma raw_y (β : ℝ) (x : Site N) (p : Label) (U : Field N) :
    raw β x (.inl p) U = Y β U x p := by simp [raw,coeff,piece,beta_Y]

lemma raw_h (β : ℝ) (x : Site N) (i : Axis) (U : Field N) :
    raw β x (.inr i) U = H β x i U := by
  simp only [raw,coeff,piece,mark,H,Complex.ofReal_div,Complex.ofReal_ofNat]
  ring

lemma mixed (w : Wide N) (x : Fin n → Site N) (p : Fin n → Probe)
    (S : Finset (Fin n)) : Heated S.card (fun U => ∏ i ∈ S, piece (x i) (p i) U) := by
  induction S using Finset.induction_on with
  | empty => simpa using (Heated.empty (N:=N))
  | @insert i S e ih =>
    simp only [prod_insert e,card_insert_of_notMem e]
    cases p i with
    | inl y => exact ih.clover w _ y
    | inr j => exact mark_insert w ih _ j

theorem raw_bound {B : ℝ} (w : Wide N) (p₀ : Products β k N d B) (a : 0 < β)
    (h₀ : 0 < d) (y : n ≤ d) (x : Fin n → Site N) (p : Fin n → Probe) :
    ‖Torus.expectation β k (fun U => ∏ i, raw β (x i) (p i) U)‖ ≤
      16 ^ n * (heatFee d ^ n * baseBound d B) := by
  have e := mixed w x p univ
  rw [card_univ,Fintype.card_fin] at e
  have u : ‖∏ i, (coeff (p i):ℂ)‖ ≤ (16:ℝ)^n := by
    rw [norm_prod,show (16:ℝ)^n = ∏ _ : Fin n, (16:ℝ) by simp]
    apply prod_le_prod (fun _ _ => norm_nonneg _)
    intro j _
    cases p j <;> norm_num [coeff]
  simp only [raw,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [expect_factor,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg a.le,mul_assoc]
  refine mul_le_mul u ?_ (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_left (e.bound p₀ a h₀ y) (pow_nonneg a.le _)).trans_eq ?_
  rw [← mul_assoc,← mul_pow,mul_div_cancel₀ _ a.ne']

theorem raw_uniform (k : ℤ) (l : L ∈ sizes) (n : ℕ) :
    ∃ C : ℝ, ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ (x : Fin n → Site q.sides) (p : Fin n → Probe),
      ‖Torus.expectation (beta 1 q.a) k (fun U => ∏ i, raw (beta 1 q.a) (x i) (p i) U)‖ ≤ C := by
  obtain ⟨B,_,h₀⟩ := all_products k l (Nat.succ_pos n)
  refine ⟨16^n * (heatFee (n+1) ^ n * baseBound (n+1) B),?_⟩
  filter_upwards [h₀,wide_eventually l] with q e w
  exact raw_bound w e (cell_pos (cell_in q)) (Nat.succ_pos _) (Nat.le_succ _)

end


/-! ## Generator -/
section
open Matrix

/-- Squared length of the raw three-vector and its anti-Hermitian matrix. -/
def q (x : Site N) (i : Axis) (U : Field N) :=
  Stencil.component (blades U x i) (blades U x i)

def A (x : Site N) (i : Axis) (U : Field N) := Complex.I • clover U x i

lemma q_nonneg (x : Site N) (i : Axis) (U : Field N) : 0 ≤ q x i U := by
  have h := dot_nn (totalSine (blades U x i))
  rw [total_pair] at h
  unfold q
  linarith

lemma q_cont (x : Site N) (i : Axis) : Continuous (q x i) :=
  comp_cont (A:=fun U => blades U x i) (B:=fun U => blades U x i)
    (blade_cont x i) (blade_cont x i)

lemma q_y (β : ℝ) (x : Site N) (i : Axis) (U : Field N) :
    Y β U x ⟨(i,i),le_rfl⟩ = (β:ℂ) * q x i U := component_eq ..

lemma A_trace (x : Site N) (i : Axis) (U : Field N) : (A x i U).trace = 0 := by
  simp [A,clover_traceless]

lemma A_star (x : Site N) (i : Axis) (U : Field N) : (A x i U)ᴴ = -A x i U := by
  simp [A,clover_selfadjoint]

lemma A_sine (x : Site N) (i : Axis) (U : Field N) :
    A x i U = (8:ℂ)⁻¹ • totalSine (blades U x i) := by
  rw [A,sum_sine,smul_smul]
  have h : Complex.I * (8 * Complex.I)⁻¹ = 8⁻¹ := by
    rw [_root_.mul_inv_rev,← mul_assoc,mul_inv_cancel₀ Complex.I_ne_zero,one_mul]
  rw [h]
  rfl

lemma A_q (x : Site N) (i : Axis) (U : Field N) :
    (A x i U * A x i U).trace = -2 * (q x i U:ℂ) := by
  have h := q_y 1 x i U
  simp only [Y,Complex.ofReal_one] at h
  simp only [A,Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul,
    ← mul_assoc,Complex.I_mul_I]
  linear_combination -2 * h

lemma adj_zero_trace (X : Torus.Block) (h : X.trace = 0) :
    X.adjugate = -X := by
  rw [trace_fin_two] at h
  ext a b
  fin_cases a <;> fin_cases b <;> simp [adjugate_fin_two]
  · exact eq_neg_of_add_eq_zero_right h
  · exact eq_neg_of_add_eq_zero_left h

lemma A_det (x : Site N) (i : Axis) (U : Field N) :
    (A x i U).det = q x i U := by
  have h := congrArg Matrix.trace (Matrix.mul_adjugate (A x i U))
  rw [adj_zero_trace _ (A_trace ..),Matrix.mul_neg,trace_neg,A_q,trace_smul,
    show (1:Torus.Block).trace = 2 by simp [Color],smul_eq_mul] at h
  linear_combination -h/2

lemma A_square (x : Site N) (i : Axis) (U : Field N) :
    A x i U * A x i U = -(q x i U:ℂ) • (1:Torus.Block) := by
  have h := Matrix.mul_adjugate (A x i U)
  rw [adj_zero_trace _ (A_trace ..),Matrix.mul_neg,A_det] at h
  rw [neg_smul,← h,neg_neg]

end


/-! ## Turn -/
section
open Matrix

def denom (s t : ℝ) := 4 + s*t^2
def c (s t : ℝ) := (4 - s*t^2) / denom s t
def b (s t : ℝ) := 4*t / denom s t

lemma pos_den (h : 0 ≤ s) (t : ℝ) : 0 < denom s t := by
  unfold denom
  positivity

lemma unit_turn (h : 0 ≤ s) (t : ℝ) : c s t ^ 2 + b s t ^ 2 * s = 1 := by
  have p := (pos_den h t).ne'
  unfold c b
  field_simp
  unfold denom
  ring

def pair (X : Torus.Block) (a b : ℝ) : Torus.Block :=
  (a:ℂ) • (1:Torus.Block) + (b:ℂ) • X

lemma det_pair (X : Torus.Block) (a b : ℝ) :
    (pair X a b).det = (a:ℂ)^2 + (a:ℂ)*b*X.trace + (b:ℂ)^2*X.det := by
  simp [pair,det_fin_two,trace_fin_two]
  ring

lemma adj_pair (X : Torus.Block) (a b : ℝ) :
    (pair X a b).adjugate = pair X.adjugate a b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pair,adjugate_fin_two]

lemma real_pair (x : Site N) (i : Axis) (U : Field N) (a b : ℝ) :
    (pair (A x i U) a b)ᴴ = (pair (A x i U) a b).adjugate := by
  rw [adj_pair,adj_zero_trace _ (A_trace ..)]
  simp only [pair,conjTranspose_add,conjTranspose_smul,A_star,conjTranspose_one,
    Complex.star_def,Complex.conj_ofReal]

lemma pair_mem (x : Site N) (i : Axis) (U : Field N) (t : ℝ) :
    pair (A x i U) (c (q x i U) t) (b (q x i U) t) ∈ SU := by
  have h : (pair (A x i U) (c (q x i U) t) (b (q x i U) t)).det = 1 := by
    rw [det_pair,A_trace,A_det,mul_zero,add_zero]
    exact_mod_cast unit_turn (q_nonneg x i U) t
  refine mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff.mpr ?_,h⟩
  rw [star_eq_conjTranspose,real_pair,Matrix.mul_adjugate,h,one_smul]

/-- Cayley transform with velocity i X at the origin. -/
def turn (x : Site N) (i : Axis) (t : ℝ) (U : Field N) : SU :=
  ⟨_,pair_mem x i U t⟩

lemma turn_zero (x : Site N) (i : Axis) (U : Field N) :
    turn x i 0 U = 1 := by
  apply Subtype.ext
  simp [turn,pair,c,b,denom]

lemma turn_back (x : Site N) (i : Axis) (t : ℝ) (U : Field N) :
    turn x i (-t) U = (turn x i t U)⁻¹ := by
  apply Subtype.ext
  rw [inv_adjugate]
  change pair (A x i U) _ _ = (pair (A x i U) _ _).adjugate
  rw [adj_pair,adj_zero_trace _ (A_trace ..)]
  simp [pair,c,b,denom,neg_div]

end


/-! ## Shear -/
section
open Torus.Vacuum.Forest

def change (x : Site N) (i : Axis) (t : ℝ) (U : Field N) :=
  hit (x,i) (turn x i t U) U

lemma hit_blade (x y : Site N) (i : Axis) (g : SU) (U : Field N) (a : Corners) :
    blades (hit (x,i) g U) y i a = blades U y i a := by
  have p : i+1 ≠ i := by fin_cases i <;> decide
  have r : i+2 ≠ i := by fin_cases i <;> decide
  have l (z : Site N) : (z,i+1) ≠ (x,i) := by simp [p]
  have d (z : Site N) : (z,i+2) ≠ (x,i) := by simp [r]
  simp only [blades,leaf,path,face,hit_off (l _),hit_off (d _)]

lemma hit_turn (x y : Site N) (i : Axis) (t : ℝ) (g : SU) (U : Field N) :
    turn y i t (hit (x,i) g U) = turn y i t U := by
  apply Subtype.ext
  simp only [turn,A,sum_sine,q,hit_blade,funext (hit_blade x y i g U)]

lemma hit_twice (e : Site N × Axis) (a b : SU) (U : Field N) :
    hit e a (hit e b U) = hit e (a*b) U := by
  funext j
  by_cases h : j=e
  · simp only [h,hit_self,mul_assoc]
  · simp only [hit_off h]

lemma hit_one (e : Site N × Axis) (U : Field N) : hit e 1 U = U := by
  funext j
  simp [Forest.hit]

lemma change_zero (x : Site N) (i : Axis) (U : Field N) :
    change x i 0 U = U := by rw [change,turn_zero,hit_one]

lemma change_inv (x : Site N) (i : Axis) (t : ℝ) (U : Field N) :
    change x i (-t) (change x i t U) = U := by
  unfold change
  rw [hit_turn,turn_back,hit_twice,inv_mul_cancel,hit_one]

lemma turn_cont (x : Site N) (i : Axis) (t : ℝ) : Continuous (turn x i t) := by
  have hd : Continuous (fun U => denom (q x i U) t) :=
    continuous_const.add ((q_cont _ _).mul continuous_const)
  have hc : Continuous (fun U => c (q x i U) t) :=
    (continuous_const.sub ((q_cont _ _).mul continuous_const)).div hd
      (fun U => (pos_den (q_nonneg _ _ U) _).ne')
  have hb : Continuous (fun U => b (q x i U) t) :=
    continuous_const.div hd (fun U => (pos_den (q_nonneg _ _ U) _).ne')
  have ha : Continuous (A x i) := (continuous_const (y := Complex.I)).smul (clover_continuous x i)
  exact (((Complex.continuous_ofReal.comp hc).smul continuous_const).add
    ((Complex.continuous_ofReal.comp hb).smul ha)).subtype_mk _

lemma hit_cont (e : Site N × Axis) : Continuous
    (fun z : SU × Field N => hit e z.1 z.2) := by
  apply continuous_pi
  intro j
  by_cases h : j=e
  · simp only [h,hit_self]
    exact continuous_fst.mul ((continuous_apply _).comp continuous_snd)
  · simp only [hit_off h]
    exact (continuous_apply _).comp continuous_snd

lemma change_cont (x : Site N) (i : Axis) (t : ℝ) :
    Continuous (change x i t) :=
  (hit_cont (x,i)).comp ((turn_cont x i t).prodMk continuous_id)

end


/-! ## Haar -/
section
open Torus.Vacuum.Forest

lemma fixed_turn (e : Site N × Axis) (g : SU) (h : Continuous F) :
    (∫ U, F (hit e g U) ∂prior N) = ∫ U, F U ∂prior N := by
  have p : MeasurePreserving (hit e g) (prior N) (prior N) := hit_preserves e g
  have z := integral_map p.measurable.aemeasurable
    (h.measurable.aestronglyMeasurable (μ := Measure.map (hit e g) (prior N)))
  rw [p.map_eq] at z
  exact z.symm

lemma resample (e : Site N × Axis) (h : Continuous F) :
    (∫ U, F U ∂prior N) = ∫ U, ∫ g, F (hit e g U) ∂haar ∂prior N := by
  have a : Integrable (Function.uncurry fun g U => F (hit e g U)) (haar.prod (prior N)) :=
    (h.comp (hit_cont e)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_integral_swap a]
  simp only [fixed_turn e _ h,integral_const,probReal_univ,one_smul]

/-- A clover-dependent left translation preserves the full Haar integral. -/
theorem haar_change (x : Site N) (i : Axis) (t : ℝ) (h : Continuous F) :
    (∫ U, F (change x i t U) ∂prior N) = ∫ U, F U ∂prior N := by
  rw [resample (x,i) (F:=fun U => F (change x i t U)) (h.comp (change_cont x i t)),
    resample (x,i) h]
  apply integral_congr_ae
  filter_upwards with U
  simp only [change,hit_turn,hit_twice]
  exact integral_mul_left_eq_self (fun g => F (hit (x,i) g U)) (turn x i t U)

/-- Continuous test without a coupling to the marked link. -/
def Away (x : Site N) (i : Axis) (F : Field N → ℂ) :=
  ∀ (g : SU) (U : Field N), F (hit (x,i) g U) = F U

def source (β : ℝ) (k : ℤ) (x : Site N) (i : Axis) (F : Field N → ℂ) (t : ℝ) :=
  ∫ U, (gauge β U:ℂ) * F U * determinant k (change x i t U) ∂prior N

theorem transport (β : ℝ) (k : ℤ) (t : ℝ) (h : Continuous F) (o : Away x i F) :
    source β k x i F t =
    ∫ U, (gauge β (change x i (-t) U):ℂ) * F U * determinant k U ∂prior N := by
  let f := fun U : Field N => (gauge β (change x i (-t) U):ℂ) * F U * determinant k U
  have hf : Continuous f :=
    ((Complex.continuous_ofReal.comp ((gauge_continuous β).comp
      (change_cont x i (-t)))).mul h).mul (determinant_continuous k)
  have v (U : Field N) : F (change x i t U) = F U := o _ _
  simpa only [f,source,change_inv,v] using haar_change x i t hf

end


/-! ## Orbit -/
section
open Torus.Vacuum.Forest

/-- We only need distinct opposite links of every elementary face. -/
def Regular (N : Shape) := ∀ j : Axis, 2 ≤ (N j).val

lemma wide_regular (w : Shell.Wide N) : Regular N := fun i => le_trans (by decide : 2 ≤ 7) (w i)

lemma not_zero (w : Regular N) (j : Axis) : (Pi.single j 1 : Site N) ≠ 0 := by
  intro e
  have a : (1 : ZMod (N j).val) = 0 := by simpa using congrFun e j
  have v := congrArg ZMod.val a
  have h := w j
  have r : (1 : ℕ) < (N j).val := h
  rw [ZMod.val_one_eq_one_mod,ZMod.val_zero,Nat.mod_eq_of_lt r] at v
  contradiction

lemma not_back (w : Regular N) (x : Site N) (j : Axis) :
    x - Pi.single j 1 ≠ x := by
  exact fun h => not_zero w j (sub_eq_self.mp h)

lemma not_step (w : Regular N) (x : Site N) (j : Axis) :
    step x j ≠ x := by
  exact fun h => not_zero w j (add_left_cancel (h.trans (add_zero x).symm))

lemma moved (w : Regular N) (x : Site N) (j : Axis) (s : Bool) :
    Half.moveTo x j s ≠ x := by
  cases s
  · exact not_step w x j
  · exact not_back w x j

lemma moved_loop (w : Regular N) (a : j ≠ i) (x : Site N)
    (g : SU) (U : Field N) (s : Bool) :
    Half.loopAt (hit (x,i) g U) x i j false s =
      g * Half.loopAt U x i j false s := by
  have u (y : Site N) : (y,j) ≠ (x,i) := by simp [a]
  have v : (Half.moveTo x j s,i) ≠ (x,i) := by simp [moved w x j s]
  simp only [Half.loopAt,Half.link,hit_self,hit_off (u _),hit_off v,
    Bool.false_eq_true,if_false,mul_assoc]

lemma loop_loss (x : Site N) (i j : Axis) (U : Field N) (s : Bool) :
    loss (Half.loopAt U x i j false s) = loss (face U (back x j s) i j) := by
  have v : loss (leaf U x i j false s) = loss (face U (back x j s) i j) := by
    simp only [leaf,loss,half_conj]
    rfl
  rw [Half.oriented] at v
  cases s <;> simpa [Half.orient,reverse_loss] using v

def price (U : Field N) (x : Site N) (i j : Axis) (g : SU) (s : Bool) :=
  loss (g * Half.loopAt U x i j false s) - loss (Half.loopAt U x i j false s)

lemma change_at (w : Regular N) (d : j ≠ i) (x : Site N) (g : SU) (U : Field N)
    (s : Bool) :
    loss (face (hit (x,i) g U) (back x j s) i j) -
      loss (face U (back x j s) i j) = price U x i j g s := by
  rw [← loop_loss,← loop_loss,moved_loop w d]
  rfl

end


/-! ## Plane -/
section
open Torus.Vacuum.Forest

def plane (U : Field N) (i j : Axis) := ∑ y, loss (face U y i j)

lemma plane_swap (U : Field N) (i j : Axis) : plane U i j = plane U j i := by
  unfold plane
  apply sum_congr rfl
  intro z _
  have h : face U z i j = (face U z j i)⁻¹ := by unfold face; group
  rw [h,reverse_loss]

lemma split_energy (U : Field N) (i : Axis) :
    energy U = plane U (i+1) (i+2) + plane U i (i+1) + plane U i (i+2) := by
  rw [plane_swap U i (i+2)]
  have a : energy U = ∑ e, plane U (e+1) (e+2) := by
    rw [energy,sum_comm]
    rfl
  rw [a,Fin.sum_univ_three]
  change plane U 1 2 + plane U 2 0 + plane U 0 1 = _
  fin_cases i
  · change _ = plane U 1 2 + plane U 0 1 + plane U 2 0
    abel
  · change _ = plane U 2 0 + plane U 1 2 + plane U 0 1
    abel
  · change _ = plane U 0 1 + plane U 2 0 + plane U 1 2
    abel

lemma still_plane (x : Site N) (i : Axis) (U : Field N) (g : SU) :
    plane (hit (x,i) g U) (i+1) (i+2) = plane U (i+1) (i+2) := by
  have p : i+1 ≠ i := by fin_cases i <;> decide
  have r : i+2 ≠ i := by fin_cases i <;> decide
  have l (z : Site N) : (z,i+1) ≠ (x,i) := by simp [p]
  have d (z : Site N) : (z,i+2) ≠ (x,i) := by simp [r]
  simp only [plane,face,hit_off (l _),hit_off (d _)]

lemma step_eq (x y : Site N) (j : Axis) :
    step y j = x ↔ y = x - Pi.single j 1 := by rw [Torus.step,eq_sub_iff_add_eq]

lemma plane_change (w : Regular N) (d : j ≠ i) (x : Site N) (g : SU) (U : Field N) :
    plane (hit (x,i) g U) i j - plane U i j = ∑ s, price U x i j g s := by
  have a (y : Site N) :
      loss (face (hit (x,i) g U) y i j) - loss (face U y i j) =
      (if y=x then price U x i j g false else 0) +
      (if y=x-Pi.single j 1 then price U x i j g true else 0) := by
    by_cases h : y=x
    · subst y
      rw [if_pos rfl,if_neg (not_back w x j).symm,add_zero]
      exact change_at w d x g U false
    rw [if_neg h,zero_add]
    by_cases p : y = x - Pi.single j 1
    · rw [if_pos p,p]
      exact change_at w d x g U true
    have t : step y j ≠ x := mt (step_eq x y j).mp p
    have e (z : Site N) : (z,j) ≠ (x,i) := by simp [d]
    have z : (y,i) ≠ (x,i) := by simp [h]
    have u : (step y j,i) ≠ (x,i) := by simp [t]
    rw [if_neg p]
    simp only [face,hit_off (e _),hit_off z,hit_off u,sub_self]
  rw [plane,plane,← sum_sub_distrib]
  simp_rw [a]
  rw [sum_add_distrib,Fintype.sum_bool]
  simp [add_comm]

lemma total_change (w : Regular N) (x : Site N) (i : Axis) (g : SU) (U : Field N) :
    energy (hit (x,i) g U) - energy U =
      ∑ z, (loss (g * fan U x i z) - loss (fan U x i z)) := by
  have p : i+1 ≠ i := by fin_cases i <;> decide
  have r : i+2 ≠ i := by fin_cases i <;> decide
  rw [split_energy _ i,split_energy U i,still_plane,Fintype.sum_prod_type,Fintype.sum_bool]
  have h := plane_change w p x g U
  have l := plane_change w r x g U
  change _ = (∑ s, price U x i (i+2) g s) + (∑ s, price U x i (i+1) g s)
  rw [← h,← l]
  abel

end


/-! ## Angular -/
section
open Matrix

def scalar (x : Site N) (i : Axis) (U : Field N) :=
  ∑ z, halfTrace (fan U x i z)

lemma scalar_cont (x : Site N) (i : Axis) : Continuous (scalar x i) :=
  continuous_finsetSum _ fun z _ => continuous_half.comp (fan_cont x i z)

def vector (X : Torus.Block) (P : SU) : ℝ := -(X * P.val).trace.re/2

lemma vector_sine (X : Torus.Block) (p : X.trace = 0) (P : SU) :
    vector X P = -(X * leafSine P).trace.re / 4 := by
  simp only [linear_sine,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,
    trace_sub,trace_add,trace_smul,p,smul_zero,sub_zero,Complex.add_re,vector]
  ring

lemma sum_vector (x : Site N) (i : Axis) (U : Field N) :
    (∑ z, vector (A x i U) (fan U x i z)) = force x i U := by
  have a : totalSine (blades U x i) = (8:ℂ) • A x i U := by
    rw [A_sine,smul_smul,mul_inv_cancel₀ (by norm_num : (8:ℂ) ≠ 0),one_smul]
  have h := total_pair (blades U x i) (fan U x i)
  rw [a,dot,conjTranspose_smul,A_star,Matrix.smul_mul,Matrix.neg_mul,
    trace_smul,trace_neg,smul_eq_mul] at h
  norm_num [Complex.mul_re] at h
  simp only [vector_sine _ (A_trace x i U),← sum_div,sum_neg_distrib,
    ← Complex.re_sum,← trace_sum,← Matrix.mul_sum]
  unfold force
  unfold totalSine at h
  linarith only [h]

lemma change_loss (x : Site N) (i : Axis) (t : ℝ) (U : Field N) (P : SU) :
    loss (turn x i t U * P) - loss P =
      (1 - c (q x i U) t) * halfTrace P + b (q x i U) t * vector (A x i U) P := by
  rw [loss,loss,halfTrace,halfTrace,
    show (turn x i t U * P).val = pair (A x i U) (c (q x i U) t) (b (q x i U) t) * P.val
      from rfl]
  simp only [pair,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,trace_add,
    trace_smul,smul_eq_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    vector]
  ring

theorem action_step (w : Regular N) (x : Site N) (i : Axis) (t : ℝ) (U : Field N) :
    energy (change x i t U) - energy U =
      (1 - c (q x i U) t) * scalar x i U + b (q x i U) t * force x i U := by
  rw [change,total_change w]
  simp only [change_loss,sum_add_distrib,← mul_sum,sum_vector,scalar]

def exponent (β v f r t : ℝ) :=
  β * (4*t*f - 2*t^2*v*r) / denom v t

theorem gauge_step (w : Regular N) (β : ℝ) (x : Site N) (i : Axis) (t : ℝ)
    (U : Field N) :
    gauge β (change x i (-t) U) = gauge β U *
      Real.exp (exponent β (q x i U) (force x i U) (scalar x i U) t) := by
  rw [Torus.gauge,Torus.gauge,← Real.exp_add]
  congr 1
  rw [eq_add_of_sub_eq (action_step w x i (-t) U)]
  have n := (pos_den (q_nonneg x i U) t).ne'
  simp only [exponent,c,b,neg_sq,show denom (q x i U) (-t) = denom (q x i U) t by
    simp [denom]]
  field_simp
  unfold denom
  ring

end


/-! ## Derivative -/
section
open Metric

/-- Differentiating after the exact change of variables only needs local boundedness
in the single fixed compact integration space. -/
lemma compact_diff {f g : ℝ → Field N → ℂ}
    (h : ∀ t, Continuous (f t)) (c : Continuous (Function.uncurry g))
    (a : ∀ U t, HasDerivAt (fun z => f z U) (g t U) t) (u : ℝ) :
    HasDerivAt (fun z => ∫ U, f z U ∂prior N) (∫ U, g u U ∂prior N) u := by
  obtain ⟨B,l⟩ := ((isCompact_closedBall u 1).prod
    (isCompact_univ (X:=Field N))).bddAbove_image c.norm.continuousOn
  have d : Continuous (g u) := c.comp (continuous_const.prodMk continuous_id)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=f) (F':=g) (bound:=fun _ => B) (ball_mem_nhds u zero_lt_one)
    (Eventually.of_forall fun t => (h t).aestronglyMeasurable)
    ((h u).integrable_of_hasCompactSupport (.of_compactSpace _)) d.aestronglyMeasurable
    (Eventually.of_forall fun U t ht => l (Set.mem_image_of_mem _ (Set.mk_mem_prod
      (ball_subset_closedBall ht) (Set.mem_univ U))))
    (integrable_const B) (Eventually.of_forall fun U t _ => a U t)).2

def rate (β v f r t : ℝ) :=
  (β * (4*f - 4*t*v*r) * denom v t -
    β * (4*t*f - 2*t^2*v*r) * (2*v*t)) / (denom v t)^2

lemma exp_diff (β v f r t : ℝ) (p : 0 ≤ v) :
    HasDerivAt (exponent β v f r) (rate β v f r t) t := by
  have h := hasDerivAt_id' t
  have g := ((((h.const_mul 4).mul_const f).sub ((((h.pow 2).const_mul 2).mul_const v).mul_const r)).const_mul β).div
      (((h.pow 2).const_mul v).const_add 4) (pos_den p t).ne'
  unfold exponent rate denom
  convert g using 1 <;> first | rfl | (simp only [Pi.pow_apply,Pi.sub_apply]; ring)

def stepExp (β : ℝ) (x : Site N) (i : Axis) (t : ℝ) (U : Field N) :=
  Real.exp (exponent β (q x i U) (force x i U) (scalar x i U) t)

def stepRate (β : ℝ) (x : Site N) (i : Axis) (t : ℝ) (U : Field N) :=
  stepExp β x i t U * rate β (q x i U) (force x i U) (scalar x i U) t

lemma stepDiff (β : ℝ) (x : Site N) (i : Axis) (t : ℝ) (U : Field N) :
    HasDerivAt (fun s => stepExp β x i s U) (stepRate β x i t U) t :=
  (exp_diff β _ _ _ _ (q_nonneg x i U)).exp

lemma rate_zero (β : ℝ) (x : Site N) (i : Axis) (U : Field N) :
    (stepRate β x i 0 U:ℂ) = H β x i U := by
  simp [stepRate,stepExp,exponent,rate,denom,H]
  ring

end


/-! ## Kernel -/
section
lemma stepExp_cont (β : ℝ) (x : Site N) (i : Axis) :
    Continuous (Function.uncurry (stepExp β x i)) := by
  have f := force_cont x i
  have v := q_cont x i
  have e := scalar_cont x i
  have d (z : ℝ × Field N) := (pos_den (q_nonneg x i z.2) z.1).ne'
  unfold Function.uncurry stepExp exponent
  apply Continuous.rexp
  apply Continuous.div
  · fun_prop
  · unfold denom
    fun_prop
  · exact d

lemma stepRate_cont (β : ℝ) (x : Site N) (i : Axis) :
    Continuous (Function.uncurry (stepRate β x i)) := by
  have f := force_cont x i
  have v := q_cont x i
  have e := scalar_cont x i
  have d (z : ℝ × Field N) := pow_ne_zero 2 (pos_den (q_nonneg x i z.2) z.1).ne'
  refine (stepExp_cont β x i).mul (g:=fun z : ℝ × Field N =>
    rate β (q x i z.2) (force x i z.2) (scalar x i z.2) z.1) ?_
  unfold rate
  apply Continuous.div
  · unfold denom
    fun_prop
  · unfold denom
    fun_prop
  · exact d

lemma response (w : Regular N) (β : ℝ) (k : ℤ) (h : Continuous F) (o : Away x i F) :
    source β k x i F = fun t =>
      ∫ U, density β k U * F U * (stepExp β x i t U:ℂ) ∂prior N := by
  funext t
  rw [transport β k t h o]
  apply integral_congr_ae
  filter_upwards with U
  rw [gauge_step w,Complex.ofReal_mul,stepExp,density]
  ring

theorem source_deriv (w : Regular N) (β : ℝ) (k : ℤ) (h : Continuous F) (o : Away x i F)
    (t : ℝ) :
    HasDerivAt (source β k x i F)
      (∫ U, density β k U * F U * (stepRate β x i t U:ℂ) ∂prior N) t := by
  rw [response w β k h o]
  have a : Continuous (fun U => density β k U * F U) := (density_continuous β k).mul h
  apply compact_diff (f:=fun t U => density β k U * F U * (stepExp β x i t U:ℂ))
    (g:=fun t U => density β k U * F U * (stepRate β x i t U:ℂ))
  · intro r
    have v : Continuous (stepExp β x i r) :=
      (stepExp_cont β x i).comp (f := fun U : Field N => (r,U))
        ((continuous_const (y := r)).prodMk continuous_id)
    exact a.mul (Complex.continuous_ofReal.comp v)
  · exact (a.comp (f := fun z : ℝ × Field N => z.2) continuous_snd).mul
      (Complex.continuous_ofReal.comp (stepRate_cont β x i))
  · intro U s
    exact (stepDiff β x i s U).ofReal_comp.const_mul (density β k U * F U)

/-- The contracted Wilson derivative, defined entirely at the level of the full weight.
It exists even if a configuration has a singular Dirac matrix. -/
theorem ward (w : Regular N) (β : ℝ) (k : ℤ) (h : Continuous F) (o : Away x i F) :
    HasDerivAt (fun t => source β k x i F t / Z N β k)
      (expectation β k (fun U => F U * H β x i U)) 0 := by
  have v := (source_deriv w β k h o 0).div_const (Z N β k)
  simpa only [rate_zero,mul_assoc,expectation] using v

end


/-! ## ForceTurn -/
section
open Torus.Vacuum.Forest
open Matrix

lemma moved_fan (w : Regular N) (x : Site N) (i : Axis) (t : ℝ) (U : Field N) (z : Corners) :
    fan (change x i t U) x i z = turn x i t U * fan U x i z :=
  moved_loop w (cross_ne i z.1) x _ U z.2

lemma moved_A (x : Site N) (i : Axis) (t : ℝ) (U : Field N) :
    A x i (change x i t U) = A x i U := by
  rw [A,A,sum_sine,sum_sine]
  simp only [change,hit_blade]

lemma vector_turn (x : Site N) (i : Axis) (t : ℝ) (U : Field N) (P : SU) :
    vector (A x i U) (turn x i t U * P) =
      c (q x i U) t * vector (A x i U) P +
      b (q x i U) t * q x i U * halfTrace P := by
  rw [vector,vector,halfTrace,
    show (turn x i t U * P).val = pair (A x i U) (c (q x i U) t) (b (q x i U) t) * P.val
      from rfl,← Matrix.mul_assoc]
  simp only [pair,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,A_square,
    Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,trace_add,trace_smul,smul_eq_mul,
    Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.neg_re,Complex.neg_im]
  ring

theorem force_turn (w : Regular N) (x : Site N) (i : Axis) (t : ℝ) (U : Field N) :
    force x i (change x i t U) =
      c (q x i U) t * force x i U + b (q x i U) t * q x i U * scalar x i U := by
  rw [← sum_vector,moved_A]
  simp only [moved_fan w,vector_turn,sum_add_distrib,← mul_sum,sum_vector,scalar]

def cut (x : Site N) (i : Axis) (U : Field N) := 1 - scalar x i U / 4

lemma cut_cont (x : Site N) (i : Axis) : Continuous (cut x i) :=
  continuous_const.sub ((scalar_cont x i).div_const 4)

lemma cut_avg (x : Site N) (i : Axis) (U : Field N) :
    cut x i U = plaquettes (fan U x i) := by
  simp [cut,scalar,plaquettes,loss,sum_sub_distrib,Corners]
  ring

lemma cut_nn (x : Site N) (i : Axis) (U : Field N) : 0 ≤ cut x i U := by
  rw [cut_avg,plaquettes]
  exact div_nonneg (sum_nonneg fun _ _ => (loss_range _).1) (by norm_num)

lemma cut_le (h : ∀ j z, loss (blades U x j z) ≤ s) : cut x i U ≤ s := by
  have v (z : Corners) : loss (fan U x i z) ≤ s := by
    obtain ⟨j,a,e⟩ := fan_origin U x i z
    exact e.le.trans (h j a)
  have f := sum_le_sum (s:=univ) (fun z _ => v z)
  rw [cut_avg,plaquettes]
  norm_num [Corners] at f
  linarith only [f]

lemma H_cont (β : ℝ) (x : Site N) (i : Axis) : Continuous (H β x i) :=
  continuous_const.mul (Complex.continuous_ofReal.comp (force_cont x i))

end


/-! ## ContactRate -/
section
def returning (β v f r t : ℝ) :=
  β * ((4-v*t^2)*f - 4*t*v*r) / denom v t

def speed (β v f r t : ℝ) :=
  (β * (-2*v*t*f - 4*v*r) * denom v t -
    β * ((4-v*t^2)*f - 4*t*v*r) * (2*v*t)) / (denom v t)^2

lemma returning_diff (β v f r t : ℝ) (p : 0 ≤ v) :
    HasDerivAt (returning β v f r) (speed β v f r t) t := by
  have h := hasDerivAt_id' t
  have g := (((((h.pow 2).const_mul v).const_sub 4).mul_const f).sub
    (((h.const_mul 4).mul_const v).mul_const r)).const_mul β
  have d := g.div (((h.pow 2).const_mul v).const_add 4) (pos_den p t).ne'
  unfold returning speed denom
  convert d using 1 <;> first | rfl | (simp only [Pi.pow_apply,Pi.sub_apply]; ring)

def movedH (β : ℝ) (x : Site N) (i : Axis) (t : ℝ) (U : Field N) :=
  returning β (q x i U) (force x i U) (scalar x i U) t

def movedD (β : ℝ) (x : Site N) (i : Axis) (t : ℝ) (U : Field N) :=
  speed β (q x i U) (force x i U) (scalar x i U) t

lemma movedH_eq (w : Regular N) (β : ℝ) (x : Site N) (i : Axis) (t : ℝ) (U : Field N) :
    (movedH β x i t U:ℂ) = H β x i (change x i (-t) U) := by
  rw [H,force_turn w,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  simp only [movedH,returning,b,c,denom,neg_sq]
  ring

lemma movedH_cont (β : ℝ) (x : Site N) (i : Axis) :
    Continuous (Function.uncurry (movedH β x i)) := by
  have f := force_cont x i
  have v := q_cont x i
  have e := scalar_cont x i
  unfold Function.uncurry movedH returning
  apply Continuous.div
  · fun_prop
  · unfold denom
    fun_prop
  · exact fun z => (pos_den (q_nonneg x i z.2) z.1).ne'

lemma movedD_cont (β : ℝ) (x : Site N) (i : Axis) :
    Continuous (Function.uncurry (movedD β x i)) := by
  have f := force_cont x i
  have v := q_cont x i
  have e := scalar_cont x i
  unfold Function.uncurry movedD speed
  apply Continuous.div
  · unfold denom
    fun_prop
  · unfold denom
    fun_prop
  · exact fun z => pow_ne_zero 2 (pos_den (q_nonneg x i z.2) z.1).ne'

def movedRate (β : ℝ) (x : Site N) (i : Axis) (t : ℝ) (U : Field N) :=
  stepRate β x i t U * movedH β x i t U + stepExp β x i t U * movedD β x i t U

lemma movedRate_cont (β : ℝ) (x : Site N) (i : Axis) :
    Continuous (Function.uncurry (movedRate β x i)) :=
  ((stepRate_cont β x i).mul (movedH_cont β x i)).add
    ((stepExp_cont β x i).mul (movedD_cont β x i))

lemma movedRate_zero (β : ℝ) (x : Site N) (i : Axis) (U : Field N) :
    (movedRate β x i 0 U:ℂ) = H β x i U ^ 2 - (scalar x i U:ℂ) *
      Y β U x ⟨(i,i),le_rfl⟩ := by
  rw [movedRate,Complex.ofReal_add,Complex.ofReal_mul,rate_zero,q_y]
  simp [H,movedH,movedD,returning,speed,stepExp,exponent,denom]
  ring

end


/-! ## Weighted -/
section
/-- Test the shifted density against the unshifted force. The function D may
include other insertions, in addition to the oriented Wilson determinant. -/
def weighted (β : ℝ) (x : Site N) (i : Axis) (D : Field N → ℂ) (t : ℝ) :=
  ∫ U, (Torus.gauge β U:ℂ) * H β x i U * D (change x i t U) ∂prior N

lemma take_back (w : Regular N) (β : ℝ) (x : Site N) (i : Axis)
    (f : Continuous F) :
    weighted β x i F = fun t =>
      ∫ U, (Torus.gauge β U:ℂ) * F U * (↑(stepExp β x i t U * movedH β x i t U):ℂ)
      ∂prior N := by
  funext t
  let g := fun U : Field N =>
    (Torus.gauge β (change x i (-t) U):ℂ) * H β x i (change x i (-t) U) * F U
  have c : Continuous g :=
    ((Complex.continuous_ofReal.comp ((gauge_continuous β).comp
      (change_cont x i (-t)))).mul ((H_cont β x i).comp (change_cont x i (-t)))).mul f
  have s : weighted β x i F t = ∫ U, g U ∂prior N := by
    simpa only [g,weighted,change_inv] using haar_change x i t c
  rw [s]
  apply integral_congr_ae
  filter_upwards with U
  simp only [g,Complex.ofReal_mul,gauge_step w,movedH_eq w,stepExp]
  ring

lemma weighted_diff (w : Regular N) (β : ℝ) (x : Site N) (i : Axis)
    (f : Continuous F) (t : ℝ) :
    HasDerivAt (weighted β x i F)
      (∫ U, (Torus.gauge β U:ℂ) * F U * (movedRate β x i t U:ℂ) ∂prior N) t := by
  rw [take_back w β x i f]
  have a : Continuous (fun U => (Torus.gauge β U:ℂ) * F U) :=
    (Complex.continuous_ofReal.comp (gauge_continuous β)).mul f
  apply compact_diff (f:=fun t U =>
    (Torus.gauge β U:ℂ) * F U * (↑(stepExp β x i t U * movedH β x i t U):ℂ))
    (g:=fun t U => (Torus.gauge β U:ℂ) * F U * (movedRate β x i t U:ℂ))
  · intro r
    have c : Continuous (fun U => stepExp β x i r U * movedH β x i r U) :=
      ((stepExp_cont β x i).mul (movedH_cont β x i)).comp (f:=fun U : Field N => (r,U))
        ((continuous_const (y:=r)).prodMk continuous_id)
    exact a.mul (Complex.continuous_ofReal.comp c)
  · exact (a.comp (f:=fun z : ℝ × Field N => z.2) continuous_snd).mul
      (Complex.continuous_ofReal.comp (movedRate_cont β x i))
  · intro U s
    have m : HasDerivAt (fun r => movedH β x i r U) (movedD β x i s U) s :=
      returning_diff β _ _ _ s (q_nonneg x i U)
    exact ((stepDiff β x i s U).mul m).ofReal_comp.const_mul ((Torus.gauge β U:ℂ)*F U)

/-- Exact signed contact identity for every level. -/
theorem contact (w : Regular N) (β : ℝ) (k : ℤ) (x : Site N) (i : Axis)
    (f : Continuous F) :
    HasDerivAt (fun t => weighted β x i (fun U => determinant k U * F U) t / Z N β k)
      (expectation β k (fun U => F U * (H β x i U ^ 2 -
        (scalar x i U:ℂ) * Y β U x ⟨(i,i),le_rfl⟩))) 0 := by
  have h := (weighted_diff w β x i (F:=fun U => determinant k U * F U)
    ((determinant_continuous k).mul f) 0).div_const (Z N β k)
  simpa only [movedRate_zero,mul_assoc,expectation,density] using h

end


/-! ## Correction -/
section
def poly (m : ℕ) (s : ℝ) := ∑ j ∈ range m, s^j

lemma correct (m : ℕ) (s : ℝ) : poly m s * (1-s) = 1-s^m := by
  induction m with
  | zero => simp [poly]
  | succ m ih =>
    rw [show poly (m+1) s = poly m s + s^m by simp [poly,sum_range_succ],
      add_mul,ih,pow_succ]
    ring

def factor (m : ℕ) (x : Site N) (i : Axis) (U : Field N) : ℂ :=
  (poly m (cut x i U) : ℂ) / 4

lemma factor_cont (m : ℕ) (x : Site N) (i : Axis) : Continuous (factor m x i) :=
  (Complex.continuous_ofReal.comp
    (continuous_finsetSum _ (fun j _ => (cut_cont x i).pow j))).div_const 4

lemma correction (m : ℕ) (x : Site N) (i : Axis) (U : Field N) :
    factor m x i U * (scalar x i U:ℂ) = 1 - (cut x i U:ℂ)^m := by
  have e : poly m (cut x i U) / 4 * scalar x i U = 1 - (cut x i U)^m := by
    rw [← correct]
    unfold cut
    ring
  unfold factor
  exact_mod_cast e

lemma lin_sub (β : ℝ) (k : ℤ) (f : Continuous F) (g : Continuous G) :
    expectation β k F - expectation β k G =
      expectation β k (fun U => F U - G U) := by
  simp only [expectation,mul_sub,← sub_div]
  rw [integral_sub]
  · exact ((density_continuous β k).mul f).integrable_of_hasCompactSupport (.of_compactSpace _)
  · exact ((density_continuous β k).mul g).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The contact operator is specified without using Y in its definition.
The short polynomial co-rotates with the determinant. -/
def currentTest (m : ℕ) (β : ℝ) (k : ℤ) (x : Site N) (i : Axis) (F : Field N → ℂ) :=
  expectation β k (fun U => factor m x i U * F U * H β x i U ^ 2) -
    deriv (fun t => weighted β x i (fun U => determinant k U * (factor m x i U * F U)) t /
      Z N β k) 0

def dressed (m : ℕ) (β : ℝ) (x : Site N) (i : Axis) (U : Field N) :=
  Y β U x ⟨(i,i),le_rfl⟩ * (1 - (cut x i U:ℂ)^m)

theorem realization (w : Regular N) (m : ℕ) (β : ℝ) (k : ℤ) (x : Site N)
    (i : Axis) (f : Continuous F) :
    currentTest m β k x i F =
      expectation β k (fun U => F U * dressed m β x i U) := by
  have a : Continuous (fun U => factor m x i U * F U) := (factor_cont m x i).mul f
  have h : Continuous (fun U => H β x i U ^ 2) := (H_cont β x i).pow 2
  have b : Continuous (fun U => H β x i U ^ 2 - (scalar x i U:ℂ) *
      Y β U x ⟨(i,i),le_rfl⟩) :=
    h.sub ((Complex.continuous_ofReal.comp (scalar_cont x i)).mul (Y_continuous _ _ _))
  rw [currentTest,(contact w β k x i a).deriv]
  change expectation β k _ - expectation β k _ = _
  refine (lin_sub β k (a.mul h) (a.mul b)).trans ?_
  apply congrArg (expectation β k)
  funext U
  simp only [Pi.mul_apply,dressed,← correction]
  ring

lemma dressed_cont (m : ℕ) (β : ℝ) (x : Site N) (i : Axis) :
    Continuous (dressed m β x i) :=
  (Y_continuous β x ⟨(i,i),le_rfl⟩).mul
    (continuous_const.sub ((Complex.continuous_ofReal.comp (cut_cont x i)).pow m))

end


/-! ## MixedTrace -/
section
open Matrix

lemma polarized (X Y : Torus.Block) (p : X.trace = 0) (r : Y.trace = 0) :
    X * Y + Y * X = (X * Y).trace • (1:Torus.Block) := by
  rw [trace_fin_two] at p r
  have a := eq_neg_of_add_eq_zero_right p
  have b := eq_neg_of_add_eq_zero_right r
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,trace_fin_two,a,b] <;> ring

def overlap (x : Site N) (p : Label) (U : Field N) :=
  Stencil.component (blades U x p.val.1) (blades U x p.val.2)

lemma overlap_cont (x : Site N) (p : Label) : Continuous (overlap x p) :=
  comp_cont (A:=fun U => blades U x p.val.1) (B:=fun U => blades U x p.val.2)
    (blade_cont x p.val.1) (blade_cont x p.val.2)

lemma A_mixed (x : Site N) (p : Label) (U : Field N) :
    (A x p.val.1 U * A x p.val.2 U).trace = -2 * (overlap x p U:ℂ) := by
  have h := component_eq 1 U x p
  simp only [Y,Complex.ofReal_one] at h
  simp only [A,Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul,
    ← mul_assoc,Complex.I_mul_I,overlap]
  linear_combination -2 * h

theorem anticommutator (x : Site N) (p : Label) (U : Field N) :
    A x p.val.1 U * A x p.val.2 U + A x p.val.2 U * A x p.val.1 U =
      (-2 * (overlap x p U:ℂ)) • (1:Torus.Block) := by
  rw [polarized _ _ (A_trace ..) (A_trace ..),A_mixed x p]

lemma cycle (X Y Z : Torus.Block) :
    (Y * (X*Z)).trace + (Y * (Z*X)).trace = ((X*Y+Y*X)*Z).trace := by
  rw [Matrix.add_mul,trace_add,Matrix.mul_assoc X,Matrix.mul_assoc Y,add_comm,
    trace_mul_comm X,Matrix.mul_assoc]

lemma spun_trace (X Y : Torus.Block) (v : ℝ)
    (h : X*Y+Y*X=(-2*(v:ℂ)) • (1:Torus.Block)) (a u : ℝ) (P : SU) :
    (Y * (pair X a u * P.val)).trace + (Y * (P.val * pair X a u)).trace =
    2 * (a:ℂ) * (Y*P.val).trace - 4 * (u:ℂ) * v * halfTrace P := by
  have e := cycle X Y P.val
  rw [h,Matrix.smul_mul,Matrix.one_mul,trace_smul,smul_eq_mul,trace_half] at e
  simp only [pair,Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.one_mul,Matrix.mul_one,trace_add,trace_smul,smul_eq_mul]
  linear_combination (u:ℂ) * e

lemma spun_vector (x : Site N) (p : Label) (U : Field N) (t : ℝ) (P : SU) :
    let i := p.val.1
    let j := p.val.2
    (vector (A x j U) (turn x i t U * P) + vector (A x j U) (P * turn x i t U)) / 2 =
      c (q x i U) t * vector (A x j U) P +
      b (q x i U) t * overlap x p U * halfTrace P := by
  dsimp only
  have h := congrArg Complex.re
    (spun_trace _ _ _ (anticommutator x p U)
      (c (q x p.val.1 U) t) (b (q x p.val.1 U) t) P)
  change ((A x p.val.2 U * (turn x p.val.1 t U * P).val).trace +
    (A x p.val.2 U * (P * turn x p.val.1 t U).val).trace).re = _ at h
  simp [Complex.mul_re,Complex.mul_im] at h
  simp [vector]
  linarith only [h]

end


/-! ## Detector -/
section
open Matrix

/-- Contract the force on link i with the raw clover of label j. -/
def second (x : Site N) (p : Label) (U : Field N) :=
  ∑ z, vector (A x p.val.2 U) (fan U x p.val.1 z)

def K (β : ℝ) (x : Site N) (p : Label) (U : Field N) : ℂ :=
  (β:ℂ) * (second x p U:ℂ)

lemma second_diag (x : Site N) (i : Axis) :
    second x ⟨(i,i),le_rfl⟩ = force x i := funext (sum_vector x i)

lemma A_cont (x : Site N) (i : Axis) : Continuous (A x i) :=
  (continuous_const (y:=Complex.I)).smul (clover_continuous x i)

lemma vec_cont {P : Field N → SU} {X : Field N → Torus.Block}
    (a : Continuous X) (g : Continuous P) :
    Continuous (fun U => vector (X U) (P U)) :=
  (Complex.continuous_re.comp (a.matrix_mul (continuous_subtype_val.comp g)).matrix_trace).neg.div_const 2

lemma second_cont (x : Site N) (p : Label) : Continuous (second x p) :=
  continuous_finsetSum _ fun z _ => vec_cont (A_cont _ _) (fan_cont _ _ z)

lemma K_cont (β : ℝ) (x : Site N) (p : Label) : Continuous (K β x p) :=
  continuous_const.mul (Complex.continuous_ofReal.comp (second_cont x p))

/-- Average the two ways to use the rotated color frame in the detector.
The determinant is varied on the i-link in the direction of Xᵢ in both terms. -/
def detector (x : Site N) (p : Label) (t : ℝ) (U : Field N) : ℝ :=
  let i := p.val.1
  let j := p.val.2
  let h := turn x i t U
  let X := A x j (change x i t U)
  ∑ z, (vector X (fan U x i z) + vector X (h * fan U x i z * h⁻¹)) / 2

lemma detector_cont (x : Site N) (p : Label) (t : ℝ) :
    Continuous (detector x p t) := by
  have a := (A_cont x p.val.2).comp (change_cont x p.val.1 t)
  have h := turn_cont x p.val.1 t
  apply continuous_finsetSum
  intro z _
  have u := fan_cont x p.val.1 z
  exact ((vec_cont a u).add (vec_cont a ((h.mul u).mul h.inv))).div_const _

lemma detector_zero (x : Site N) (p : Label) (U : Field N) :
    detector x p 0 U = second x p U := by
  simp only [detector,second,change_zero,turn_zero,inv_one,one_mul,mul_one]
  apply sum_congr rfl
  intro z _
  ring

lemma turn_const (x : Site N) (i : Axis) (t u : ℝ) (U : Field N) :
    turn x i t (change x i u U) = turn x i t U := hit_turn ..

lemma detector_pull (w : Regular N) (x : Site N) (p : Label) (t : ℝ) (U : Field N) :
    detector x p (-t) (change x p.val.1 t U) =
      c (q x p.val.1 U) t * second x p U +
        b (q x p.val.1 U) t * overlap x p U * scalar x p.val.1 U := by
  simp only [detector,turn_const,change_inv,moved_fan w,turn_back,inv_mul_cancel_left,inv_inv]
  simp only [spun_vector x p U t,sum_add_distrib,← mul_sum,scalar,second]

end


/-! ## Scan -/
section
def sweep (β v f y r t : ℝ) :=
  β * ((4-v*t^2)*f - 4*t*y*r) / denom v t

def slope (β v f y r t : ℝ) :=
  (β * (-2*v*t*f - 4*y*r) * denom v t -
    β * ((4-v*t^2)*f - 4*t*y*r) * (2*v*t)) / (denom v t)^2

lemma sweep_diff (β v f y r t : ℝ) (p : 0 ≤ v) :
    HasDerivAt (sweep β v f y r) (slope β v f y r t) t := by
  have h := hasDerivAt_id' t
  have g := (((((h.pow 2).const_mul v).const_sub 4).mul_const f).sub
    (((h.const_mul 4).mul_const y).mul_const r)).const_mul β
  have d := g.div (((h.pow 2).const_mul v).const_add 4) (pos_den p t).ne'
  unfold sweep slope denom
  convert d using 1 <;> first | rfl | (simp only [Pi.pow_apply,Pi.sub_apply]; ring)

def scan (β : ℝ) (x : Site N) (p : Label) (t : ℝ) (U : Field N) :=
  sweep β (q x p.val.1 U) (second x p U) (overlap x p U) (scalar x p.val.1 U) t

def scanD (β : ℝ) (x : Site N) (p : Label) (t : ℝ) (U : Field N) :=
  slope β (q x p.val.1 U) (second x p U) (overlap x p U) (scalar x p.val.1 U) t

lemma scan_eq (w : Regular N) (β : ℝ) (x : Site N) (p : Label) (t : ℝ) (U : Field N) :
    scan β x p t U = β * detector x p t (change x p.val.1 (-t) U) := by
  have a := detector_pull w x p (-t) U
  rw [neg_neg] at a
  rw [a]
  simp only [scan,sweep,b,c,denom,neg_sq]
  ring

lemma scan_cont (β : ℝ) (x : Site N) (p : Label) :
    Continuous (Function.uncurry (scan β x p)) := by
  have f := second_cont x p
  have y := overlap_cont x p
  have v := q_cont x p.val.1
  have e := scalar_cont x p.val.1
  unfold Function.uncurry scan sweep
  apply Continuous.div
  · fun_prop
  · unfold denom
    fun_prop
  · exact fun z => (pos_den (q_nonneg x p.val.1 z.2) z.1).ne'

lemma scanD_cont (β : ℝ) (x : Site N) (p : Label) :
    Continuous (Function.uncurry (scanD β x p)) := by
  have f := second_cont x p
  have y := overlap_cont x p
  have v := q_cont x p.val.1
  have e := scalar_cont x p.val.1
  unfold Function.uncurry scanD slope
  apply Continuous.div
  · unfold denom
    fun_prop
  · unfold denom
    fun_prop
  · exact fun z => pow_ne_zero 2 (pos_den (q_nonneg x p.val.1 z.2) z.1).ne'

def scanRate (β : ℝ) (x : Site N) (p : Label) (t : ℝ) (U : Field N) :=
  stepRate β x p.val.1 t U * scan β x p t U + stepExp β x p.val.1 t U * scanD β x p t U

lemma scanRate_cont (β : ℝ) (x : Site N) (p : Label) :
    Continuous (Function.uncurry (scanRate β x p)) :=
  ((stepRate_cont β x p.val.1).mul (scan_cont β x p)).add
    ((stepExp_cont β x p.val.1).mul (scanD_cont β x p))

lemma scanRate_zero (β : ℝ) (x : Site N) (p : Label) (U : Field N) :
    (scanRate β x p 0 U:ℂ) = H β x p.val.1 U * K β x p U -
      (scalar x p.val.1 U:ℂ) * Y β U x p := by
  rw [scanRate,Complex.ofReal_add,Complex.ofReal_mul,rate_zero,component_eq]
  simp [H,K,scan,scanD,sweep,slope,stepExp,exponent,denom,overlap]
  ring

end


/-! ## Six -/
section
def directional (β : ℝ) (x : Site N) (p : Label) (D : Field N → ℂ) (t : ℝ) :=
  ∫ U, (Torus.gauge β U:ℂ) * ((β:ℂ) * (detector x p t U:ℂ)) * D (change x p.val.1 t U) ∂prior N

lemma transfer_detector (w : Regular N) (β : ℝ) (x : Site N) (p : Label)
    (f : Continuous F) :
    directional β x p F = fun t =>
      ∫ U, (Torus.gauge β U:ℂ) * F U * (↑(stepExp β x p.val.1 t U * scan β x p t U):ℂ)
      ∂prior N := by
  funext t
  let g := fun U : Field N =>
    (Torus.gauge β (change x p.val.1 (-t) U):ℂ) * ((β:ℂ) * (detector x p t (change x p.val.1 (-t) U):ℂ)) * F U
  have c : Continuous g :=
    ((Complex.continuous_ofReal.comp ((gauge_continuous β).comp
      (change_cont x p.val.1 (-t)))).mul ((continuous_const (y:=(β:ℂ))).mul (Complex.continuous_ofReal.comp ((detector_cont x p t).comp (change_cont x p.val.1 (-t)))))).mul f
  have s : directional β x p F t = ∫ U, g U ∂prior N := by
    simpa only [g,directional,change_inv] using haar_change x p.val.1 t c
  rw [s]
  apply integral_congr_ae
  filter_upwards with U
  simp only [g,Complex.ofReal_mul,gauge_step w,scan_eq w,stepExp]
  ring

lemma directional_diff (w : Regular N) (β : ℝ) (x : Site N) (p : Label)
    (f : Continuous F) (t : ℝ) :
    HasDerivAt (directional β x p F)
      (∫ U, (Torus.gauge β U:ℂ) * F U * (scanRate β x p t U:ℂ) ∂prior N) t := by
  rw [transfer_detector w β x p f]
  have a : Continuous (fun U => (Torus.gauge β U:ℂ) * F U) :=
    (Complex.continuous_ofReal.comp (gauge_continuous β)).mul f
  apply compact_diff (f:=fun t U =>
    (Torus.gauge β U:ℂ) * F U * (↑(stepExp β x p.val.1 t U * scan β x p t U):ℂ))
    (g:=fun t U => (Torus.gauge β U:ℂ) * F U * (scanRate β x p t U:ℂ))
  · intro r
    have c : Continuous (fun U => stepExp β x p.val.1 r U * scan β x p r U) :=
      ((stepExp_cont β x p.val.1).mul (scan_cont β x p)).comp (f:=fun U : Field N => (r,U))
        ((continuous_const (y:=r)).prodMk continuous_id)
    exact a.mul (Complex.continuous_ofReal.comp c)
  · exact (a.comp (f:=fun z : ℝ × Field N => z.2) continuous_snd).mul
      (Complex.continuous_ofReal.comp (scanRate_cont β x p))
  · intro U s
    have m : HasDerivAt (fun r => scan β x p r U) (scanD β x p s U) s :=
      sweep_diff β _ _ _ _ s (q_nonneg x p.val.1 U)
    exact ((stepDiff β x p.val.1 s U).mul m).ofReal_comp.const_mul ((Torus.gauge β U:ℂ)*F U)

/-- Exact signed contact identity for every level. -/
theorem six_contact (w : Regular N) (β : ℝ) (k : ℤ) (x : Site N) (p : Label)
    (f : Continuous F) :
    HasDerivAt (fun t => directional β x p (fun U => determinant k U * F U) t / Z N β k)
      (expectation β k (fun U => F U * (H β x p.val.1 U * K β x p U -
        (scalar x p.val.1 U:ℂ) * Y β U x p))) 0 := by
  have h := (directional_diff w β x p (F:=fun U => determinant k U * F U)
    ((determinant_continuous k).mul f) 0).div_const (Z N β k)
  simpa only [scanRate_zero,mul_assoc,expectation,density] using h

end


/-! ## Plateau -/
section
/-- A regularized inverse for the sum of the four scalar parts.
It is exact for average loss at most 1/2. -/
def lambda (s : ℝ) := 1-s + max 0 (s-1/2)^2
def reg (s : ℝ) := (4 * lambda s)⁻¹
def keep (s : ℝ) := (1-s) / lambda s

lemma lambda_lo (s : ℝ) : 1/4 ≤ lambda s := by
  unfold lambda
  rcases le_total (s-1/2) 0 with h | h
  · rw [max_eq_left h]
    linarith
  rw [max_eq_right h]
  linarith only [sq_nonneg (s-1)]

lemma lambda_pos (s : ℝ) : 0 < lambda s :=
  lt_of_lt_of_le (by norm_num) (lambda_lo s)

lemma inv_safe (s : ℝ) : 0 < reg s ∧ reg s ≤ 1 := by
  have a := lambda_pos s
  refine ⟨inv_pos.mpr (by positivity),inv_le_one_of_one_le₀ ?_⟩
  linarith only [lambda_lo s]

lemma keep_le (s : ℝ) : |keep s| ≤ 1 := by
  rw [keep,abs_div,abs_of_pos (lambda_pos s),div_le_one (lambda_pos s)]
  apply abs_le.mpr
  unfold lambda
  constructor
  · rcases le_total (s-1/2) 0 with h | h
    · rw [max_eq_left h]
      linarith
    rw [max_eq_right h]
    linarith only [sq_nonneg (s-3/2)]
  · exact le_add_of_nonneg_right (sq_nonneg _)

lemma keep_one (h : s ≤ 1/2) : keep s = 1 := by
  have v : lambda s = 1 - s := by
    rw [lambda,max_eq_left (sub_nonpos.mpr h)]
    ring
  rw [keep,v,div_self (by linarith)]

lemma reg_cont : Continuous reg := by
  have c : Continuous lambda := by unfold lambda; fun_prop
  exact (continuous_const.mul c).inv₀ (fun s => mul_ne_zero (by norm_num) (lambda_pos s).ne')

lemma keep_eq (s : ℝ) : keep s = reg s * (4*(1-s)) := by
  rw [keep,reg]
  have v := (lambda_pos s).ne'
  field_simp

lemma keep_cont : Continuous keep := by
  simp_rw [show keep = fun z => reg z * (4 * (1-z)) from funext keep_eq]
  exact reg_cont.mul (continuous_const.mul (continuous_const.sub continuous_id))

def weight (x : Site N) (i : Axis) (U : Field N) : ℂ := reg (cut x i U)
def chi (x : Site N) (i : Axis) (U : Field N) : ℂ := keep (cut x i U)

lemma weight_cont (x : Site N) (i : Axis) : Continuous (weight x i) :=
  Complex.continuous_ofReal.comp (reg_cont.comp (cut_cont x i))
lemma chi_cont (x : Site N) (i : Axis) : Continuous (chi x i) :=
  Complex.continuous_ofReal.comp (keep_cont.comp (cut_cont x i))

lemma chi_bound (x : Site N) (i : Axis) (U : Field N) : ‖chi x i U‖ ≤ 1 := by
  rw [chi,Complex.norm_real,Real.norm_eq_abs]
  exact keep_le _

lemma keep_scalar (x : Site N) (i : Axis) (U : Field N) :
    weight x i U * (scalar x i U:ℂ) = chi x i U := by
  rw [weight,chi,keep_eq,← Complex.ofReal_mul]
  have h : 4*(1 - cut x i U) = scalar x i U := by unfold cut; ring
  rw [h]

end


/-! ## Operator -/
section
/-- The contact observable is a weak operator on test functions.
Only force detectors, local rotations, the regulator and the scalar correction enter. -/
def insertion (β : ℝ) (k : ℤ) (x : Site N) (p : Label) (F : Field N → ℂ) :=
  expectation β k (fun U =>
    weight x p.val.1 U * F U * (H β x p.val.1 U * K β x p U)) -
    deriv (fun t => directional β x p
      (fun U => determinant k U * (weight x p.val.1 U * F U)) t / Z N β k) 0

/-- A local representative, used to estimate the insertion. -/
def localXJ (β : ℝ) (x : Site N) (p : Label) (U : Field N) :=
  chi x p.val.1 U * Y β U x p

lemma localXJ_cont (β : ℝ) (x : Site N) (p : Label) : Continuous (localXJ β x p) :=
  (chi_cont x p.val.1).mul (Y_continuous β x p)

theorem exact_contact (w : Regular N) (β : ℝ) (k : ℤ) (x : Site N) (p : Label)
    (f : Continuous F) :
    insertion β k x p F =
      expectation β k (fun U => F U * localXJ β x p U) := by
  have a : Continuous (fun U => weight x p.val.1 U * F U) := (weight_cont x p.val.1).mul f
  have h : Continuous (fun U => H β x p.val.1 U * K β x p U) :=
    (H_cont β x p.val.1).mul (K_cont β x p)
  have b : Continuous (fun U => H β x p.val.1 U * K β x p U -
      (scalar x p.val.1 U:ℂ) * Y β U x p) :=
    h.sub ((Complex.continuous_ofReal.comp (scalar_cont x p.val.1)).mul (Y_continuous _ _ _))
  rw [insertion,(six_contact w β k x p a).deriv]
  refine (lin_sub β k (a.mul h) (a.mul b)).trans ?_
  apply congrArg (expectation β k)
  funext U
  simp only [Pi.mul_apply,localXJ,← keep_scalar]
  ring

lemma localXJ_small (e : ∀ j z, loss (blades U x j z) ≤ 1/2) (β : ℝ) (p : Label) :
    localXJ β x p U = Y β U x p := by
  simp only [localXJ,chi,keep_one (cut_le (i:=p.val.1) e),Complex.ofReal_one,one_mul]

def output (β : ℝ) (k : ℤ) (x : Site N) (p : Label) :=
  insertion β k x p (fun _ => 1)

lemma output_eq (w : Regular N) (β : ℝ) (k : ℤ) (x : Site N) (p : Label) :
    output β k x p = expectation β k (localXJ β x p) := by
  simp only [output,exact_contact w _ _ _ _ continuous_const,one_mul]

end


/-! ## Window -/
section
variable {a v C B E : ℝ} {r₀ : Mesh 1}
variable {sites : Fin n → Site N} {p : Fin n → Label} {mask : Fin n → Bool}
variable {arr arr' : Fin n → Field N → ℂ}

/-- Any subset can be replaced, on the same signed torus. -/
def readAt (β : ℝ) (x : Site N) (p : Label) (on : Bool) (U : Field N) :=
  if on then localXJ β x p U else Y β U x p

lemma read_cont (β : ℝ) (x : Site N) (p : Label) (on : Bool) :
    Continuous (readAt β x p on) := by
  cases on
  · exact Y_continuous ..
  · exact localXJ_cont ..

lemma chi_dep (e : ∀ j z, blades U x j z = blades V y j z) (i : Axis) :
    chi x i U = chi y i V := by
  have h := fan_lift (A:=fun _ : Unit => U) (B:=fun _ => V) (x:=x) (y:=y)
    (fun _ => e) () i
  simp only [chi,cut,scalar,h]

lemma read_dep (e : ∀ j z, blades U x j z = blades V y j z) (p : Label)
    (β : ℝ) (on : Bool) : readAt β x p on U = readAt β y p on V := by
  simp only [readAt,localXJ,component_eq,chi_dep e,funext (e _)]

lemma read_slide (v x : Site N) (U : Field N) (β : ℝ) (p : Label) (on : Bool) :
    readAt β x p on (slide v U) = readAt β (addr v x) p on U := by
  apply read_dep
  intro j z
  simp only [blades,leaf,path_slide,face_slide,addr_back]

lemma read_bound (a : 0 ≤ β) (x : Site N) (U : Field N) (p : Label) (on : Bool) :
    ‖readAt β x p on U‖ ≤ β := by
  cases on
  · exact Y_bound a U x p
  change ‖chi x p.val.1 U * Y β U x p‖ ≤ β
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (chi_bound ..)).trans (Y_bound a U x p)

def cardTest (N : Shape) (β : ℝ) (p : Label) (on : Bool) (U : Field N) :=
  readAt β (pivot N) p on U / (β:ℂ)

lemma card_box (w : Wide N) (a : 0 < β) (p : Label) (on : Bool) :
    Box 7 (cardTest N β p on) := by
  refine ⟨((read_cont _ _ _ _).div_const _).measurable,?_,?_⟩
  · intro U
    rw [cardTest,norm_div,Complex.norm_real,Real.norm_of_nonneg a.le,div_le_one a]
    exact read_bound a.le _ _ _ _
  intro U V e
  have h : Unpaired.inner (Chart.input U) = Unpaired.inner (Chart.input V) := by
    funext z
    refine e _ _ fun d => ?_
    change (((z.1.2 d).val : ZMod (N d).val)).val < 7
    rw [ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans_lt (z.1.2 d).isLt
  apply congrArg (fun z : ℂ => z/(β:ℂ))
  apply read_dep
  intro j z
  rw [tile_blade w U,tile_blade w V,h]

lemma no_alarm (a : U ∉ alarm N 6 (1/2)) (j : Axis) (z : Corners) :
    loss (blades U (pivot N) j z) ≤ 1/2 := by
  obtain ⟨l,e⟩ := pivot_slot N (j+1) (j+2) z.1 z.2
  have t : loss (face U (atSlot N l) (j+1) (j+2)) ≤ 1/2 :=
    le_of_not_gt fun r => a (Set.mem_iUnion.mpr ⟨l,Set.mem_iUnion.mpr ⟨j,r⟩⟩)
  rw [e] at t
  simpa only [blades,leaf,loss,half_conj] using t

lemma no_change (a : U ∉ alarm N 6 (1/2)) (β : ℝ) (p : Label) (on : Bool) :
    cardTest N β p on U = cardTest N β p false U := by
  simp only [cardTest,readAt,localXJ_small (no_alarm a),ite_self]

end


/-! ## Same -/
section
variable {a v C B E : ℝ} {r₀ : Mesh 1}
variable {sites : Fin n → Site N} {p : Fin n → Label} {mask : Fin n → Bool}
variable {arr arr' : Fin n → Field N → ℂ}

def tests (N : Shape) (β : ℝ) (p : Fin n → Label) (mask : Fin n → Bool) :=
  fun j => cardTest N β (p j) (mask j)

def onGrid (β : ℝ) (sites : Fin n → Site N) (p : Fin n → Label)
    (mask : Fin n → Bool) (j : Fin n) := readAt β (sites j) (p j) (mask j)

lemma sample_eq (β : ℝ) (sites : Fin n → Site N) (p : Fin n → Label)
    (mask : Fin n → Bool) (j : Fin n) (U : Field N) :
    marginal sites (tests N β p mask) j U = onGrid β sites p mask j U / (β:ℂ) := by
  have e : addr (sites j-pivot N) (pivot N) = sites j := by
    change pivot N + (sites j-pivot N) = sites j
    abel
  rw [LocalPhase.marginal,tests,cardTest,read_slide,e]
  rfl

lemma sample_same (a : U ∈ allowed sites (1/2)) (β : ℝ) (p : Fin n → Label)
    (mask : Fin n → Bool) (j : Fin n) :
    marginal sites (tests N β p mask) j U =
    marginal sites (tests N β p (fun _ => false)) j U :=
  no_change (a j) _ _ _

lemma law_same (β : ℝ) (k : ℤ) (e : ∀ U ∈ allowed sites v, F U = G U) :
    law β k sites v F = law β k sites v G := by
  have a : (allowed sites v).indicator F = (allowed sites v).indicator G := by
    funext U
    by_cases h : U ∈ allowed sites v
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem h,e U h]
    simp only [Set.indicator_of_notMem h]
  rw [law,law,a]

def clipped (β : ℝ) (k : ℤ) (sites : Fin n → Site N) (C : ℝ)
    (arr : Fin n → Field N → ℂ) :=
  law β k sites (1/2) (scatter sites (rebase C arr (newMeans β k sites (1/2) arr)))

def full (β : ℝ) (k : ℤ) (sites : Fin n → Site N) (C : ℝ)
    (arr : Fin n → Field N → ℂ) :=
  expectation β k (scatter sites (rebase C arr (means β k sites arr)))

lemma clipped_same (β C : ℝ) (k : ℤ) (sites : Fin n → Site N) (p : Fin n → Label)
    (mask : Fin n → Bool) :
    clipped β k sites C (tests N β p mask) =
      clipped β k sites C (tests N β p (fun _ => false)) := by
  have h : newMeans β k sites (1/2) (tests N β p mask) =
      newMeans β k sites (1/2) (tests N β p (fun _ => false)) := by
    funext j
    exact law_same β k (fun U a => sample_same a β p mask j)
  rw [clipped,clipped,h]
  apply law_same
  intro U a
  apply prod_congr rfl
  intro j _
  simp only [rebase,offCenter,tests, no_change (a j)]

lemma full_close (z : Joint β k sites (1/2) C u) (h : 1 ≤ C) (d : u ≤ 1)
    (w : Wide N) (b : 0 < β) (p : Fin n → Label) (mask : Fin n → Bool) :
    ‖full β k sites C (tests N β p mask) -
      full β k sites C (tests N β p (fun _ => false))‖ ≤ 2*(((n:ℝ)+1)*u) := by
  have e (f : Fin n → Bool) :
      ‖clipped β k sites C (tests N β p f) - full β k sites C (tests N β p f)‖ ≤
        ((n:ℝ)+1)*u :=
    z.centered h d (fun j => card_box w b (p j) (f j))
  rw [two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (clipped β k sites C (tests N β p mask)) _).trans ?_
  refine add_le_add (by rw [norm_sub_rev]; exact e mask) ?_
  rw [clipped_same β C k sites p mask]
  exact e _

end


/-! ## Units -/
section
variable {a v C B E : ℝ} {r₀ : Mesh 1}
variable {sites : Fin n → Site N} {p : Fin n → Label} {mask : Fin n → Bool}
variable {arr arr' : Fin n → Field N → ℂ}

def own (β : ℝ) (k : ℤ) (sites : Fin n → Site N) (p : Fin n → Label)
    (mask : Fin n → Bool) :=
  fun j => expectation β k (onGrid β sites p mask j)

def fluct (β : ℝ) (k : ℤ) (sites : Fin n → Site N) (p : Fin n → Label)
    (mask : Fin n → Bool) (U : Field N) :=
  ∏ j, (onGrid β sites p mask j U - own β k sites p mask j)

lemma own_scale (β : ℝ) (k : ℤ) (sites : Fin n → Site N) (p : Fin n → Label)
    (mask : Fin n → Bool) (j : Fin n) :
    means β k sites (tests N β p mask) j = own β k sites p mask j / (β:ℂ) := by
  rw [means,funext (sample_eq β sites p mask j),expect_div]
  rfl

lemma restore (β C : ℝ) (k : ℤ) (sites : Fin n → Site N) (p : Fin n → Label)
    (mask : Fin n → Bool) :
    full β k sites C (tests N β p mask) =
      expectation β k (fluct β k sites p mask) / (markScale C β : ℂ)^n := by
  have v : scatter sites (rebase C (tests N β p mask)
        (means β k sites (tests N β p mask))) =
      fun U => fluct β k sites p mask U / (markScale C β : ℂ)^n := by
    funext U
    have h (j) : tests N β p mask j (slide (sites j-pivot N) U) =
        onGrid β sites p mask j U / (β:ℂ) := sample_eq β sites p mask j U
    simp only [scatter,rebase,offCenter,h,own_scale,← sub_div,div_div,
      fluct,markScale,Complex.ofReal_mul,prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [full,v,expect_div]

def trial (k : ℤ) (p : Fin n → Label) (mask : Fin n → Bool) (o : Observation 1 n) :=
  expectation (beta 1 o.grid.a) k (fluct (beta 1 o.grid.a) k o.node p mask) /
    (o.grid.a:ℂ)^(3*n)

lemma trial_plain (k : ℤ) (p : Fin n → Label) (o : Observation 1 n) :
    trial k p (fun _ => false) o = localRead k p o := by
  rw [trial,← expect_div]
  simp only [fluct,onGrid,own,readAt,Bool.false_eq_true,if_false,localRead,prodMean,
    localQ,target,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,pow_mul]
  rfl

lemma mark_loss (z : Joint β k sites (1/2) C u) (h : 1 ≤ C) (d : u ≤ 1)
    (w : Wide N) (b : 0 < β) (p : Fin n → Label) (mask : Fin n → Bool) :
    ‖expectation β k (fluct β k sites p mask) -
      expectation β k (fluct β k sites p (fun _ => false))‖ ≤
      2*(((n:ℝ)+1)*u)*markScale C β^n := by
  have a := full_close z h d w b p mask
  have t : 0 < markScale C β := mul_pos b (by linarith)
  rw [restore,restore,← sub_div,norm_div,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg t.le,div_le_iff₀ (pow_pos t _)] at a
  exact a

end


/-! ## Accuracy -/
section
variable {a v C B E : ℝ} {r₀ : Mesh 1}
variable {sites : Fin n → Site N} {p : Fin n → Label} {mask : Fin n → Bool}
variable {arr arr' : Fin n → Field N → ℂ}

lemma scaled_loss {o : Observation 1 n} {j : ℕ}
    (z : Joint (beta 1 o.grid.a) k o.node (1/2) C (o.grid.a^(j+4*n+1)))
    (h : 1 ≤ C) (d : o.grid.a ≤ 1) (w : Wide o.grid.sides)
    (p : Fin n → Label) (mask : Fin n → Bool) :
    ‖trial k p mask o - localRead k p o‖ ≤
      (2*wordFactor n C)*o.grid.a^(j+1) := by
  have r := mark_loss z h (pow_le_one₀ o.grid.pos.le d) w (beta_pos o.grid) p mask
  rw [← trial_plain,trial,trial,← sub_div,norm_div,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg o.grid.pos.le]
  refine (div_le_div_of_nonneg_right r (pow_pos o.grid.pos _).le).trans_eq ?_
  rw [mul_assoc (2:ℝ),mul_div_assoc,word_scale,← mul_assoc]

lemma eventual_window (k : ℤ) (h : L ∈ sizes) (r : 0 < n) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j : ℕ, ∀ᶠ o : Mesh 1 in approach thermalNode L,
      ∀ x : Fin n → Site o.sides, Joint (beta 1 o.a) k x (1/2) C (o.a^(j+1)) := by
  obtain ⟨D,l,t⟩ := joint_window k h r (l:=1) (c:=1) zero_lt_one zero_lt_one
  refine ⟨D,l,fun j => ?_⟩
  have e := (large_beta (r:=id) (spacing L)).eventually
    (MarkFlow.radius_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))
  filter_upwards [e,t j] with o v a x
  exact a x _ (by simpa only [one_mul,div_one,id_eq] using v.le)

/-- Arbitrarily high powers even after all 3n inverse powers of the spacing
and after recomputing every single-site mean in the signed measure. -/
theorem accurate (k : ℤ) (h : L ∈ sizes) (r : 0 < n) (j : ℕ) :
    ∀ᶠ o : Mesh 1 in approach thermalNode L, ∀ z : Observation 1 n, z.grid = o →
      ∀ (p : Fin n → Label) (mask : Fin n → Bool),
      ‖trial k p mask z - localRead k p z‖ ≤ o.a^(j+1) := by
  obtain ⟨D,b,t⟩ := eventual_window k h r
  filter_upwards [t (j+1+4*n),wide_eventually h,(spacing L).eventually
    (gt_mem_nhds zero_lt_one),spare_power L (2*wordFactor n D) j] with o v w a d z e p m
  subst o
  exact (scaled_loss (v z.node) b a.le w p m).trans d

theorem negligible (k : ℤ) {X : Samples n} (h : X.1 ∈ sizes) (r : 0 < n)
    (p : Fin n → Label) (mask : Fin n → Bool) :
    Tendsto (fun o => trial k p mask o - localRead k p o) (approach fieldNode X) (𝓝 0) := by
  apply squeeze_zero_norm' _ ((spacing _).comp (grid_tends X))
  filter_upwards [(grid_tends X).eventually (accurate k h r 0)] with o g
  simpa only [Function.comp_apply,zero_add,pow_one] using g o rfl p mask

end


/-! ## Weak -/
section
abbrev Law (N : Shape) := (Field N → ℂ) → ℂ

/-- Adjoint action of the original link translation on density tests.
The denominator is the strictly positive, purely gauge factor. -/
def transported (β : ℝ) (x : Site N) (p : Label) (t : ℝ) (U : Field N) : ℂ :=
  let V := change x p.val.1 (-t) U
  ((Torus.gauge β V / Torus.gauge β U * (β * detector x p t V) : ℝ) : ℂ)

def baseMark (β : ℝ) (x : Site N) (p : Label) (U : Field N) :=
  weight x p.val.1 U * (H β x p.val.1 U * K β x p U)

def movingMark (β : ℝ) (x : Site N) (p : Label) (t : ℝ) (U : Field N) :=
  weight x p.val.1 U * transported β x p t U

def couple (β : ℝ) (x : Site N) (p : Label) (J : Law N) (F : Field N → ℂ) :=
  J (fun U => F U * baseMark β x p U) -
    deriv (fun t => J (fun U => F U * movingMark β x p t U)) 0

lemma transported_eq (w : Regular N) (β : ℝ) (x : Site N) (p : Label) (t : ℝ) (U : Field N) :
    transported β x p t U = (↑(stepExp β x p.val.1 t U * scan β x p t U):ℂ) := by
  dsimp only [transported]
  rw [gauge_step w,scan_eq w,mul_div_cancel_left₀ _ (gauge_pos β U).ne']
  rfl

lemma baseMark_cont (β : ℝ) (x : Site N) (p : Label) :
    Continuous (baseMark β x p) :=
  (weight_cont _ _).mul ((H_cont _ _ _).mul (K_cont _ _ _))

lemma movingMark_cont (w : Regular N) (β : ℝ) (x : Site N) (p : Label) (t : ℝ) :
    Continuous (movingMark β x p t) := by
  unfold movingMark
  simp only [transported_eq w]
  have h : Continuous (fun U => stepExp β x p.val.1 t U * scan β x p t U) :=
    ((stepExp_cont β x p.val.1).mul (scan_cont β x p)).comp (f:=fun U : Field N => (t,U))
      ((continuous_const (y:=t)).prodMk continuous_id)
  exact (weight_cont _ _).mul (Complex.continuous_ofReal.comp h)

/-- One step of the density response, valid for arbitrary continuous tests. -/
lemma variation (w : Regular N) (β : ℝ) (k : ℤ) (x : Site N) (p : Label)
    (f : Continuous F) (t : ℝ) :
    expectation β k (fun U => F U * movingMark β x p t U) =
      directional β x p (fun U => determinant k U * (weight x p.val.1 U * F U)) t /
        Z N β k := by
  have v : Continuous (fun U => determinant k U * (weight x p.val.1 U * F U)) :=
    (determinant_continuous k).mul ((weight_cont x p.val.1).mul f)
  rw [transfer_detector w β x p v,expectation]
  congr 1
  apply integral_congr_ae
  filter_upwards with U
  rw [density,movingMark,transported_eq w]
  ring

theorem couple_eq (w : Regular N) (β : ℝ) (k : ℤ) (x : Site N) (p : Label)
    (f : Continuous F) :
    couple β x p (expectation β k) F = insertion β k x p F := by
  rw [couple,insertion]
  simp only [variation w β k x p f]
  congr 1
  apply congrArg (expectation β k)
  funext U
  rw [baseMark]
  ring

end


/-! ## Realized -/
section
def Represents (β : ℝ) (k : ℤ) (J : Law N) (D : Field N → ℂ) : Prop :=
  Continuous D ∧ ∀ F, Continuous F → J F = expectation β k (fun U => D U * F U)

variable {J : Law N} {D : Field N → ℂ}

lemma couple_mark (w : Regular N) (x : Site N) (p : Label)
    (r : Represents β k J D) (f : Continuous F) :
    couple β x p J F =
      expectation β k (fun U => D U * F U * localXJ β x p U) := by
  rw [← exact_contact w β k x p (F:=fun U => D U * F U) (r.1.mul f),
    ← couple_eq w β k x p (F:=fun U => D U * F U) (r.1.mul f)]
  have b := r.2 (fun U => F U * baseMark β x p U) (f.mul (baseMark_cont _ _ _))
  have a (t : ℝ) := r.2 (fun U => F U * movingMark β x p t U)
    (f.mul (movingMark_cont w _ _ _ _))
  simp only [couple,b,a,mul_assoc]

def attach (β : ℝ) (k : ℤ) (x : Site N) (p : Label) (J : Law N) : Law N :=
  fun F => couple β x p J F - output β k x p * J F

lemma represented (β : ℝ) (k : ℤ) (N : Shape) :
    Represents β k (expectation β k) (fun _ : Field N => 1) :=
  ⟨continuous_const,fun _ _ => by simp only [one_mul]⟩

lemma mark_next (w : Regular N) (x : Site N) (p : Label)
    (r : Represents β k J D) :
    Represents β k (attach β k x p J)
      (fun U => D U * (localXJ β x p U - output β k x p)) := by
  refine ⟨r.1.mul ((localXJ_cont _ _ _).sub continuous_const),?_⟩
  intro F f
  rw [attach,couple_mark w x p r f,r.2 F f,← expect_factor]
  have a : Continuous (fun U => D U * F U * localXJ β x p U) :=
    (r.1.mul f).mul (localXJ_cont _ _ _)
  have b : Continuous (fun U => output β k x p * (D U * F U)) :=
    continuous_const.mul (r.1.mul f)
  refine (lin_sub β k a b).trans ?_
  apply congrArg (expectation β k)
  funext U
  ring

end


/-! ## Iterate -/
section
def series (β : ℝ) (k : ℤ) (sites : Fin n → Site N) (p : Fin n → Label) :
    List (Fin n) → Law N
  | [] => expectation β k
  | j::js => attach β k (sites j) (p j) (series β k sites p js)

theorem series_law (w : Regular N) (β : ℝ) (k : ℤ) (sites : Fin n → Site N)
    (p : Fin n → Label) (l : List (Fin n)) :
    Represents β k (series β k sites p l)
      (fun U => (l.map fun j => localXJ β (sites j) (p j) U - output β k (sites j) (p j)).prod) := by
  induction l with
  | nil => simpa only [series,List.map_nil,List.prod_nil] using represented β k N
  | cons j l ih =>
    simp only [series,List.map_cons,List.prod_cons]
    simpa only [mul_comm] using mark_next w (sites j) (p j) ih

lemma series_test (w : Regular N) (β : ℝ) (k : ℤ) (sites : Fin n → Site N)
    (p : Fin n → Label) (f : Continuous F) :
    series β k sites p univ.toList F =
      expectation β k (fun U => fluct β k sites p (fun _ => true) U * F U) := by
  rw [(series_law w β k sites p univ.toList).2 F f]
  simp only [prod_map_toList,fluct,own,onGrid,readAt,if_true,output_eq w]
  rfl

def responses (k : ℤ) (p : Fin n → Label) (o : Observation 1 n) :=
  series (beta 1 o.grid.a) k o.node p univ.toList (fun _ => 1) / (o.grid.a:ℂ)^(3*n)

lemma responses_eq (k : ℤ) (p : Fin n → Label) (o : Observation 1 n)
    (w : Regular o.grid.sides) :
    responses k p o = trial k p (fun _ => true) o := by
  simp only [responses,trial,series_test w _ _ _ _ continuous_const,mul_one]

end


/-! ## Target -/
section
theorem compare (k : ℤ) {X : Samples n} (h : X.1 ∈ sizes) (r : 0 < n)
    (p : Fin n → Label) :
    Tendsto (fun o => responses k p o - localRead k p o) (approach fieldNode X) (𝓝 0) := by
  refine (negligible k h r p (fun _ => true)).congr' ?_
  filter_upwards [(grid_tends X).eventually (wide_eventually h)] with o w
  rw [responses_eq k p o (wide_regular w)]

theorem same_limit (k : ℤ) {X : Samples n} (h : X.1 ∈ sizes) (r : 0 < n)
    (p : Fin n → Label) (z : ℂ) :
    Tendsto (responses k p) (approach fieldNode X) (𝓝 z) ↔
      Tendsto (localRead k p) (approach fieldNode X) (𝓝 z) := by
  have t := compare k h r p
  constructor
  · intro f
    simpa only [sub_zero,sub_sub_cancel] using f.sub t
  intro f
  simpa only [zero_add,sub_add_cancel] using t.add f

def ContactTarget (k : ℤ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p : Fin n → Label, Settles (responses k p)

theorem contact_criterion {g R : ℝ} (k : ℤ) (a : 0 < g) (b : 0 < R) :
    FixedTorusLimit g k R ↔ ContactTarget k.natAbs := by
  rw [YMCS.Marked.Orbit.centered_criterion k a b]
  unfold SeparatedProducts ContactTarget Settles
  refine forall_congr' fun n => forall_congr' fun r =>
    forall_congr' fun p => forall_congr' fun X =>
    forall_congr' fun h => exists_congr fun z => ?_
  exact (same_limit _ h.1 (by omega) p z).symm

end


/-! ## Poly -/
section
open Polynomial
variable {f g : ℝ → ℂ}
/-- A complex polynomial on the real parameter, with a fixed degree budget. -/
def Poly (n : ℕ) (f : ℝ → ℂ) :=
  ∃ p : Polynomial ℂ, p.natDegree ≤ n ∧ ∀ t : ℝ, p.eval (t:ℂ) = f t

lemma Poly.equiv (a : Poly n f) (h : ∀ t, f t = g t) : Poly n g := funext h ▸ a
lemma Poly.weaken (a : Poly n f) (h : n ≤ m) : Poly m f := by
  obtain ⟨p,w,e⟩ := a
  exact ⟨p,w.trans h,e⟩
lemma poly_const (z : ℂ) (n : ℕ) : Poly n (fun _ => z) :=
  ⟨C z,by simp,by simp⟩
lemma poly_t : Poly 1 (fun t => ↑t) := ⟨X,by simp,by simp⟩
lemma Poly.add (a : Poly n f) (b : Poly n g) : Poly n (fun t => f t + g t) := by
  obtain ⟨p,l,h⟩ := a
  obtain ⟨q,k,w⟩ := b
  exact ⟨p+q,(natDegree_add_le ..).trans (max_le l k),by simp [h,w]⟩
lemma Poly.sub (a : Poly n f) (b : Poly n g) : Poly n (fun t => f t - g t) := by
  obtain ⟨p,l,h⟩ := a
  obtain ⟨q,k,w⟩ := b
  exact ⟨p-q,(natDegree_sub_le ..).trans (max_le l k),by simp [h,w]⟩
lemma Poly.mul (a : Poly n f) (b : Poly m g) : Poly (n+m) (fun t => f t * g t) := by
  obtain ⟨p,l,h⟩ := a
  obtain ⟨q,k,w⟩ := b
  exact ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add l k),by simp [h,w]⟩
lemma Poly.scale (a : Poly n f) (z : ℂ) : Poly n (fun t => z * f t) := by
  simpa only [zero_add] using (poly_const z 0).mul a

lemma Poly.starred (a : Poly n f) : Poly n (fun t => star (f t)) := by
  obtain ⟨p,l,h⟩ := a
  refine ⟨p.map (starRingEnd ℂ),natDegree_map_le.trans l,fun t => ?_⟩
  have a := eval_map_apply (p:=p) (starRingEnd ℂ) (t:ℂ)
  rw [h,show (starRingEnd ℂ) (t:ℂ) = (t:ℂ) from Complex.conj_ofReal t] at a
  exact a

lemma Poly.pow (a : Poly n f) (d : ℕ) : Poly (d*n) (fun t => f t ^ d) := by
  obtain ⟨p,l,h⟩ := a
  exact ⟨p^d,natDegree_pow_le.trans (Nat.mul_le_mul_left d l),by simp [h]⟩

variable {ι : Type} {v : ι → ℝ → ℂ}
lemma poly_sum (S : Finset ι) (h : ∀ j, Poly n (v j)) :
    Poly n (fun t => ∑ j ∈ S, v j t) := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact poly_const _ _
  | @insert i S e ih => simp only [sum_insert e]; exact (h i).add ih

lemma poly_prod (S : Finset ι) (r : ι → ℕ) (h : ∀ j, Poly (r j) (v j)) :
    Poly (∑ j ∈ S, r j) (fun t => ∏ j ∈ S, v j t) := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty,prod_empty]; exact poly_const _ _
  | @insert i S e ih => simp only [prod_insert e,sum_insert e]; exact (h i).mul ih

end


/-! ## Entries -/
section
open Torus.Vacuum.Forest
def barrier (x : Site N) (i : Axis) (U : Field N) (t : ℝ) : ℂ :=
  ↑(denom (q x i U) t)

lemma poly_barrier (x : Site N) (i : Axis) (U : Field N) :
    Poly 2 (barrier x i U) := by
  refine ((poly_const 4 2).add ((poly_t.pow 2).scale (q x i U))).equiv ?_
  intro t
  simp only [barrier,denom,Complex.ofReal_add,Complex.ofReal_ofNat,Complex.ofReal_mul,
    Complex.ofReal_pow]

lemma poly_color (x : Site N) (i : Axis) (U : Field N) (e : Site N × Axis) (l l' : Color) :
    Poly 2 (fun t => barrier x i U t * (change x i t U e).val l l') := by
  by_cases z : e = (x,i)
  · subst e
    let M := (U (x,i)).val
    let D := A x i U * M
    refine (((poly_const 4 2).sub ((poly_t.pow 2).scale (q x i U))).scale (M l l') |>.add
      ((poly_t.weaken (by decide : 1 ≤ 2)).scale (4 * D l l'))).equiv ?_
    intro t
    have v : (↑(denom (q x i U) t) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pos_den (q_nonneg _ _ _) _).ne'
    simp only [M,D,barrier,change,hit_self,Submonoid.coe_mul,turn,pair,add_mul,
      Matrix.smul_mul,one_mul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      c,b,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_pow,
      Complex.ofReal_mul,Complex.ofReal_ofNat]
    field_simp
  · simp only [change,hit_off z]
    exact (poly_barrier x i U).mul (poly_const _ 0)

lemma poly_hop_shift (x : Site N) (i : Axis) (U : Field N) (j : Axis) (a b : State N) :
    Poly 2 (fun t => barrier x i U t * Torus.shift (change x i t U) j a.1 b.1 a.2.1 b.2.1) := by
  by_cases z : step a.1 j = b.1
  · simp only [Torus.shift,if_pos z,mul_left_comm (barrier x i U _) (seam _ _)]
    exact (poly_color ..).scale _
  · simp only [Torus.shift,if_neg z,mul_zero]
    exact poly_const _ _

end


/-! ## Rows -/
section
open Torus.Vacuum.Forest

lemma poly_hop (x : Site N) (i : Axis) (U : Field N) (j : Axis) (a b : State N) :
    Poly 2 (fun t => barrier x i U t * Torus.hop (change x i t U) j a b) := by
  have v (t : ℝ) : star (barrier x i U t) = barrier x i U t := Complex.conj_ofReal _
  refine (((poly_hop_shift x i U j a b).scale ((1-gamma j) a.2.2 b.2.2/2)).add
    ((poly_hop_shift x i U j b a).starred.scale ((1+gamma j) a.2.2 b.2.2/2))).equiv ?_
  intro t
  rw [Torus.hop,star_mul,v]
  ring

lemma poly_dirac (x : Site N) (i : Axis) (U : Field N) (a b : State N) :
    Poly 2 (fun t => barrier x i U t * dirac (change x i t U) a b) := by
  simp only [dirac,Matrix.of_apply,mul_sub,Finset.mul_sum]
  exact ((poly_barrier x i U).mul (poly_const _ 0)).sub
    (poly_sum (v:=fun j t => barrier x i U t * Torus.hop (change x i t U) j a b) univ
      (fun j => poly_hop x i U j a b))

lemma hop_fixed {a : State N} (h : a.1 ≠ x) (z : a.1 ≠ step x i) (U : Field N) (t : ℝ)
    (j : Axis) (b : State N) :
    Torus.hop (change x i t U) j a b = Torus.hop U j a b := by
  have u : (a.1,j) ≠ (x,i) := by simp [h]
  unfold Torus.hop Torus.shift change
  rw [hit_off u]
  by_cases e : (b.1,j) = (x,i)
  · obtain ⟨l,r⟩ := Prod.mk.inj e
    have v : step b.1 j ≠ a.1 := by rw [l,r]; exact Ne.symm z
    simp only [if_neg v]
  rw [hit_off e]

end


/-! ## Budget -/
section
def charge (x : Site N) (i : Axis) (a : State N) : ℕ :=
  (if a.1=x then 1 else 0) + (if a.1=step x i then 1 else 0)

lemma eight (x : Site N) (i : Axis) : ∑ a : State N, charge x i a = 8 := by
  rw [Fintype.sum_prod_type,sum_comm]
  simp [charge,sum_add_distrib,Torus.Color,Torus.Spin]

lemma row_poly (w : Regular N) (x : Site N) (i : Axis) (U : Field N) (a b : State N) :
    Poly (2 * charge x i a)
      (fun t => barrier x i U t ^ charge x i a * dirac (change x i t U) a b) := by
  by_cases h : a.1 = x
  · simp only [charge,h,if_true,if_neg (not_step w x i).symm,add_zero,mul_one,pow_one]
    exact poly_dirac ..
  by_cases v : a.1 = step x i
  · simp only [charge,if_neg h,if_pos v,zero_add,mul_one,pow_one]
    exact poly_dirac ..
  simp only [charge,if_neg h,if_neg v,add_zero,mul_zero,pow_zero,one_mul,
    dirac,Matrix.of_apply,hop_fixed h v]
  exact poly_const _ _

lemma perm_poly (w : Regular N) (x : Site N) (i : Axis) (U : Field N)
    (σ : Equiv.Perm (State N)) :
    Poly 16 (fun t => barrier x i U t ^ 8 * ∏ a, dirac (change x i t U) (σ a) a) := by
  have h : ∑ a, charge x i (σ a) = 8 := (Equiv.sum_comp σ (charge x i)).trans (eight x i)
  have v := poly_prod (v:=fun a t => barrier x i U t ^ charge x i (σ a) *
    dirac (change x i t U) (σ a) a) univ (fun a => 2*charge x i (σ a))
      (fun a => row_poly w x i U (σ a) a)
  simp only [← mul_sum,h,prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at v
  exact v

end


/-! ## Degree -/
section
lemma det_band (w : Regular N) (x : Site N) (i : Axis) (U : Field N) :
    Poly 16 (fun t => barrier x i U t ^ 8 * (dirac (change x i t U)).det) := by
  simp only [Matrix.det_apply',mul_sum,mul_left_comm (barrier x i U _ ^ 8) (Int.cast _)]
  apply poly_sum (v:=fun σ t => (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ) *
    (barrier x i U t ^ 8 * ∏ a, dirac (change x i t U) (σ a) a))
  exact fun σ => (perm_poly w x i U σ).scale _

def cover (x : Site N) (i : Axis) (U : Field N) (t : ℝ) := barrier x i U t / 4

def payload (k : ℤ) (x : Site N) (i : Axis) (t : ℝ) (U : Field N) :=
  cover x i U t ^ (8 * k.natAbs) * determinant k (change x i t U)

/-- Eight affected rows, total degree at most sixteen per flavor. -/
theorem payload_degree (w : Regular N) (k : ℤ) (x : Site N) (i : Axis) (U : Field N) :
    Poly (16 * k.natAbs) (fun t => payload k x i t U) := by
  have l : Poly 16 (fun t => barrier x i U t ^ 8 *
      (if k < 0 then star (dirac (change x i t U)).det else (dirac (change x i t U)).det)) := by
    split_ifs
    · refine (det_band w x i U).starred.equiv ?_
      intro t
      rw [star_mul,star_pow,show star (barrier x i U t) = barrier x i U t from Complex.conj_ofReal _,mul_comm]
    exact det_band w x i U
  rw [Nat.mul_comm]
  refine ((l.pow k.natAbs).scale ((4:ℂ)⁻¹ ^ (8*k.natAbs))).equiv ?_
  intro t
  simp only [payload,cover,determinant,div_eq_mul_inv,mul_pow,pow_mul]
  ring

end


/-! ## Lagrange -/
section
open Polynomial
variable {z : Fin (n+1) → ℝ}

def li (z : Fin (n+1) → ℝ) (j : Fin (n+1)) :=
  Lagrange.basis univ (fun r => (z r:ℂ)) j

def fee (z : Fin (n+1) → ℝ) (j : Fin (n+1)) := (li z j).derivative.eval 0

lemma sample_poly {f : ℝ → ℂ} (h : Poly n f) (e : Function.Injective z) (t : ℝ) :
    f t = ∑ j, f (z j) * (li z j).eval (t:ℂ) := by
  obtain ⟨p,l,v⟩ := h
  have hz : Set.InjOn (fun j => (z j:ℂ)) (univ : Finset (Fin (n+1))) :=
    (Complex.ofReal_injective.comp e).injOn
  have w : p.degree < ↑(univ : Finset (Fin (n+1))).card := by
    refine degree_le_natDegree.trans_lt ?_
    simp only [card_univ,Fintype.card_fin,Nat.cast_lt]
    omega
  have a := congrArg (eval (t:ℂ)) (Lagrange.eq_interpolate hz w)
  simpa only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,v,li] using a

lemma sample_rate (z : Fin (n+1) → ℝ) (v : Fin (n+1) → ℂ) :
    HasDerivAt (fun t : ℝ => ∑ j, v j * (li z j).eval (t:ℂ))
      (∑ j, v j * fee z j) 0 := by
  refine HasDerivAt.fun_sum (A:=fun j (t : ℝ) => v j * (li z j).eval (t:ℂ)) ?_
  intro j _
  have a := ((li z j).hasDerivAt ((0:ℝ):ℂ)).comp_ofReal.const_mul (v j)
  simpa only [Complex.ofReal_zero,fee] using a

end


/-! ## Samples -/
section
/-- The denominator-cleared response. It only contains ordinary, real SU(2) links. -/
def amplitude (β : ℝ) (k : ℤ) (x : Site N) (i : Axis) (m : ℕ)
    (F : Field N → ℂ) (t : ℝ) :=
  (∫ U, (gauge β U:ℂ) * F U * (cover x i U t ^ m * determinant k (change x i t U))
    ∂prior N) / Z N β k

def count (k : ℤ) := 16 * k.natAbs
def probeAt (β : ℝ) (k : ℤ) (x : Site N) (i : Axis) :=
  amplitude β k x i (8*k.natAbs)

lemma amp_cont (β : ℝ) (k : ℤ) (x : Site N) (i : Axis) (m : ℕ) (f : Continuous F) (t : ℝ) :
    Continuous (fun U => (gauge β U:ℂ) * F U *
      (cover x i U t ^ m * determinant k (change x i t U))) := by
  have a : Continuous (fun U => cover x i U t) := by
    have v := q_cont x i
    unfold cover barrier denom
    fun_prop
  exact ((Complex.continuous_ofReal.comp (gauge_continuous β)).mul f).mul
    ((a.pow m).mul ((determinant_continuous k).comp (change_cont x i t)))

theorem interpolation (w : Regular N) (β : ℝ) (k : ℤ) (x : Site N) (i : Axis)
    (f : Continuous F) {z : Fin (count k + 1) → ℝ} (e : Function.Injective z) (t : ℝ) :
    probeAt β k x i F t = ∑ j, probeAt β k x i F (z j) * (li z j).eval (t:ℂ) := by
  let B (s : ℝ) (U : Field N) := (gauge β U:ℂ) * F U * payload k x i s U
  have p : B t = fun U => ∑ j, B (z j) U * (li z j).eval (t:ℂ) := by
    funext U
    exact sample_poly ((payload_degree w k x i U).scale ((gauge β U:ℂ) * F U)) e t
  have a (j) (_ : j ∈ univ) : Integrable
      (fun U => B (z j) U * (li z j).eval (t:ℂ)) (prior N) :=
    ((amp_cont β k x i (8*k.natAbs) f (z j)).mul continuous_const).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  change (∫ U, B t U ∂prior N) / Z N β k = _
  rw [p,integral_finsetSum _ a,Finset.sum_div]
  apply sum_congr rfl
  intro j _
  rw [integral_mul_const,← div_mul_eq_mul_div]
  rfl

end


/-! ## Slope -/
section
def withQ (x : Site N) (i : Axis) (F : Field N → ℂ) (U : Field N) :=
  (q x i U:ℂ) * F U

lemma withQ_cont (x : Site N) (i : Axis) (f : Continuous F) :
    Continuous (withQ x i F) :=
  (Complex.continuous_ofReal.comp (q_cont x i)).mul f

lemma amplitude_succ (β : ℝ) (k : ℤ) (x : Site N) (i : Axis) (m : ℕ)
    (f : Continuous F) (t : ℝ) :
    amplitude β k x i (m+1) F t = amplitude β k x i m F t +
      ((t:ℂ)^2 / 4) * amplitude β k x i m (withQ x i F) t := by
  let l (F : Field N → ℂ) (U : Field N) := (gauge β U:ℂ) * F U *
    (cover x i U t ^ m * determinant k (change x i t U))
  have a : Integrable (l F) (prior N) :=
    (amp_cont β k x i m f t).integrable_of_hasCompactSupport (.of_compactSpace _)
  have b : Integrable (l (withQ x i F)) (prior N) :=
    (amp_cont β k x i m (withQ_cont x i f) t).integrable_of_hasCompactSupport (.of_compactSpace _)
  change _ = (∫ U, l F U ∂prior N) / Z N β k +
    ((t:ℂ)^2/4) * ((∫ U, l (withQ x i F) U ∂prior N) / Z N β k)
  rw [← mul_div_assoc,← add_div,← integral_const_mul,← integral_add a (b.const_mul _)]
  unfold amplitude
  congr 1
  apply integral_congr_ae
  filter_upwards with U
  have e : cover x i U t = 1 + (t:ℂ)^2 / 4 * q x i U := by
    simp only [cover,barrier,denom,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_ofNat,Complex.ofReal_pow]
    ring
  simp only [l,withQ,pow_succ,e]
  ring

end


/-! ## Finite -/
section
theorem amplitude_rate (w : Regular N) (β : ℝ) (k : ℤ) (m : ℕ)
    (h : Continuous F) (o : Away x i F) :
    HasDerivAt (amplitude β k x i m F)
      (expectation β k (fun U => F U * H β x i U)) 0 := by
  induction m generalizing F with
  | zero =>
    unfold amplitude
    simpa only [source,pow_zero,one_mul] using ward w β k h o
  | succ m ih =>
    have v : Away x i (withQ x i F) := by
      intro g U
      simp only [withQ,q,funext (hit_blade x x i g U),o g U]
    have j := ih (withQ_cont x i h) v
    have d : HasDerivAt (fun t : ℝ => (t:ℂ)^2 / 4) 0 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).ofReal_comp.pow 2).div_const (4:ℂ))
    rw [show amplitude β k x i (m+1) F = _ from funext (amplitude_succ β k x i m h)]
    simpa only [Complex.ofReal_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,zero_div,zero_mul,add_zero] using (ih h o).fun_add (d.fun_mul j)

/-- An exact finite source stencil for the actual one-current response.
The real shifts can be chosen independently of the cutoff or the volume. -/
def finite (β : ℝ) (k : ℤ) (x : Site N) (i : Axis)
    (z : Fin (count k + 1) → ℝ) (F : Field N → ℂ) :=
  ∑ j, probeAt β k x i F (z j) * fee z j

theorem finite_ward (w : Regular N) (β : ℝ) (k : ℤ)
    (h : Continuous F) (o : Away x i F)
    {z : Fin (count k + 1) → ℝ} (e : Function.Injective z) :
    finite β k x i z F = expectation β k (fun U => F U * H β x i U) := by
  have v := sample_rate z (fun j => probeAt β k x i F (z j))
  have g : HasDerivAt (probeAt β k x i F) (finite β k x i z F) 0 := by
    rw [funext (interpolation w β k x i h e)]
    exact v
  exact g.unique (amplitude_rate w β k _ h o)

end


/-! ## Tail -/
section
variable {B C T : ℝ} {P D : Field N → ℂ}

def ramp (C : ℝ) (d j : ℕ) := C * Real.exp (falloff (2*d) * (j+1))

structure Growth (β : ℝ) (d : ℕ) (C : ℝ) (P D : Field N → ℂ) : Prop where
  warm : HeatFactor P
  pos : 0 < C
  meas : Measurable D
  near : ∀ U V, (∀ x : Site N, ∀ i : Axis, (∀ l : Axis, (x l).val < 7) →
    U (x,i) = V (x,i)) → D U = D V
  exp : ∀ U, ‖D U‖ ≤ C * Real.exp (falloff (2*d) * (β * ‖P U‖))

def slice (β : ℝ) (d : ℕ) (C : ℝ) (P D : Field N → ℂ) (j : ℕ) (U : Field N) :=
  if binNo β P U = j then D U / (ramp C d j:ℂ) else 0

lemma ramp_pos (c : 0 < C) (d j : ℕ) : 0 < ramp C d j := by
  unfold ramp
  positivity

lemma Growth.bounded (h : Growth β d C P D) (j : ℕ) :
    Box 7 (slice β d C P D j) := by
  refine ⟨?_,?_,?_⟩
  · have z : Measurable (binNo β P) := (measurable_const.mul h.warm.1.meas.norm).nat_floor
    exact Measurable.ite (measurableSet_eq_fun z measurable_const) (h.meas.div_const _)
      measurable_const
  · intro U
    rw [slice]
    split
    · next e =>
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (ramp_pos h.pos d j).le,
        div_le_one (ramp_pos h.pos _ _),ramp,← e]
      exact (h.exp U).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le
          (by unfold falloff; positivity))) h.pos.le)
    simp
  · intro U V e
    rw [slice,slice,binNo,binNo,h.near U V e,h.warm.1.localize U V e]

lemma Growth.spent (h : Growth β d C P D) (a : 0 < β) (j : ℕ) :
    Rare 6 (binLevel β j) (slice β d C P D j) := by
  intro U e
  have q : binNo β P U = j := by
    by_contra r
    exact e (if_neg r)
  rw [binLevel,div_le_iff₀ (by positivity),← q]
  refine (Nat.floor_le (mul_nonneg a.le (norm_nonneg (P U)))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (h.warm.2 U) a.le]

lemma Growth.expand (h : Growth β d C P D) (a : 0 < β) (U : Field N) :
    D U = ∑ j ∈ range (⌊β⌋₊+1), (ramp C d j:ℂ) * slice β d C P D j U := by
  have v : binNo β P U ∈ range (⌊β⌋₊+1) := mem_range.mpr (Nat.lt_succ_of_le
    (Nat.floor_mono (mul_le_of_le_one_right a.le (h.warm.1.small U))))
  rw [sum_eq_single_of_mem _ v]
  · rw [slice,if_pos rfl,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (ramp_pos h.pos d _).ne')]
  intro j _ y
  rw [slice,if_neg (Ne.symm y),mul_zero]

end


/-! ## Tariff -/
section
variable {B C T : ℝ} {P D : Field N → ℂ}

def tariff (d : ℕ) (C : ℝ) := C * Real.exp (falloff (2*d)) * heatFee (2*d)

lemma discount (a : 0 < β) (r : 0 < d) (c : 0 < C) (j : ℕ) (B t : ℝ) :
    ramp C d j * jointPrice d B β (binLevel β j + t) ≤
      binCost (2*d) j * (C * Real.exp (falloff (2*d)) * jointPrice d B β t) := by
  have l : falloff (2*d) * (j+1) + ((d:ℝ)*B - β*((binLevel β j + t)/d)/16) =
      -(falloff (2*d)) * j + (falloff (2*d) + ((d:ℝ)*B - β*(t/d)/16)) := by
    unfold falloff binLevel
    push_cast
    field_simp
    ring
  calc
    _ = Real.exp (-(falloff (2*d))*j) *
        (C * Real.exp (falloff (2*d)) * jointPrice d B β t) := by
      unfold ramp jointPrice
      rw [mul_mul_mul_comm C _ ((4:ℝ)^d),← Real.exp_add,l,Real.exp_add,Real.exp_add]
      ring
    _ ≤ _ := by
      unfold binCost jointPrice
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (by positivity) (by simp)) (by positivity)

lemma sum_discount (a : 0 < β) (r : 0 < d) (c : 0 < C) (m : ℕ) (B t : ℝ) :
    ∑ j ∈ range m, ramp C d j * jointPrice d B β (binLevel β j + t) ≤
      tariff d C * jointPrice d B β t := by
  refine (sum_le_sum fun j _ => discount a r c j B t).trans ?_
  rw [← sum_mul,tariff]
  have p : 0 ≤ jointPrice d B β t := by unfold jointPrice; positivity
  exact (mul_le_mul_of_nonneg_right (bins_le (show 0 < 2*d by omega) m)
    (mul_nonneg (by positivity) p)).trans_eq (by ring)

end


/-! ## Bill -/
section
variable {B C T : ℝ} {P D : Field N → ℂ}

def Priced (β : ℝ) (k : ℤ) (d m : ℕ) (B T : ℝ) (F : Field N → ℂ) :=
  ∀ ⦃n : ℕ⦄ ⦃t : ℝ⦄ ⦃G : Field N → ℂ⦄, Charged n t G → m+n ≤ d →
    ‖expectation β k (fun U => F U * G U)‖ ≤ T * jointPrice d B β t

lemma Priced.value (p : Priced β k d m B T F) (e : m ≤ d) :
    ‖expectation β k F‖ ≤ T * baseBound d B := by
  simpa [jointPrice,baseBound] using p (word_empty N).charged e

def binTest (β : ℝ) (d : ℕ) (C : ℝ) (P D G : Field N → ℂ) (x : Site N) (j : ℕ) :=
  fun U => slice β d C P D j (slide (x-pivot N) U) * G U

lemma Growth.bin (h : Growth β d C P D) (a : 0 < β) (g : Charged n t G) (x : Site N)
    (j : ℕ) : Charged (n+1) (binLevel β j + t) (binTest β d C P D G x j) :=
  g.insert x (h.bounded j) (by unfold binLevel; positivity) (h.spent a j)

lemma Growth.sum (h : Growth β d C P D) (a : 0 < β) (k : ℤ)
    (f : Continuous F) (g : Charged n t G) (x : Site N) :
    expectation β k (fun U => D (slide (x-pivot N) U) * F U * G U) =
      ∑ j ∈ range (⌊β⌋₊+1), (ramp C d j:ℂ) *
        expectation β k (fun U => F U * binTest β d C P D G x j U) := by
  let H (j : ℕ) (U : Field N) := density β k U * (F U * binTest β d C P D G x j U)
  have e (j : ℕ) : Integrable (H j) (prior N) := by
    have w := (h.bin a g x j).word
    have u : Integrable (fun U => density β k U * F U) (prior N) :=
      ((density_continuous β k).mul f).integrable_of_hasCompactSupport (.of_compactSpace _)
    refine u.norm.mono' (((density_continuous β k).measurable.mul
      (f.measurable.mul w.meas)).aestronglyMeasurable) ?_
    filter_upwards with U
    simp only [H,← mul_assoc,norm_mul]
    exact mul_le_of_le_one_right (by positivity) (w.small _)
  have y (U : Field N) : density β k U * (D (slide (x-pivot N) U) * F U * G U) =
      ∑ j ∈ range (⌊β⌋₊+1), (ramp C d j:ℂ) * H j U := by
    rw [h.expand a,Finset.sum_mul,Finset.sum_mul,Finset.mul_sum]
    exact sum_congr rfl fun j _ => by unfold H binTest; ring
  simp only [expectation,y]
  rw [integral_finsetSum _ fun j _ => (e j).const_mul _,Finset.sum_div]
  exact sum_congr rfl fun j _ => by rw [integral_const_mul,mul_div_assoc]

end


/-! ## Economy -/
section
variable {B C T : ℝ} {P D : Field N → ℂ}

lemma Priced.grow (p : Priced β k d m B T F) (f : Continuous F) (y : 0 ≤ T)
    (h : Growth β d C P D) (a : 0 < β) (r : 0 < d) (x : Site N) :
    Priced β k d (m+1) B (tariff d C * T)
      (fun U => D (slide (x-pivot N) U) * F U) := by
  intro n t G g u
  rw [h.sum a k f g x]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range (⌊β⌋₊+1), T * (ramp C d j * jointPrice d B β (binLevel β j+t)) := by
      apply sum_le_sum
      intro j _
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (ramp_pos h.pos d j).le]
      exact (mul_le_mul_of_nonneg_left (p (h.bin a g x j) (by omega))
        (ramp_pos h.pos d j).le).trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (sum_discount a r h.pos _ B t) y).trans_eq (by ring)

lemma Priced.raw (w : Wide N) (p₀ : Products β k N d B) (a : 0 < β) (h : 0 < d)
    (x : Fin n → Site N) (p : Fin n → Probe) :
    Priced β k d n B (16^n * heatFee d ^ n) (fun U => ∏ j, raw β (x j) (p j) U) := by
  intro l t G g y
  have e := mixed w x p univ
  rw [card_univ,Fintype.card_fin] at e
  have u : ‖∏ i, (coeff (p i):ℂ)‖ ≤ (16:ℝ)^n := by
    rw [norm_prod,show (16:ℝ)^n = ∏ _ : Fin n, (16:ℝ) by simp]
    apply prod_le_prod (fun _ _ => norm_nonneg _)
    intro j _
    cases p j <;> norm_num [coeff]
  simp only [XJ.raw,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_assoc]
  rw [expect_factor,expect_factor,norm_mul,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg a.le]
  refine mul_le_mul u ?_ (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_left (e.price p₀ a h g y) (pow_nonneg a.le _)).trans_eq ?_
  rw [← mul_assoc,← mul_pow,mul_div_cancel₀ _ a.ne']

end


/-! ## Guard -/
section
def guardAt (x : Site N) (i : Axis) (U : Field N) : ℂ :=
  ↑(max ‖mark x i U‖ (q x i U))

lemma guard_size (x : Site N) (i : Axis) (U : Field N) :
    ‖guardAt x i U‖ = max (|force x i U| / 16) (q x i U) := by
  rw [guardAt, Complex.norm_real,Real.norm_of_nonneg
    (le_max_of_le_right (q_nonneg _ _ _))]
  simp [mark,Real.norm_eq_abs]

lemma guard_heat (w : Wide N) (i : Axis) : HeatFactor (guardAt (pivot N) i) := by
  have m := mark_heat w i
  have h := clover_factor w ⟨(i,i),le_rfl⟩
  have v : palm N 1 ⟨(i,i),le_rfl⟩ = fun U => (q (pivot N) i U:ℂ) := by
    funext U
    rw [palm,q_y,Complex.ofReal_one,one_mul]
  rw [v] at h
  have d (U : Field N) : ‖guardAt (pivot N) i U‖ =
      max ‖mark (pivot N) i U‖ ‖(q (pivot N) i U:ℂ)‖ := by
    rw [guardAt,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg (le_max_of_le_right (q_nonneg _ _ _)),
      Real.norm_of_nonneg (q_nonneg _ _ _)]
  refine ⟨⟨?_,fun U => (d U).le.trans (max_le (m.1.small U) (h.1.small U)),?_⟩,
    fun U => (d U).le.trans (max_le (m.2 U) (h.2 U))⟩
  · exact Complex.continuous_ofReal.measurable.comp
      (m.1.meas.norm.max (q_cont _ _).measurable)
  · intro U V e
    rw [guardAt,guardAt,m.1.localize _ _ e,
      Complex.ofReal_injective (h.1.localize _ _ e)]

lemma scalar_size (x : Site N) (i : Axis) (U : Field N) : |scalar x i U| ≤ 4 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun z _ => half_bounds (fan U x i z))).trans_eq ?_)
  norm_num [Corners]

end


/-! ## Exponent -/
section
variable {f v y J : ℝ}

lemma exponent_le (a : 0 < β) (h : 0 ≤ v) (l : v ≤ J) (u : |f| ≤ 16*J)
    (w : |y| ≤ 4) (r : |t| ≤ 1) :
    exponent β v f y t ≤ 18*|t| * (β*J) := by
  have p : 0 ≤ J := h.trans l
  have d : 4 ≤ denom v t := le_add_of_nonneg_right (mul_nonneg h (sq_nonneg _))
  have k : t^2 ≤ |t| := by
    rw [← sq_abs,sq]
    exact mul_le_of_le_one_left (abs_nonneg _) r
  rw [exponent,div_le_iff₀ (pos_den h t)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left d (by positivity))
  have g : t * f ≤ |t| * (16*J) :=
    (le_abs_self _).trans ((abs_mul ..).le.trans (mul_le_mul_of_nonneg_left u (abs_nonneg _)))
  have b : t^2*v*(-y) ≤ |t| *J*4 :=
    (le_abs_self _).trans (by
      rw [abs_mul,abs_neg,abs_of_nonneg (mul_nonneg (sq_nonneg _) h)]
      exact mul_le_mul (mul_le_mul k l h (abs_nonneg _)) w (abs_nonneg _) (by positivity))
  calc
    _ ≤ β * (4 * (|t| * (16*J)) + 2 * (|t| *J*4)) :=
      mul_le_mul_of_nonneg_left (by linarith only [g,b]) a.le
    _ = _ := by ring

def capShift (d : ℕ) := min 1 (falloff (2*d) / 18)
lemma capShift_pos (r : 0 < d) : 0 < capShift d := by
  unfold capShift falloff
  positivity

lemma exponent_bound (a : 0 < β) (x : Site N) (i : Axis) (U : Field N)
    (r : |t| ≤ capShift d) :
    exponent β (q x i U) (force x i U) (scalar x i U) t ≤
    falloff (2*d) * (β * ‖guardAt x i U‖) := by
  refine (exponent_le (J:=‖guardAt x i U‖) a (q_nonneg _ _ _) ?_ ?_
    (scalar_size ..) (le_min_iff.mp r).1).trans ?_
  · rw [guard_size]
    exact le_max_right _ _
  · rw [guard_size,mul_comm,← div_le_iff₀ (by norm_num : (0:ℝ)<16)]
    exact le_max_left _ _
  · exact mul_le_mul_of_nonneg_right (by linarith only [(le_min_iff.mp r).2]) (by positivity)

end


/-! ## Insertion -/
section
def modulate (β : ℝ) (k : ℤ) (x : Site N) (i : Axis) (t : ℝ) (U : Field N) : ℂ :=
  cover x i U t ^ (8*k.natAbs) * (stepExp β x i t U:ℂ)

lemma modulate_cont (β : ℝ) (k : ℤ) (x : Site N) (i : Axis) (t : ℝ) :
    Continuous (modulate β k x i t) := by
  have h : Continuous (fun U => cover x i U t) := by
    have v := q_cont x i
    unfold cover barrier denom
    fun_prop
  exact (h.pow _).mul (Complex.continuous_ofReal.comp
    ((stepExp_cont β x i).comp (f:=fun U : Field N => (t,U))
      (continuous_const.prodMk continuous_id)))

lemma modulate_dep (e : ∀ j z, blades U x j z = blades V y j z)
    (β : ℝ) (k : ℤ) (i : Axis) (t : ℝ) :
    modulate β k x i t U = modulate β k y i t V := by
  have h := fan_lift (A:=fun _ : Unit => U) (B:=fun _ => V) (x:=x) (y:=y)
    (fun _ => e) () i
  simp only [modulate,cover,barrier,stepExp,scalar,q,funext (e _),h,force_dep e]

lemma cover_bound (x : Site N) (i : Axis) (U : Field N) (r : |t| ≤ 1) :
    ‖cover x i U t‖ ≤ 2 := by
  have b : q x i U ≤ 1 := by
    have e := Y_bound zero_le_one U x ⟨(i,i),le_rfl⟩
    rwa [q_y,Complex.ofReal_one,one_mul,Complex.norm_real,
      Real.norm_of_nonneg (q_nonneg ..)] at e
  have v := mul_le_one₀ b (sq_nonneg t) (show t^2 ≤ 1 by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) r)
  rw [cover,barrier,norm_div,Complex.norm_real,Real.norm_of_nonneg (pos_den (q_nonneg ..) _).le,
    Complex.norm_ofNat,denom]
  linarith

end


/-! ## Allow -/
section
lemma accept (w : Wide N) (a : 0 < β) (k : ℤ) (i : Axis) (r : |t| ≤ capShift d) :
    Growth β d (2^(8*k.natAbs)) (guardAt (pivot N) i)
      (modulate β k (pivot N) i t) := by
  refine ⟨guard_heat w i,by positivity,(modulate_cont ..).measurable,?_,?_⟩
  · intro U V e
    have h : Unpaired.inner (Chart.input U) = Unpaired.inner (Chart.input V) := by
      funext z
      refine e _ _ fun d => ?_
      change (((z.1.2 d).val : ZMod (N d).val)).val < 7
      rw [ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans_lt (z.1.2 d).isLt
    apply modulate_dep
    intro j z
    rw [tile_blade w U,tile_blade w V,h]
  · intro U
    rw [modulate,stepExp,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _)
        (cover_bound _ _ _ (le_min_iff.mp r).1) _)
      (Real.exp_le_exp.mpr (exponent_bound a _ _ _ r)) (Real.exp_pos _).le (by positivity)

lemma modulate_shift (β : ℝ) (k : ℤ) (x : Site N) (i : Axis) (t : ℝ) (U : Field N) :
    modulate β k (pivot N) i t (slide (x-pivot N) U) = modulate β k x i t U := by
  apply modulate_dep
  intro j z
  have v : addr (x-pivot N) (pivot N) = x := by
    change pivot N + (x-pivot N) = x
    abel
  simp only [blades,leaf,path_slide,face_slide,addr_back,v]

end


/-! ## Package -/
section
variable {B C T : ℝ} {P D : Field N → ℂ}

lemma Priced.shift (p : Priced β k d n B T F) (f : Continuous F) (y : 0 ≤ T)
    (w : Wide N) (a : 0 < β) (r : 0 < d)
    (x : Fin m → Site N) (i : Fin m → Axis) (z : Fin m → ℝ)
    (e : ∀ j, |z j| ≤ capShift d) (S : Finset (Fin m)) :
    Priced β k d (n+S.card) B ((tariff d (2^(8*k.natAbs)))^S.card * T)
      (fun U => (∏ j ∈ S, modulate β k (x j) (i j) (z j) U) * F U) := by
  induction S using Finset.induction_on with
  | empty => simpa using p
  | @insert j S l ih =>
    have b : Continuous (fun U => (∏ j ∈ S, modulate β k (x j) (i j) (z j) U) * F U) :=
      (continuous_finsetProd _ fun _ _ => modulate_cont ..).mul f
    have u := zero_le_one.trans (heat_ge (2*d))
    have h := ih.grow b (by unfold tariff; positivity) (accept w a k (i j) (e j)) a r (x j)
    simp only [prod_insert l,card_insert_of_notMem l,pow_succ',← Nat.add_assoc,
      modulate_shift,mul_assoc] at h ⊢
    exact h

lemma raw_cont (β : ℝ) (x : Site N) (p : Probe) : Continuous (raw β x p) := by
  cases p with
  | inl l => rw [funext (raw_y β x l)]; exact Y_continuous ..
  | inr i => rw [funext (raw_h β x i)]; exact H_cont ..

def shifted (β : ℝ) (k : ℤ) (x : Fin m → Site N) (i : Fin m → Axis) (z : Fin m → ℝ)
    (y : Fin n → Site N) (p : Fin n → Probe) :=
  expectation β k (fun U => (∏ j, modulate β k (x j) (i j) (z j) U) *
    ∏ l, raw β (y l) (p l) U)

lemma shifted_bound (w : Wide N) (p₀ : Products β k N d B) (a : 0 < β)
    (r : 0 < d) (l : n+m ≤ d)
    (x : Fin m → Site N) (i : Fin m → Axis) (z : Fin m → ℝ)
    (e : ∀ j, |z j| ≤ capShift d) (y : Fin n → Site N) (p : Fin n → Probe) :
    ‖shifted β k x i z y p‖ ≤
      (tariff d (2^(8*k.natAbs)))^m * (16^n * heatFee d ^ n) * baseBound d B := by
  have c : Continuous (fun U => ∏ l, raw β (y l) (p l) U) :=
    continuous_finsetProd _ fun _ _ => raw_cont ..
  have u := zero_le_one.trans (heat_ge d)
  have h := (Priced.raw w p₀ a r y p).shift c (by positivity) w a r x i z e univ
  rw [card_univ,Fintype.card_fin] at h
  exact h.value l

end


/-! ## Measured -/
section
variable {B C T : ℝ} {P D : Field N → ℂ}

lemma shift_law (w : Regular N) (β : ℝ) (k : ℤ) (t : ℝ)
    (f : Continuous F) (o : Away x i F) :
    probeAt β k x i F t =
      expectation β k (fun U => modulate β k x i t U * F U) := by
  let A (U : Field N) := cover x i U t ^ (8*k.natAbs) * F U
  have l : Continuous (fun U => cover x i U t) := by
    have v := q_cont x i
    unfold cover barrier denom
    fun_prop
  have v : Away x i A := by
    intro g U
    simp only [A,cover,barrier,q,funext (hit_blade x x i g U),o g U]
  have c : Continuous A := (l.pow _).mul f
  rw [show probeAt β k x i F t = source β k x i A t / Z N β k from ?_,
    response w β k c v,expectation]
  · congr 1
    apply integral_congr_ae
    filter_upwards with U
    unfold A modulate
    ring
  unfold probeAt amplitude source
  congr 1
  apply integral_congr_ae
  filter_upwards with U
  unfold A
  ring

theorem uniform_shifts (k : ℤ) (l : L ∈ sizes) (m n : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ ∀ᶠ q : Mesh 1 in approach thermalNode L,
      ∀ (x : Fin m → Site q.sides) (i : Fin m → Axis) (z : Fin m → ℝ),
        (∀ j, |z j| ≤ δ) → ∀ (y : Fin n → Site q.sides) (p : Fin n → Probe),
        ‖shifted (beta 1 q.a) k x i z y p‖ ≤ C := by
  let d := n+m+1
  have h : 0 < d := Nat.succ_pos _
  obtain ⟨B,_,h₀⟩ := all_products k l h
  refine ⟨capShift d, (tariff d (2^(8*k.natAbs)))^m *
    (16^n * heatFee d ^ n) * baseBound d B,capShift_pos h,?_⟩
  filter_upwards [h₀,wide_eventually l] with q s w
  exact shifted_bound w s (beta_pos q) h (Nat.le_succ _)

end


/-! ## Far -/
section
open Torus.Vacuum.Forest (hit hit_off)
variable {sites : Fin n → Site N} {l p : Fin n}

def Clear (x : Site N) (i : Axis) (y : Site N) :=
  ∀ (g : SU) (U : Field N) (j : Axis) (z : Corners),
    blades (hit (x,i) g U) y j z = blades U y j z

lemma site_clear (w : Wide N) (h : Fits sites) (e : l ≠ p) (i : Axis) :
    Clear (sites l) i (sites p) := by
  intro g U j z
  let f := fun _ : Fin 1 => sites p
  have b (W : Field N) : blades W (sites p) j z =
      blades (model 0 (extractLinks f W)) 0 j z := by
    have r := align_leaf (tile_single w (sites p)) (extractLinks f W) W
      0 (j+1) (j+2) z.1 z.2
    rw [paste_extract] at r
    exact r
  have a : atlas sites (l,fun _ => 3) = sites l := by
    funext d
    simp [Shell.atlas,Shell.offset,centerOffset]
  have v : extractLinks f (hit (sites l,i) g U) = extractLinks f U := by
    funext u
    apply hit_off
    intro y
    have y' : atlas sites (p,u.1.2) = atlas sites (l,fun _ => 3) :=
      (congrArg Prod.fst y).trans a.symm
    exact e (congrArg Prod.fst (h y')).symm
  rw [b,b U,v]

lemma Clear.clover (h : Clear x i y) (β : ℝ) (p : Label) :
    Away x i (fun U => Y β U y p) := by
  intro g U
  simp only [component_eq,funext (h g U _)]

lemma Clear.motion (h : Clear x i y) (β : ℝ) (k : ℤ) (j : Axis) (t : ℝ) :
    Away x i (modulate β k y j t) :=
  fun g U => modulate_dep (h g U) _ _ _ _

lemma Clear.forceAway (h : Clear x i y) (β : ℝ) (j : Axis) : Away x i (H β y j) := by
  intro g U
  rw [H,H,force_dep (h g U)]

end


/-! ## Train -/
section
variable {sites : Fin m → Site N} {axes : Fin m → Axis} {times : Fin m → ℝ}
variable {l l' : Fin m} {js : List (Fin m)} {s₀ : Finset (Fin m)}


def rotate (x : Fin m → Site N) (i : Fin m → Axis) (z : Fin m → ℝ) :
    List (Fin m) → Field N → Field N
  | [] => id
  | j::js => fun U => rotate x i z js (change (x j) (i j) (z j) U)

def pre (k : ℤ) (x : Fin m → Site N) (i : Fin m → Axis) (z : Fin m → ℝ)
    (js : List (Fin m)) (U : Field N) :=
  (js.map fun j => cover (x j) (i j) U (z j) ^ (8 * k.natAbs)).prod

def post (β : ℝ) (k : ℤ) (x : Fin m → Site N) (i : Fin m → Axis) (z : Fin m → ℝ)
    (js : List (Fin m)) (U : Field N) :=
  (js.map fun j => modulate β k (x j) (i j) (z j) U).prod

lemma rotate_cont (x : Fin m → Site N) (i : Fin m → Axis) (z : Fin m → ℝ)
    (js : List (Fin m)) : Continuous (rotate x i z js) := by
  induction js with
  | nil => exact continuous_id
  | cons j js ih => exact ih.comp (change_cont ..)

lemma pre_cont (k : ℤ) (x : Fin m → Site N) (i : Fin m → Axis) (z : Fin m → ℝ)
    (js : List (Fin m)) : Continuous (pre k x i z js) := by
  induction js with
  | nil => exact continuous_const (y:=1)
  | cons j js ih =>
    have a : Continuous (fun U => cover (x j) (i j) U (z j)) := by
      have v := q_cont (x j) (i j)
      unfold cover barrier denom
      fun_prop
    exact (a.pow _).mul ih

lemma pre_fixed (w : Wide N) (h : Fits sites) (k : ℤ)
    (axes : Fin m → Axis) (times : Fin m → ℝ) (e : l ∉ js) (s : ℝ) (U : Field N) :
    pre k sites axes times (l::js) (change (sites l) (axes l) s U) =
      pre k sites axes times (l::js) U := by
  unfold pre
  refine congrArg List.prod (List.map_congr_left ?_)
  intro j hj
  have v : ∀ z, blades (change (sites l) (axes l) s U) (sites j) (axes j) z =
      blades U (sites j) (axes j) z := by
    rcases List.mem_cons.mp hj with rfl|h'
    · exact fun z => hit_blade _ _ _ _ _ z
    exact site_clear w h (show l ≠ j from fun a => e (a ▸ h')) _ _ _ _
  simp only [cover,barrier,q,funext v]

end


/-! ## Joint -/
section
variable {sites : Fin m → Site N} {axes : Fin m → Axis} {times : Fin m → ℝ}
variable {l l' : Fin m} {js : List (Fin m)} {s₀ : Finset (Fin m)}


def simultaneous (β : ℝ) (k : ℤ) (x : Fin m → Site N) (i : Fin m → Axis) (z : Fin m → ℝ)
    (js : List (Fin m)) (F : Field N → ℂ) :=
  (∫ U, (gauge β U:ℂ) * F U * pre k x i z js U *
    determinant k (rotate x i z js U) ∂prior N) / Z N β k

lemma peel (w : Wide N) (h : Fits sites) (β : ℝ) (k : ℤ)
    (axes : Fin m → Axis) (times : Fin m → ℝ) (e : l ∉ js)
    (f : Continuous F) (o : Away (sites l) (axes l) F) :
    simultaneous β k sites axes times (l::js) F =
      simultaneous β k sites axes times js
        (fun U => modulate β k (sites l) (axes l) (times l) U * F U) := by
  let D (U : Field N) := (gauge β U:ℂ) * F U * pre k sites axes times (l::js) U *
    determinant k (rotate sites axes times (l::js) U)
  have c : Continuous D := (((Complex.continuous_ofReal.comp (gauge_continuous β)).mul f).mul
    (pre_cont ..)).mul ((determinant_continuous k).comp (rotate_cont ..))
  unfold simultaneous
  refine congrArg (fun a : ℂ => a / Z N β k) ?_
  refine (haar_change (sites l) (axes l) (-(times l)) c).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with U
  have v : F (change (sites l) (axes l) (-(times l)) U) = F U := o ..
  have b := change_inv (sites l) (axes l) (-(times l)) U
  rw [neg_neg] at b
  dsimp only [D]
  rw [v,pre_fixed w h k axes times e,rotate]
  dsimp only
  rw [b,gauge_step (wide_regular w)]
  simp only [pre,List.map_cons,List.prod_cons,modulate,stepExp,Complex.ofReal_mul]
  ring

theorem joint_law (w : Wide N) (h : Fits sites) (β : ℝ) (k : ℤ)
    (axes : Fin m → Axis) (times : Fin m → ℝ) (e : js.Nodup)
    (f : Continuous F) (o : ∀ j ∈ js, Away (sites j) (axes j) F) :
    simultaneous β k sites axes times js F =
      expectation β k (fun U => post β k sites axes times js U * F U) := by
  induction js generalizing F with
  | nil =>
    unfold simultaneous expectation
    refine congrArg (fun a : ℂ => a / Z N β k) ?_
    apply integral_congr_ae
    filter_upwards with U
    simp only [density,pre,post,List.map_nil,List.prod_nil,rotate,id_eq]
    ring
  | cons j js ih =>
    have v := List.nodup_cons.mp e
    have a := (modulate_cont β k (sites j) (axes j) (times j)).mul f
    rw [peel w h β k axes times v.1 f (o j (by simp)),ih v.2 (F:=fun U =>
      modulate β k (sites j) (axes j) (times j) U * F U) a]
    · apply congrArg (expectation β k)
      funext U
      simp only [post,List.map_cons,List.prod_cons]
      ring
    · intro r hr g U
      have z : r ≠ j := by rintro rfl; exact v.1 hr
      dsimp only
      rw [(site_clear w h z (axes r)).motion β k (axes j) (times j) g U,
        o r (List.mem_cons_of_mem _ hr) g U]

end


/-! ## Sweep -/
section
variable {sites : Fin m → Site N} {axes : Fin m → Axis} {times : Fin m → ℝ}
variable {l l' : Fin m} {js : List (Fin m)} {s₀ : Finset (Fin m)}


def wave (β : ℝ) (k : ℤ) (x : Fin m → Site N) (i : Fin m → Axis) (z : Fin m → ℝ)
    (F : Field N → ℂ) :=
  expectation β k (fun U => (∏ j, modulate β k (x j) (i j) (z j) U) * F U)

lemma wave_eq (w : Wide N) (h : Fits sites) (β : ℝ) (k : ℤ)
    (axes : Fin m → Axis) (times : Fin m → ℝ) (f : Continuous F)
    (o : ∀ j, Away (sites j) (axes j) F) :
    simultaneous β k sites axes times univ.toList F = wave β k sites axes times F := by
  rw [joint_law w h β k axes times (nodup_toList _) f (fun j _ => o j)]
  simp only [post,prod_map_toList,wave]

def rest (β : ℝ) (k : ℤ) (x : Fin m → Site N) (i : Fin m → Axis) (z : Fin m → ℝ)
    (F : Field N → ℂ) (l : Fin m) (U : Field N) :=
  (∏ j ∈ univ.erase l, modulate β k (x j) (i j) (z j) U) * F U

lemma one_at (w : Wide N) (h : Fits sites) (β : ℝ) (k : ℤ)
    (axes : Fin m → Axis) (times : Fin m → ℝ) (f : Continuous F)
    (o : Away (sites l) (axes l) F) (t : ℝ) :
    wave β k sites axes (Function.update times l t) F =
      probeAt β k (sites l) (axes l) (rest β k sites axes times F l) t := by
  have v : Continuous (rest β k sites axes times F l) :=
    (continuous_finsetProd _ fun _ _ => modulate_cont ..).mul f
  have a : Away (sites l) (axes l) (rest β k sites axes times F l) := by
    intro g U
    rw [rest,rest,o g U]
    refine congrArg (fun z => z * F U) (prod_congr rfl ?_)
    intro j hj
    exact (site_clear w h (mem_erase.mp hj).1.symm _).motion β k _ _ g U
  rw [shift_law (wide_regular w) β k t v a,wave]
  apply congrArg (expectation β k)
  funext U
  rw [← mul_prod_erase _ _ (mem_univ l),Function.update_self,rest,← mul_assoc]
  have q (j) (hj : j ∈ univ.erase l) : Function.update times l t j = times j :=
    Function.update_of_ne (mem_erase.mp hj).1 t times
  exact congrArg (fun z => modulate β k (sites l) (axes l) t U * z * F U)
    (prod_congr rfl fun j hj => by rw [q j hj])

end


/-! ## Nodes -/
section
variable {sites : Fin m → Site N} {axes : Fin m → Axis} {times : Fin m → ℝ}
variable {l l' : Fin m} {js : List (Fin m)} {s₀ : Finset (Fin m)}


variable {δ T : ℝ}

lemma small_nodes (n : ℕ) (h : 0 < δ) :
    ∃ z : Fin (n+1) → ℝ, Function.Injective z ∧ ∀ j, |z j| ≤ δ := by
  refine ⟨fun j => (j.val:ℝ)*δ/((n:ℝ)+1),?_,?_⟩
  · intro i j l
    have a := (div_left_inj' (show (n:ℝ)+1 ≠ 0 by positivity)).mp l
    exact Fin.ext (by exact_mod_cast mul_right_cancel₀ h.ne' a)
  intro j
  rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast j.isLt.le) h.le

lemma envelope (z : Fin (n+1) → ℝ) (T : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ t : ℝ, |t| ≤ T → ∑ j, ‖(li z j).eval (t:ℂ)‖ ≤ A := by
  have c : Continuous (fun t : ℝ => ∑ j, ‖(li z j).eval (t:ℂ)‖) :=
    continuous_finsetSum _ fun j _ => ((li z j).continuous.comp Complex.continuous_ofReal).norm
  obtain ⟨B,h⟩ := (isCompact_Icc (a:=-T) (b:=T)).bddAbove_image c.continuousOn
  exact ⟨max 1 B,le_max_left ..,fun t l => (h (Set.mem_image_of_mem _
    (show t ∈ Set.Icc (-T) T from abs_le.mp l))).trans (le_max_right ..)⟩

end


/-! ## Box -/
section
variable {sites : Fin m → Site N} {axes : Fin m → Axis} {times : Fin m → ℝ}
variable {l l' : Fin m} {js : List (Fin m)} {s₀ : Finset (Fin m)}


variable {δ T B A₀ : ℝ} {z : Fin (n+1) → ℝ}

def SeparatePoly (z : Fin (n+1) → ℝ) (R : (Fin m → ℝ) → ℂ) :=
  ∀ (v : Fin m → ℝ) (i : Fin m),
    R v = ∑ j, R (Function.update v i (z j)) * (li z j).eval (v i:ℂ)

lemma expand_box {R : (Fin m → ℝ) → ℂ} (p : SeparatePoly z R)
    (s : ∀ j, |z j| ≤ δ) (a : 1 ≤ A₀)
    (l : ∀ t : ℝ, |t| ≤ T → ∑ j, ‖(li z j).eval (t:ℂ)‖ ≤ A₀)
    (b : 0 ≤ B) (h : ∀ u, (∀ j, |u j| ≤ δ) → ‖R u‖ ≤ B)
    (S : Finset (Fin m)) (u : Fin m → ℝ)
    (t : ∀ j ∈ S, |u j| ≤ T) (q : ∀ j ∉ S, |u j| ≤ δ) :
    ‖R u‖ ≤ B * A₀ ^ S.card := by
  induction S using Finset.induction_on generalizing u with
  | empty =>
    simpa only [card_empty,pow_zero,mul_one] using h u (fun j => q j (notMem_empty _))
  | @insert i S e ih =>
    have r : 0 ≤ A₀ := zero_le_one.trans a
    rw [p u i,card_insert_of_notMem e,pow_succ,← mul_assoc]
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (l (u i) (t i (mem_insert_self ..))) (by positivity)))
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right (ih _ ?_ ?_) (norm_nonneg _)
    · intro w v
      rw [Function.update_of_ne (show w ≠ i from by rintro rfl; contradiction)]
      exact t w (mem_insert_of_mem v)
    · intro w v
      by_cases c : w = i
      · rw [c,Function.update_self]; exact s j
      rw [Function.update_of_ne c]
      exact q w (by simp [c,v])

end


/-! ## Full -/
section
variable {sites : Fin m → Site N} {axes : Fin m → Axis} {times : Fin m → ℝ}
variable {l l' : Fin m} {js : List (Fin m)} {s₀ : Finset (Fin m)}


variable {z : Fin (count k + 1) → ℝ}

lemma wave_poly (w : Wide N) (h : Fits sites) (β : ℝ) (e : Function.Injective z)
    (axes : Fin m → Axis) (f : Continuous F)
    (o : ∀ j, Away (sites j) (axes j) F) :
    SeparatePoly z (fun u => wave β k sites axes u F) := by
  intro u j
  have c : Continuous (rest β k sites axes u F j) :=
    (continuous_finsetProd _ fun _ _ => modulate_cont ..).mul f
  have v := interpolation (wide_regular w) β k (sites j) (axes j) c e (u j)
  simp_rw [← one_at w h β k axes u f (o j)] at v
  rwa [Function.update_eq_self] at v

lemma raw_away (h : Clear x i y) (β : ℝ) (p : Probe) :
    Away x i (raw β y p) := by
  cases p with
  | inl z => rw [funext (raw_y β y z)]; exact h.clover β z
  | inr j => rw [funext (raw_h β y j)]; exact h.forceAway β j

def baseline (β : ℝ) (y : Fin n → Site N) (p : Fin n → Probe) (U : Field N) :=
  ∏ l, raw β (y l) (p l) U

lemma baseline_cont (β : ℝ) (y : Fin n → Site N) (p : Fin n → Probe) :
    Continuous (baseline β y p) := continuous_finsetProd _ fun _ _ => raw_cont ..

lemma baseline_away (β : ℝ) (y : Fin n → Site N) (p : Fin n → Probe)
    (h : ∀ j, Clear x i (y j)) : Away x i (baseline β y p) := by
  intro g U
  exact prod_congr rfl fun j _ => raw_away (h j) β (p j) g U

/-- Uniform, over the entire bounded cube of real source parameters, for fixed
numbers of marked links and passive fields on every refining fixed torus. -/
theorem full_range (k : ℤ) (l : L ∈ sizes) (m n : ℕ) (T : ℝ) :
    ∃ C : ℝ, ∀ᶠ q : Mesh 1 in approach thermalNode L,
      ∀ (x : Fin m → Site q.sides) (i : Fin m → Axis) (t : Fin m → ℝ),
        Fits x → (∀ j, |t j| ≤ T) → ∀ (y : Fin n → Site q.sides) (p : Fin n → Probe),
        (∀ j r, Clear (x j) (i j) (y r)) →
        ‖simultaneous (beta 1 q.a) k x i t univ.toList (baseline (beta 1 q.a) y p)‖ ≤ C := by
  obtain ⟨δ,B,h,v⟩ := uniform_shifts k l m n
  obtain ⟨u,e,s⟩ := small_nodes (count k) h
  obtain ⟨A,c,f⟩ := envelope u T
  refine ⟨|B| * A ^ m,?_⟩
  filter_upwards [v,wide_eventually l] with q b w x i t e₀ y₀ y p r
  have d := baseline_cont (beta 1 q.a) y p
  have o := fun j => baseline_away (beta 1 q.a) y p (r j)
  rw [wave_eq w e₀ _ _ _ _ d o]
  have z := expand_box (wave_poly w e₀ _ e i d o) s c f (abs_nonneg B)
    (fun u l => (b x i u l y p).trans (le_abs_self _)) univ t (fun j _ => y₀ j)
      (by simp)
  simpa only [card_univ,Fintype.card_fin] using z

end


/-! ## Extract -/
section
abbrev SlotsAt (k : ℤ) := Fin (count k+1)
def blend (β : ℝ) (k : ℤ) (x : Site N) (i : Axis) (z : SlotsAt k → ℝ)
    (v : SlotsAt k → ℂ) (U : Field N) :=
  ∑ j, v j * modulate β k x i (z j) U

lemma blend_cont (β : ℝ) (k : ℤ) (x : Site N) (i : Axis) (z : SlotsAt k → ℝ)
    (v : SlotsAt k → ℂ) : Continuous (blend β k x i z v) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (modulate_cont ..)

lemma blend_away (h : Clear x i y) (β : ℝ) (k : ℤ) (j : Axis)
    (z : SlotsAt k → ℝ) (v : SlotsAt k → ℂ) :
    Away x i (blend β k y j z v) := by
  intro g U
  exact sum_congr rfl fun _ _ => congrArg _ (h.motion β k j _ g U)

lemma blend_ward (w : Regular N) (β : ℝ) (k : ℤ)
    (h : Continuous F) (o : Away x i F) {z : SlotsAt k → ℝ} (e : Function.Injective z) :
    expectation β k (fun U => blend β k x i z (fee z) U * F U) =
      expectation β k (fun U => H β x i U * F U) := by
  let A (j : SlotsAt k) (U : Field N) := fee z j * (modulate β k x i (z j) U * F U)
  have c (j) : Continuous (A j) := continuous_const.mul ((modulate_cont ..).mul h)
  have t : (fun U => blend β k x i z (fee z) U * F U) = fun U => ∑ j, A j U := by
    funext U
    simp only [blend,Finset.sum_mul,A,mul_assoc]
  rw [t,← LinkRP.sum_mean β k A c]
  simp_rw [mul_comm (H β x i _) (F _)]
  rw [← finite_ward w β k h o e,finite]
  apply sum_congr rfl
  intro j _
  rw [shift_law w β k _ h o,mul_comm _ (fee _ _)]
  exact expect_factor ..

end


/-! ## Exchange -/
section
variable {sites : Fin m → Site N} {axes : Fin m → Axis} {times : Fin m → ℝ}
variable {l l' : Fin m} {js : List (Fin m)} {s₀ : Finset (Fin m)}


variable {P Q : Fin m → Field N → ℂ}

def Interchange (β : ℝ) (k : ℤ) (x : Site N) (i : Axis) (P Q : Field N → ℂ) :=
  ∀ G : Field N → ℂ, Continuous G → Away x i G →
    expectation β k (fun U => P U * G U) = expectation β k (fun U => Q U * G U)

lemma exchange_all (β : ℝ) (k : ℤ) (sites : Fin m → Site N) (axes : Fin m → Axis)
    (f : Continuous F) (o : ∀ j, Away (sites j) (axes j) F)
    (p : ∀ j, Continuous (P j)) (q : ∀ j, Continuous (Q j))
    (u : ∀ l j, l ≠ j → Away (sites l) (axes l) (P j))
    (v : ∀ l j, l ≠ j → Away (sites l) (axes l) (Q j))
    (r : ∀ j, Interchange β k (sites j) (axes j) (P j) (Q j)) :
    expectation β k (fun U => (∏ j, P j U) * F U) =
      expectation β k (fun U => (∏ j, Q j U) * F U) := by
  let A (S : Finset (Fin m)) (j : Fin m) := if j ∈ S then P j else Q j
  have go (S : Finset (Fin m)) : expectation β k (fun U => (∏ j, A S j U) * F U) =
      expectation β k (fun U => (∏ j, Q j U) * F U) := by
    induction S using Finset.induction_on with
    | empty => simp [A]
    | @insert l S e ih =>
      let B (U : Field N) := (∏ j ∈ univ.erase l, A S j U) * F U
      have c : Continuous B := by
        refine (continuous_finsetProd _ fun j _ => ?_).mul f
        unfold A
        split
        · exact p j
        exact q j
      have a : Away (sites l) (axes l) B := by
        intro g U
        unfold B
        rw [o l g U]
        refine congrArg (fun z => z * F U) (prod_congr rfl ?_)
        intro j hj
        have h := (mem_erase.mp hj).1.symm
        unfold A
        split
        · exact u l j h g U
        exact v l j h g U
      refine Eq.trans ?_ ih
      refine Eq.trans ?_ ((r l B c a).trans ?_)
      · apply congrArg (expectation β k)
        funext U
        unfold B
        rw [← mul_prod_erase univ _ (mem_univ l),← mul_assoc]
        have d : A (insert l S) l = P l := if_pos (mem_insert_self ..)
        rw [d]
        exact congrArg (fun z => P l U * z * F U) (prod_congr rfl fun j hj => by
          simp [A,(mem_erase.mp hj).1])
      · apply congrArg (expectation β k)
        funext U
        unfold B
        rw [← mul_prod_erase univ _ (mem_univ l),← mul_assoc,show A S l = Q l from if_neg e]
  simpa only [A,mem_univ,if_true] using go univ

end


/-! ## Counter -/
section
variable {z : SlotsAt k → ℝ} {P Q : Field N → ℂ}

def centeredFee (z : SlotsAt k → ℝ) (μ : ℂ) (j : SlotsAt k) :=
  fee z j - if j = 0 then μ else 0

lemma modulate_zero (β : ℝ) (k : ℤ) (x : Site N) (i : Axis) (U : Field N) :
    modulate β k x i 0 U = 1 := by
  norm_num [modulate,cover,barrier,denom,stepExp,exponent]

lemma fee_sub (β : ℝ) (x : Site N) (i : Axis) (a : z 0 = 0) (μ : ℂ) (U : Field N) :
    blend β k x i z (centeredFee z μ) U = blend β k x i z (fee z) U - μ := by
  simp only [blend,centeredFee,sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,
    sum_ite_eq',mem_univ,if_true,a,modulate_zero,mul_one]

def centeredH (β : ℝ) (x : Site N) (i : Axis) (μ : ℂ) (U : Field N) := H β x i U - μ

lemma centered_ward (w : Regular N) (β : ℝ) (x : Site N) (i : Axis)
    (e : Function.Injective z) (a : z 0 = 0) (μ : ℂ) :
    Interchange β k x i (blend β k x i z (centeredFee z μ)) (centeredH β x i μ) := by
  intro F f o
  have c : Continuous (fun U => μ * F U) := continuous_const.mul f
  have p : Continuous (fun U => blend β k x i z (fee z) U * F U) :=
    (blend_cont ..).mul f
  have q : Continuous (fun U => H β x i U * F U) := (H_cont ..).mul f
  simp only [fee_sub β x i a,centeredH,sub_mul]
  rw [← lin_sub β k p c,← lin_sub β k q c,blend_ward w β k f o e]

end


/-! ## Cube -/
section
variable {sites : Fin m → Site N} {axes : Fin m → Axis} {times : Fin m → ℝ}
variable {l l' : Fin m} {js : List (Fin m)} {s₀ : Finset (Fin m)}


variable {z : SlotsAt k → ℝ}

def readCube (β : ℝ) (k : ℤ) (x : Fin m → Site N) (i : Fin m → Axis)
    (z : SlotsAt k → ℝ) (v : Fin m → SlotsAt k → ℂ) (F : Field N → ℂ) :=
  ∑ a : Fin m → SlotsAt k, (∏ j, v j (a j)) *
    simultaneous β k x i (z ∘ a) univ.toList F

lemma readCube_eq (w : Wide N) (h : Fits sites) (β : ℝ) (k : ℤ)
    (axes : Fin m → Axis) (z : SlotsAt k → ℝ) (v : Fin m → SlotsAt k → ℂ)
    (f : Continuous F) (o : ∀ j, Away (sites j) (axes j) F) :
    readCube β k sites axes z v F =
      expectation β k (fun U => (∏ j, blend β k (sites j) (axes j) z (v j) U) * F U) := by
  let X (a : Fin m → SlotsAt k) (U : Field N) := (∏ j, v j (a j)) *
    ((∏ j, modulate β k (sites j) (axes j) (z (a j)) U) * F U)
  have c (a) : Continuous (X a) :=
    continuous_const.mul ((continuous_finsetProd _ fun _ _ => modulate_cont ..).mul f)
  refine Eq.trans (b:=∑ a, expectation β k (X a)) ?_ ?_
  · apply sum_congr rfl
    intro a _
    rw [wave_eq w h _ _ _ _ f o,wave,← expect_factor]
    rfl
  rw [LinkRP.sum_mean _ _ X c]
  apply congrArg (expectation β k)
  funext U
  simp only [blend,Fintype.prod_sum,Finset.sum_mul,prod_mul_distrib,mul_assoc,X]

/-- All marked currents from a cube of real, joint determinant values.
The constants μ can use any centering prescription. -/
theorem current_cube (w : Wide N) (h : Fits sites) (β : ℝ)
    (axes : Fin m → Axis) (e : Function.Injective z) (a : z 0 = 0) (μ : Fin m → ℂ)
    (f : Continuous F) (o : ∀ j, Away (sites j) (axes j) F) :
    readCube β k sites axes z (fun j => centeredFee z (μ j)) F =
      expectation β k (fun U => (∏ j, centeredH β (sites j) (axes j) (μ j) U) * F U) := by
  rw [readCube_eq w h _ _ _ _ _ f o]
  refine exchange_all (P:=fun j => blend β k (sites j) (axes j) z (centeredFee z (μ j)))
    (Q:=fun j => centeredH β (sites j) (axes j) (μ j)) β k sites axes f o
    (fun _ => blend_cont ..) (fun _ => (H_cont ..).sub continuous_const)
    (fun l j v => blend_away (site_clear w h v _) _ _ _ _ _) ?_
    (fun j => centered_ward (wide_regular w) β _ _ e a (μ j))
  intro l j v g U
  exact congrArg (fun b => b - μ j) ((site_clear w h v _).forceAway β (axes j) g U)

end


/-! ## Zero -/
section
theorem zero_source (β : ℝ) (x : Site N) (i : Axis) (F : Field N → ℂ) (t : ℝ) :
    source β 0 x i F t = source β 0 x i F 0 := by
  simp only [source,determinant,Int.natAbs_zero,pow_zero]

theorem zero_level (w : Regular N) (β : ℝ) (f : Continuous F) (o : Away x i F) :
    expectation β 0 (fun U => F U * H β x i U) = 0 := by
  have v := ward w β 0 f o
  rw [funext (zero_source β x i F)] at v
  exact v.unique (hasDerivAt_const _ _)

theorem zero_mean (w : Regular N) (β : ℝ) (x : Site N) (i : Axis) :
    expectation β 0 (H β x i) = 0 := by
  simpa only [one_mul] using zero_level (x:=x) (i:=i) w β (F:=fun _ => 1)
    continuous_const (fun _ _ => rfl)

theorem zero_pair (w : Regular N) (β : ℝ) (d : Clear x i y) (j : Axis) :
    expectation β 0 (fun U => H β x i U * H β y j U) = 0 := by
  simpa only [mul_comm] using zero_level w β (H_cont β y j) (d.forceAway β j)

end


/-! ## Mirror -/
section
open Half Reversal Bridge.Plane LinkRP
open scoped ComplexOrder
variable {a : ℝ} {b : ℕ}

def flipCorner (i : Axis) (z : Corners) : Corners :=
  (z.1, !(Half.flip 2 (cross i z.1) z.2))

def fanPerm (i : Axis) : Corners ≃ Corners where
  toFun := flipCorner i
  invFun := flipCorner i
  left_inv z := by simp only [flipCorner,Half.flip]; split <;> simp
  right_inv z := by simp only [flipCorner,Half.flip]; split <;> simp

lemma fan_time (u : i ≠ 2) (x : Site N) (z : Corners) (U : Field N) :
    fan (reflectField U) x i z =
      fan U (reflectSite x) i (fanPerm i z) := by
  unfold reflectField reflectSite fan
  rw [loop_mirror]
  simp only [loopAt,rev_link,rev_move,show Half.flip 2 i false = true by simp [Half.flip,u]]
  rfl

lemma reflected_force (u : i ≠ 2) (x : Site N) (U : Field N) :
    force x i (reflectField U) = -force (reflectSite x) i U := by
  have v : A x i (reflectField U) = - A (reflectSite x) i U := by
    simp only [A,reflectField,clover_mirror,if_neg u,rev_clover,smul_neg,reflectSite]
  rw [← sum_vector,← sum_vector,← sum_neg_distrib]
  refine Fintype.sum_equiv (fanPerm i) _ _ fun z => ?_
  rw [v,fan_time u,vector,vector,Matrix.neg_mul,Matrix.trace_neg,Complex.neg_re]
  ring

lemma reflected_H (u : i ≠ 2) (β : ℝ) (x : Site N) (U : Field N) :
    H β x i (reflectField U) = -H β (reflectSite x) i U := by
  rw [H,H,reflected_force u,Complex.ofReal_neg,mul_neg]

lemma real_H (β : ℝ) (x : Site N) (i : Axis) (U : Field N) :
    conj (H β x i U) = H β x i U := by simp [H]

end


/-! ## Phase -/
section
open Half Reversal Bridge.Plane LinkRP
open scoped ComplexOrder
variable {a : ℝ} {b : ℕ}

lemma reflect_mean (β : ℝ) (k : ℤ) (f : Continuous F) :
    expectation β (-k) F = expectation β k (fun U => F (reflectField U)) := by
  rw [same_expectation (rotate_law 2) (fun U => density_mirror 2 U β (-k)) _ f]
  have a : Continuous (fun U => F (rotateLinks 2 U)) := f.comp (by
    unfold rotateLinks rolled
    apply continuous_pi
    intro i
    unfold maybeInv
    split <;> fun_prop)
  exact same_expectation Reversal.law (fun U => density_rev U β k) _ a

lemma force_uniform (β : ℝ) (k : ℤ) (i : Axis) (x y : Site N) :
    expectation β k (H β x i) = expectation β k (H β y i) := by
  have e : addr (y-x) x = y := by change x+(y-x)=y; abel
  rw [same_expectation (slide_law (y-x)) (fun U => density_slide _ U β k) _ (H_cont _ _ _)]
  simp only [H,translate,e]
  rfl

theorem charge_flip (u : i ≠ 2) (β : ℝ) (k : ℤ) (x : Site N) :
    expectation β (-k) (H β x i) = -expectation β k (H β x i) := by
  rw [reflect_mean β k (H_cont ..)]
  simp only [reflected_H u]
  rw [show (fun U => -H β (reflectSite x) i U) =
    (fun U => (-1:ℂ) * H β (reflectSite x) i U) by ext; simp]
  rw [expect_factor,neg_one_mul,force_uniform β k i (reflectSite x) x]

theorem imag (u : i ≠ 2) (β : ℝ) (k : ℤ) (x : Site N) :
    conj (expectation β k (H β x i)) = -expectation β k (H β x i) := by
  rw [← charge_flip u]
  exact (conjugate_expectation β k (H β x i)).trans
    (congrArg _ (funext (real_H β x i)))

end


/-! ## Reflect -/
section
open Half Reversal Bridge.Plane LinkRP
open scoped ComplexOrder
variable {a : ℝ} {b : ℕ}

abbrev Cut (N : Shape) (r : ℕ) := (N 2).val = r+1+r+1
variable {e : Cut N r}

def Early (e : Cut N r) (F : Field N → ℂ) :=
  Continuous F ∧ ∀ U, F (fill (early e U)) = F U

def innerRP (β : ℝ) (k : ℤ) (F G : Field N → ℂ) :=
  expectation β k (fun U => F U * conj (G (reflectField U)))

lemma reflect_cont : Continuous (reflectField (N:=N)) := by
  apply continuous_pi
  rintro ⟨x,i⟩
  by_cases w : i = 2
  · simp only [w,LinkRP.time]
    exact (continuous_apply _).inv
  simp only [LinkRP.space _ _ w]
  exact continuous_apply _

lemma form (e : Cut N r) (a : 0 ≤ β) (k : ℤ) {ι : Type} [Fintype ι]
    (A : ι → Field N → ℂ) (h : ∀ j, Early e (A j)) :
    formPositive (fun l j => innerRP β k (A l) (A j)) := by
  intro c
  let D (U : Field N) := ∑ j, c j * A j U
  have f : Continuous D := continuous_finsetSum _ fun j _ => continuous_const.mul (h j).1
  have v : ∀ U, D (fill (early e U)) = D U :=
    fun U => sum_congr rfl fun j _ => congrArg _ ((h j).2 U)
  have y := LinkRP.positive e a k f v
  let B (l j : ι) (U : Field N) := c l * conj (c j) * (A l U * conj (A j (reflectField U)))
  have b (l j) : Continuous (B l j) :=
    continuous_const.mul ((h l).1.mul (Complex.continuous_conj.comp ((h j).1.comp reflect_cont)))
  have s (l j) : c l * conj (c j) * innerRP β k (A l) (A j) =
      expectation β k (B l j) := (expect_factor ..).symm
  have row (l : ι) := sum_mean β k (B l) (b l)
  simp only [s,row]
  rw [sum_mean β k _ (fun l => continuous_finsetSum _ (fun j _ => b l j))]
  refine y.trans_eq (congrArg (expectation β k) (funext fun U => ?_))
  simp only [D,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => ?_
  unfold B
  ring

end


/-! ## Hilbert -/
section
open Half Reversal Bridge.Plane LinkRP
open scoped ComplexOrder
variable {a : ℝ} {b : ℕ}

variable {e : Cut N r} {P Q : Field N → ℂ} {D E : ℝ}

def normRP (β : ℝ) (k : ℤ) (F : Field N → ℂ) := Real.sqrt (innerRP β k F F).re

lemma Early.sub (f : Early e F) (g : Early e G) :
    Early e (fun U => F U - G U) :=
  ⟨f.1.sub g.1,fun U => by simp only [f.2,g.2]⟩

lemma Early.pos (a : 0 ≤ β) (k : ℤ) (f : Early e F) :
    0 ≤ innerRP β k F F := LinkRP.positive e a k f.1 f.2

lemma Early.square (a : 0 ≤ β) (k : ℤ) (f : Early e F) :
    normRP β k F ^ 2 = (innerRP β k F F).re :=
  Real.sq_sqrt (Complex.nonneg_iff.mp (f.pos a k)).1

theorem rp_schwarz (a : 0 ≤ β) (k : ℤ) (f : Early e F) (g : Early e G) :
    ‖innerRP β k F G‖ ≤ normRP β k F * normRP β k G := by
  let A := fun j : Bool => if j then F else G
  have h : ∀ j, Early e (A j) := by rintro (_|_) <;> first | exact g | exact f
  have v : ‖innerRP β k F G‖ ^ 2 ≤ (innerRP β k F F).re * (innerRP β k G G).re :=
    LinkRP.schwarz (form e a k A h) true false
  rw [← f.square a k,← g.square a k,← mul_pow] at v
  exact le_of_sq_le_sq v (by unfold normRP; positivity)

lemma inner_cont (f : Continuous F) (g : Continuous G) :
    Continuous (fun U => F U * conj (G (reflectField U))) :=
  f.mul (Complex.continuous_conj.comp (g.comp reflect_cont))

lemma inner_sub_left (β : ℝ) (k : ℤ) (f : Continuous F) (p : Continuous P) (g : Continuous G) :
    innerRP β k (fun U => F U - P U) G = innerRP β k F G - innerRP β k P G := by
  simp only [innerRP,sub_mul]
  exact (lin_sub β k (inner_cont f g) (inner_cont p g)).symm

lemma inner_sub_right (β : ℝ) (k : ℤ) (f : Continuous F) (p : Continuous P) (g : Continuous G) :
    innerRP β k G (fun U => F U - P U) = innerRP β k G F - innerRP β k G P := by
  simp only [innerRP,map_sub,mul_sub]
  exact (lin_sub β k (inner_cont g f) (inner_cont g p)).symm

end


/-! ## Replace -/
section
open Half Reversal Bridge.Plane LinkRP
open scoped ComplexOrder
variable {a : ℝ} {b : ℕ}

variable {e : Cut N r} {P Q : Field N → ℂ} {D E : ℝ}

theorem two_errors (a : 0 ≤ β) (k : ℤ)
    (f : Early e F) (g : Early e G) (p : Early e P) (q : Early e Q) :
    ‖innerRP β k F G - innerRP β k P Q‖ ≤
      normRP β k (fun U => F U - P U) * normRP β k Q +
      normRP β k P * normRP β k (fun U => G U - Q U) +
      normRP β k (fun U => F U - P U) * normRP β k (fun U => G U - Q U) := by
  have v : innerRP β k F G - innerRP β k P Q =
      innerRP β k (fun U => F U - P U) Q +
      innerRP β k P (fun U => G U - Q U) +
      innerRP β k (fun U => F U - P U) (fun U => G U - Q U) := by
    rw [inner_sub_left β k f.1 p.1 q.1,inner_sub_right β k g.1 q.1 p.1,
      inner_sub_left β k f.1 p.1 (g.sub q).1,
      inner_sub_right β k g.1 q.1 f.1,inner_sub_right β k g.1 q.1 p.1]
    ring
  rw [v]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (rp_schwarz a k (f.sub p) q)
      (rp_schwarz a k p (g.sub q)))) (rp_schwarz a k (f.sub p) (g.sub q)))

theorem compare_pair (a : 0 ≤ β) (k : ℤ) (f : Early e F) (g : Early e G)
    (p : Early e P) (q : Early e Q)
    (b : normRP β k P ≤ D) (c : normRP β k Q ≤ D)
    (v : normRP β k (fun U => F U - P U) ≤ E)
    (w : normRP β k (fun U => G U - Q U) ≤ E) :
    ‖innerRP β k F G - innerRP β k P Q‖ ≤ 2*D*E + E^2 := by
  have non (A : Field N → ℂ) : 0 ≤ normRP β k A := Real.sqrt_nonneg _
  have d := (non _).trans b
  have h := (non _).trans v
  refine (two_errors a k f g p q).trans ?_
  exact (add_le_add (add_le_add (mul_le_mul v c (non _) h) (mul_le_mul b w (non _) d))
    (mul_le_mul v w (non _) h)).trans_eq (by ring)

end


/-! ## Spatial -/
section
open Half Reversal Bridge.Plane LinkRP
open scoped ComplexOrder
variable {a : ℝ} {b : ℕ}

variable {e : Cut N r} {P Q : Field N → ℂ} {D E : ℝ}

def natural (a β : ℝ) (k : ℤ) (x : Site N) (i : Axis) :=
  localQ a β k (Cyclic.diag i) x

def unitCurrent (a β : ℝ) (k : ℤ) :=
  (β:ℂ)/(a:ℂ)^3 * ((Real.pi:ℂ) / (Complex.I * k))

def current (a β : ℝ) (k : ℤ) (x : Site N) (i : Axis) (U : Field N) :=
  unitCurrent a β k * centeredH β x i (expectation β k (H β x i)) U

def residual (a β : ℝ) (k : ℤ) (x : Site N) (i : Axis) (U : Field N) :=
  natural a β k x i U - current a β k x i U

lemma natural_early (e : Cut N r) (a β : ℝ) (k : ℤ) (i : Axis) (h : margin r 2 x) :
    Early e (natural a β k x i) := by
  refine ⟨((Y_continuous _ _ _).sub continuous_const).div_const _,?_⟩
  intro U
  simp only [natural,localQ,Y,clover,leaf_same e U h]

lemma H_early (e : Cut N r) (β : ℝ) (i : Axis) (h : margin r 2 x) :
    Early e (H β x i) := by
  refine ⟨H_cont ..,fun U => ?_⟩
  have d (j : Axis) (z : Corners) :
      blades (fill (early e U)) x j z = blades U x j z := leaf_same e U h _ _ _ _
  rw [H,H,force_dep d]

lemma current_early (e : Cut N r) (a β : ℝ) (k : ℤ) (i : Axis) (h : margin r 2 x) :
    Early e (current a β k x i) := by
  refine ⟨continuous_const.mul (((H_early e β i h).1).sub continuous_const),?_⟩
  intro U
  simp only [current,centeredH,(H_early e β i h).2]

lemma current_star (u : i ≠ 2) (a β : ℝ) (k : ℤ) (x : Site N) (U : Field N) :
    conj (current a β k x i (reflectField U)) = current a β k (reflectSite x) i U := by
  have h : conj (unitCurrent a β k) = -unitCurrent a β k := by
    simp [unitCurrent,Complex.conj_I,div_neg]
  rw [current,current,map_mul,h,centeredH,centeredH,reflected_H u,map_sub,map_neg,real_H,
    imag u,force_uniform β k i x (reflectSite x)]
  ring

lemma natural_star (a β : ℝ) (k : ℤ) (x : Site N) (i : Axis) (U : Field N) :
    conj (natural a β k x i (reflectField U)) = natural a β k (reflectSite x) i U := by
  have v : parity 2 (Cyclic.diag i) = 1 := if_pos Iff.rfl
  unfold natural localQ
  rw [reflectField,Y_mirror,Y_rev,v,one_mul,map_div₀,map_sub,
    show conj (target β k _ x) = _ from target_real ..,
    show conj (Y β U _ _) = _ from Y_real ..,map_pow,Complex.conj_ofReal,
    target_const β k _ x (reflectSite x)]
  rfl

end


/-! ## Pair -/
section
open Half Reversal Bridge.Plane LinkRP
open scoped ComplexOrder
variable {a : ℝ} {b : ℕ}

variable {e : Cut N r} {P Q : Field N → ℂ} {D E : ℝ}

def pairRead (β : ℝ) (k : ℤ) (F G : Field N → ℂ) :=
  expectation β k (fun U => F U * G U)

lemma current_pair (u : j ≠ 2) (a β : ℝ) (k : ℤ) (y : Site N) (F : Field N → ℂ) :
    innerRP β k F (current a β k y j) =
      pairRead β k F (current a β k (reflectSite y) j) := by
  simp only [innerRP,pairRead,current_star u]

lemma natural_pair (a β : ℝ) (k : ℤ) (y : Site N) (j : Axis) (F : Field N → ℂ) :
    innerRP β k F (natural a β k y j) =
      pairRead β k F (natural a β k (reflectSite y) j) := by
  simp only [innerRP,pairRead,natural_star]

lemma residual_pair (u : j ≠ 2) (a β : ℝ) (k : ℤ) (y : Site N) (F : Field N → ℂ) :
    innerRP β k F (residual a β k y j) =
      pairRead β k F (residual a β k (reflectSite y) j) := by
  simp only [innerRP,pairRead,residual,map_sub,current_star u,natural_star]

def budget (a β : ℝ) (k : ℤ) (x : Site N) (i : Axis) :=
  normRP β k (current a β k x i)

def discrepancy (a β : ℝ) (k : ℤ) (x : Site N) (i : Axis) :=
  normRP β k (residual a β k x i)

end


/-! ## Positive -/
section
open Half Reversal Bridge.Plane LinkRP
open scoped ComplexOrder
variable {a : ℝ} {b : ℕ}

variable {e : Cut N r} {P Q : Field N → ℂ} {D E : ℝ}

lemma as_square (b : 0 ≤ β) (k : ℤ) (h : Early e F) :
    innerRP β k F F = (↑(normRP β k F ^ 2) : ℂ) := by
  rw [h.square b k]
  apply Complex.ext
  · simp
  rw [Complex.ofReal_im]
  exact (Complex.nonneg_iff.mp (h.pos b k)).2.symm

lemma budget_pair (e : Cut N r) (b : 0 ≤ β) (a : ℝ) (k : ℤ)
    (u : i ≠ 2) (h : margin r 2 x) :
    pairRead β k (current a β k x i) (current a β k (reflectSite x) i) =
      (↑(budget a β k x i ^ 2):ℂ) := by
  rw [← current_pair u]
  exact as_square b k (current_early e a β k i h)

lemma discrepancy_pair (e : Cut N r) (b : 0 ≤ β) (a : ℝ) (k : ℤ)
    (u : i ≠ 2) (h : margin r 2 x) :
    pairRead β k (residual a β k x i) (residual a β k (reflectSite x) i) =
      (↑(discrepancy a β k x i ^ 2):ℂ) := by
  rw [← residual_pair u]
  exact as_square b k ((natural_early e a β k i h).sub (current_early e a β k i h))

theorem physical_compare (e : Cut N r) (b : 0 ≤ β) (a : ℝ) (k : ℤ)
    (v : j ≠ 2) (hx : margin r 2 x) (hy : margin r 2 y)
    (p : budget a β k x i ≤ D) (q : budget a β k y j ≤ D)
    (f : discrepancy a β k x i ≤ E) (g : discrepancy a β k y j ≤ E) :
    ‖pairRead β k (natural a β k x i) (natural a β k (reflectSite y) j) -
      pairRead β k (current a β k x i) (current a β k (reflectSite y) j)‖ ≤ 2*D*E + E^2 := by
  rw [← current_pair v,← natural_pair]
  exact compare_pair b k (natural_early e a β k i hx) (natural_early e a β k j hy)
    (current_early e a β k i hx) (current_early e a β k j hy) p q f g

end


/-! ## Mismatch -/
section
open Half Reversal Bridge.Plane LinkRP
open scoped ComplexOrder
variable {a : ℝ} {b : ℕ}

variable {e : Cut N r} {P Q : Field N → ℂ} {D E : ℝ}

def centeredQ (β : ℝ) (k : ℤ) (x : Site N) (i : Axis) (U : Field N) :=
  (q x i U:ℂ) - expectation β k (fun V => (q x i V:ℂ))

def anomaly (k : ℤ) := Complex.I * (k:ℂ) / Real.pi

def errorAt (β : ℝ) (k : ℤ) (x : Site N) (i : Axis) (U : Field N) :=
  centeredH β x i (expectation β k (H β x i)) U - anomaly k * centeredQ β k x i U

lemma unscale (a β : ℝ) (k : ℤ) (x : Site N) (i : Axis) (U : Field N) :
    natural a β k x i U = ((β:ℂ)/(a:ℂ)^3) * centeredQ β k x i U := by
  simp only [natural,localQ,target,Cyclic.diag,q_y,expect_factor,centeredQ]
  ring

lemma nz_anomaly (l : k ≠ 0) : anomaly k ≠ 0 := by
  have h : (k:ℂ) ≠ 0 := by exact_mod_cast l
  exact div_ne_zero (mul_ne_zero Complex.I_ne_zero h) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')

lemma units (a β : ℝ) (k : ℤ) :
    unitCurrent a β k = ((β:ℂ)/(a:ℂ)^3) / anomaly k := by
  rw [unitCurrent,anomaly,div_div_eq_mul_div]
  ring

lemma residual_eq (l : k ≠ 0) (a β : ℝ) (x : Site N) (i : Axis) (U : Field N) :
    residual a β k x i U = -unitCurrent a β k * errorAt β k x i U := by
  rw [residual,unscale,current,units,errorAt]
  have v := nz_anomaly l
  field_simp
  ring

lemma physical_units (g a : ℝ) (k : ℤ) :
    unitCurrent a (beta g a) k = (4 / (g * anomaly k)) / (a:ℂ)^4 := by
  rw [units,beta,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_mul]
  simp only [div_eq_mul_inv]
  ring

end


/-! ## Rate -/
section
open Half Reversal Bridge.Plane LinkRP
open scoped ComplexOrder
variable {a : ℝ} {b : ℕ}

variable {e : Cut N r} {P Q : Field N → ℂ} {D E : ℝ}

def fluctY (β : ℝ) (k : ℤ) (y : Site N) (p : Label) (U : Field N) :=
  Y β U y p - target β k p y

lemma pair_scale (β : ℝ) (k : ℤ) (c d : ℂ) (F G : Field N → ℂ) :
    pairRead β k (fun U => c * F U) (fun U => d * G U) =
      (c*d) * pairRead β k F G := by
  rw [pairRead,pairRead,← expect_factor]
  apply congrArg (expectation β k)
  funext U
  ring

theorem two_residuals (l : k ≠ 0) (g a : ℝ) (x y : Site N) (i j : Axis) :
    pairRead (beta g a) k (residual a (beta g a) k x i) (residual a (beta g a) k y j) =
      (4 / (g * anomaly k))^2 *
        (pairRead (beta g a) k (errorAt (beta g a) k x i) (errorAt (beta g a) k y j)
          / (a:ℂ)^8) := by
  rw [funext (residual_eq l a _ x i),funext (residual_eq l a _ y j),pair_scale,physical_units]
  ring

theorem one_residual (l : k ≠ 0) (g a : ℝ) (x y : Site N) (i : Axis) (p : Label) :
    pairRead (beta g a) k (current a (beta g a) k x i) (localQ a (beta g a) k p y) -
    pairRead (beta g a) k (natural a (beta g a) k x i) (localQ a (beta g a) k p y) =
      (4 / (g * anomaly k)) *
      (pairRead (beta g a) k (errorAt (beta g a) k x i) (fluctY (beta g a) k y p)
        / (a:ℂ)^7) := by
  let b := beta g a
  have h : Continuous (current a b k x i) :=
    continuous_const.mul ((H_cont ..).sub continuous_const)
  have v : Continuous (natural a b k x i) :=
    ((Y_continuous ..).sub continuous_const).div_const _
  have f : Continuous (localQ a b k p y) :=
    ((Y_continuous ..).sub continuous_const).div_const _
  simp only [pairRead]
  rw [lin_sub (F:=fun U => current a b k x i U * localQ a b k p y U)
    (G:=fun U => natural a b k x i U * localQ a b k p y U) _ _ (h.mul f) (v.mul f)]
  rw [← expect_div,← expect_factor]
  apply congrArg (expectation b k)
  funext U
  have r : current a b k x i U - natural a b k x i U =
      (4 / (g * anomaly k) / (a:ℂ)^4) * errorAt b k x i U := by
    rw [← physical_units]
    have u := residual_eq l a b x i U
    unfold residual at u
    linear_combination -u
  rw [← sub_mul,r]
  unfold localQ fluctY b
  ring

end


/-! ## Pauli -/
section
open Matrix Half
open Torus.Vacuum.Forest (hit hit_self hit_off)
variable {l α : Axis} {s₁ s₂ : Bool}

/-- The three anti-Hermitian generators in the Pauli convention. -/
def T (l : Axis) : Torus.Block := ![
  !![0, Complex.I; Complex.I, 0], !![0, 1; -1, 0], !![Complex.I, 0; 0, -Complex.I]] l

lemma T_trace (l : Axis) : (T l).trace = 0 := by
  fin_cases l <;> simp [T,trace_fin_two]

lemma T_det (l : Axis) : (T l).det = 1 := by
  fin_cases l <;> simp [T,det_fin_two]

lemma T_star (l : Axis) : (T l)ᴴ = -T l := by
  ext i j
  fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [T]

lemma T_sq (l : Axis) : T l * T l = -1 := by
  have h := Matrix.mul_adjugate (T l)
  rw [adj_zero_trace _ (T_trace ..),Matrix.mul_neg,T_det,one_smul] at h
  rw [← h,neg_neg]

def axisTurn (l : Axis) (t : ℝ) : SU := by
  refine ⟨pair (T l) (c 1 t) (b 1 t),?_⟩
  have h : (pair (T l) (c 1 t) (b 1 t)).det = 1 := by
    rw [det_pair,T_trace,T_det,mul_zero,add_zero]
    exact_mod_cast unit_turn (show (0:ℝ) ≤ 1 by norm_num) t
  have p : (pair (T l) (c 1 t) (b 1 t))ᴴ = (pair (T l) (c 1 t) (b 1 t)).adjugate := by
    rw [adj_pair,adj_zero_trace _ (T_trace ..)]
    simp only [pair,conjTranspose_add,conjTranspose_smul,T_star,conjTranspose_one,
      Complex.star_def,Complex.conj_ofReal]
  refine mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff.mpr ?_,h⟩
  rw [star_eq_conjTranspose,p,Matrix.mul_adjugate,h,one_smul]

lemma axis_turn_inv (l : Axis) (t : ℝ) : axisTurn l (-t) = (axisTurn l t)⁻¹ := by
  apply Subtype.ext
  rw [inv_adjugate]
  change pair (T l) _ _ = (pair (T l) _ _).adjugate
  rw [adj_pair,adj_zero_trace _ (T_trace ..)]
  simp [pair,c,b,denom,neg_div]

end


/-! ## Frame -/
section
open Matrix Half
open Torus.Vacuum.Forest (hit hit_self hit_off)
variable {l α : Axis} {s₁ s₂ : Bool}

def coordinate (X : Torus.Block) (l : Axis) := -(T l * X).trace.re/2

set_option maxHeartbeats 500000 in
lemma frame (X : Torus.Block) (h : X.trace = 0) (g : Xᴴ = -X) :
    ∑ l, (coordinate X l:ℂ) • T l = X := by
  rw [trace_fin_two] at h
  have p : X 1 1 = - X 0 0 := eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h)
  have v : X 1 0 = -conj (X 0 1) := by
    have w := congrArg (fun M : Torus.Block => M 1 0) g
    simp only [conjTranspose_apply,Complex.star_def,Matrix.neg_apply] at w
    rw [w,neg_neg]
  have u : (X 0 0).re = 0 := by
    have w := congrArg (fun M : Torus.Block => (M 0 0).re) g
    simp only [conjTranspose_apply,Complex.star_def,Complex.conj_re,Matrix.neg_apply,Complex.neg_re] at w
    linarith
  rw [Fin.sum_univ_three]
  ext a b : 1
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp only [coordinate,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two] <;>
    simp [T,p,v,Complex.mul_re,Complex.mul_im,u]

def color (x : Site N) (j l : Axis) (U : Field N) := coordinate (A x j U) l

lemma color_sum (x : Site N) (j l : Axis) (U : Field N) :
    color x j l U = (∑ z, vector (T l) (blades U x j z)) / 4 := by
  simp only [color,coordinate,A_sine,totalSine,Matrix.mul_smul,
    smul_eq_mul,Matrix.mul_sum,trace_smul,trace_sum,
    vector_sine _ (T_trace l),← sum_div,sum_neg_distrib,← Complex.re_sum]
  norm_num [Complex.mul_re]
  ring

end


/-! ## Channel -/
section
open Matrix Half
open Torus.Vacuum.Forest (hit hit_self hit_off)
variable {l α : Axis} {s₁ s₂ : Bool}

def componentForce (x : Site N) (i l : Axis) (U : Field N) :=
  ∑ z, vector (T l) (fan U x i z)
def contract (x : Site N) (i j : Axis) (U : Field N) :=
  ∑ z, vector (A x j U) (fan U x i z)

lemma contract_eq (x : Site N) (i j : Axis) (U : Field N) :
    ∑ l, color x j l U * componentForce x i l U = contract x i j U := by
  have h : ∑ l, (color x j l U:ℂ) • T l = A x j U := frame _ (A_trace ..) (A_star ..)
  simp only [componentForce,Finset.mul_sum]
  rw [sum_comm]
  unfold contract
  apply sum_congr rfl
  intro z _
  rw [vector,← h,Matrix.sum_mul,trace_sum,Complex.re_sum,← sum_neg_distrib,sum_div]
  exact sum_congr rfl fun l _ => by
    simp only [vector,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im]
    ring

lemma force_cont_chan (x : Site N) (i l : Axis) : Continuous (componentForce x i l) :=
  continuous_finsetSum _ fun z _ => vec_cont continuous_const (fan_cont x i z)

lemma color_cont (x : Site N) (j l : Axis) : Continuous (color x j l) := by
  rw [funext (color_sum x j l)]
  exact (continuous_finsetSum _ fun z _ =>
    vec_cont continuous_const (blade_cont x j z)).div_const _

lemma inv_vector (l : Axis) (P : SU) : vector (T l) P⁻¹ = -vector (T l) P := by
  rw [vector_sine _ (T_trace l),vector_sine _ (T_trace l),
    show leafSine P⁻¹ = -leafSine P by rw [leafSine,leafSine,inv_inv,neg_sub],
    Matrix.mul_neg,trace_neg,Complex.neg_re]
  ring

lemma comp_turn (l : Axis) (t : ℝ) (P : SU) :
    vector (T l) (axisTurn l t * P) =
      c 1 t * vector (T l) P + b 1 t * halfTrace P := by
  rw [vector,vector,halfTrace,show (axisTurn l t * P).val =
    pair (T l) (c 1 t) (b 1 t) * P.val from rfl,← Matrix.mul_assoc]
  simp only [pair,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,T_sq,
    Matrix.add_mul,Matrix.smul_mul,Matrix.neg_mul,Matrix.one_mul,trace_add,trace_smul,
    trace_neg,smul_eq_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,Complex.neg_re]
  ring

end


/-! ## Back -/
section
open Matrix Half
open Torus.Vacuum.Forest (hit hit_self hit_off)
variable {l α : Axis} {s₁ s₂ : Bool}

lemma behind (w : Regular N) (d : j ≠ i) (x : Site N) (s : Bool) :
    moveTo x j s - Pi.single i 1 ≠ x := by
  intro e
  have h : moveTo x j s i = x i := by
    cases s <;> simp [moveTo,Torus.step,d.symm]
  have v := congrFun (sub_eq_iff_eq_add.mp e) i
  rw [h,Pi.add_apply,Pi.single_eq_same] at v
  have z := (left_eq_add.mp v)
  have a := congrArg ZMod.val z
  have r : (1 : ℕ) < (N i).val := w i
  rw [ZMod.val_one_eq_one_mod,ZMod.val_zero,Nat.mod_eq_of_lt r] at a
  contradiction

lemma fixed_loop (w : Regular N) (d : j ≠ i) (x : Site N) (g : SU) (U : Field N)
    (s : Bool) : loopAt (hit (x,i) g U) x i j true s = loopAt U x i j true s := by
  have u (y : Site N) : (y,j) ≠ (x,i) := by simp [d]
  have v : (moveTo x j s - Pi.single i 1,i) ≠ (x,i) := by simp [behind w d x s]
  have a : (x - Pi.single i 1,i) ≠ (x,i) := by simp [not_back w x i]
  simp only [loopAt,link,hit_off (u _),if_true,hit_off v,hit_off a]

lemma fixed_next (w : Regular N) (x : Site N) (i : Axis) (g : SU) (U : Field N)
    (s : Bool) : blades (hit (x,i) g U) x (i+2) (true,s) = blades U x (i+2) (true,s) := by
  have p : i+2+1=i := by fin_cases i <;> decide
  have q : i+2+2=i+1 := by fin_cases i <;> decide
  have d : i+1 ≠ i := by fin_cases i <;> decide
  simp only [blades,p,q,Half.oriented,fixed_loop w d]

lemma fixed_prev (w : Regular N) (x : Site N) (i : Axis) (g : SU) (U : Field N)
    (s : Bool) : blades (hit (x,i) g U) x (i+1) (s,true) = blades U x (i+1) (s,true) := by
  have p : i+1+2=i := by fin_cases i <;> decide
  have q : i+1+1=i+2 := by fin_cases i <;> decide
  have d : i+2 ≠ i := by fin_cases i <;> decide
  simp only [blades,p,q,Half.oriented,swap_loop _ _ (i+2) i,fixed_loop w d]

end


/-! ## Side -/
section
open Matrix Half
open Torus.Vacuum.Forest (hit hit_self hit_off)
variable {l α : Axis} {s₁ s₂ : Bool}

abbrev Side := Option Bool

def perpendicular (i : Axis) : Side → Axis
  | none => i
  | some false => i+2
  | some true => i+1

lemma has_side (i j : Axis) : ∃ s : Side, perpendicular i s = j := by
  have h : j = i ∨ j = i+2 ∨ j = i+1 := by fin_cases i <;> fin_cases j <;> decide
  rcases h with v|v|v
  · exact ⟨none,v.symm⟩
  · exact ⟨some false,v.symm⟩
  exact ⟨some true,v.symm⟩

def stripe (g : SU → ℝ) (x : Site N) (i : Axis) (s : Side) (U : Field N) : ℝ :=
  match s with
  | none => 0
  | some d => (g (fan U x i (d,d)) - g (fan U x i (d,!d))) / 4

def front (x : Site N) (i l : Axis) := stripe (vector (T l)) x i
def flux (x : Site N) (i : Axis) := stripe halfTrace x i

def backPart (x : Site N) (i l : Axis) (s : Side) (U : Field N) :=
  color x (perpendicular i s) l U - front x i l s U

lemma back_next (x : Site N) (i l : Axis) (U : Field N) :
    backPart x i l (some false) U =
    (vector (T l) (blades U x (i+2) (true,false)) +
      vector (T l) (blades U x (i+2) (true,true))) / 4 := by
  simp only [backPart,color_sum,perpendicular,Corners,Fintype.sum_prod_type,Fintype.sum_bool,
    front,stripe,fan_next,orient,Bool.not_false,Bool.false_eq_true,if_false,if_true,inv_vector]
  ring

lemma back_prev (x : Site N) (i l : Axis) (U : Field N) :
    backPart x i l (some true) U =
    (vector (T l) (blades U x (i+1) (false,true)) +
      vector (T l) (blades U x (i+1) (true,true))) / 4 := by
  simp only [backPart,color_sum,perpendicular,Corners,Fintype.sum_prod_type,Fintype.sum_bool,
    front,stripe,fan_prev,orient,Bool.not_true,Bool.true_eq_false,if_false,if_true,inv_inv,inv_vector]
  ring

end


/-! ## Split -/
section
open Matrix Half
open Torus.Vacuum.Forest (hit hit_self hit_off)
variable {l α : Axis} {s₁ s₂ : Bool}

lemma rear_same (w : Regular N) (x : Site N) (i l : Axis) (s : Side) (g : SU)
    (U : Field N) : backPart x i l s (hit (x,i) g U) = backPart x i l s U := by
  rcases s with _|(_|_)
  · simp only [backPart,perpendicular,front,stripe,color_sum,hit_blade]
  · rw [back_next,back_next,fixed_next w,fixed_next w]
  rw [back_prev,back_prev,fixed_prev w,fixed_prev w]

lemma front_cont (x : Site N) (i l : Axis) (s : Side) : Continuous (front x i l s) := by
  cases s with
  | none => exact continuous_const
  | some d =>
    exact ((vec_cont (continuous_const (y:=T l)) (fan_cont x i (d,d))).sub
      (vec_cont continuous_const (fan_cont x i (d,!d)))).div_const 4

lemma flux_cont (x : Site N) (i : Axis) (s : Side) : Continuous (flux x i s) := by
  cases s with
  | none => exact continuous_const
  | some d =>
    exact ((continuous_half.comp (fan_cont x i (d,d))).sub
      (continuous_half.comp (fan_cont x i (d,!d)))).div_const _

lemma front_turn (w : Regular N) (x : Site N) (i l : Axis) (s : Side) (t : ℝ) (U : Field N) :
    front x i l s (hit (x,i) (axisTurn l t) U) =
      c 1 t * front x i l s U + b 1 t * flux x i s U := by
  have h (z) : fan (hit (x,i) (axisTurn l t) U) x i z = axisTurn l t * fan U x i z :=
    moved_loop w (cross_ne i z.1) _ _ _ _
  cases s <;> simp only [front,stripe,flux,h,comp_turn] <;> ring

lemma color_turn (w : Regular N) (x : Site N) (i l : Axis) (s : Side) (t : ℝ) (U : Field N) :
    color x (perpendicular i s) l (hit (x,i) (axisTurn l t) U) =
      backPart x i l s U + c 1 t * front x i l s U + b 1 t * flux x i s U := by
  have h := rear_same w x i l s (axisTurn l t) U
  unfold backPart at h ⊢
  rw [front_turn w] at h
  linarith

end


/-! ## Fixed -/
section
open Matrix Half
open Torus.Vacuum.Forest (hit hit_self hit_off)
variable {l α : Axis} {s₁ s₂ : Bool}

lemma fixed_loss (l : Axis) (t : ℝ) (P : SU) :
    loss (axisTurn l t * P) - loss P = (1 - c 1 t) * halfTrace P + b 1 t * vector (T l) P := by
  rw [loss,loss,halfTrace,halfTrace,
    show (axisTurn l t * P).val = pair (T l) (c 1 t) (b 1 t) * P.val from rfl]
  simp only [pair,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,trace_add,
    trace_smul,smul_eq_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    vector]
  ring

lemma fixed_action (w : Regular N) (x : Site N) (i l : Axis) (t : ℝ) (U : Field N) :
    energy (hit (x,i) (axisTurn l t) U) - energy U =
      (1 - c 1 t) * scalar x i U + b 1 t * componentForce x i l U := by
  rw [total_change w]
  simp only [fixed_loss,sum_add_distrib,← mul_sum,componentForce,scalar]

lemma fixed_gauge (w : Regular N) (β : ℝ) (x : Site N) (i l : Axis) (t : ℝ)
    (U : Field N) :
    gauge β (hit (x,i) (axisTurn l (-t)) U) = gauge β U *
      Real.exp (exponent β 1 (componentForce x i l U) (scalar x i U) t) := by
  rw [Torus.gauge,Torus.gauge,← Real.exp_add]
  congr 1
  rw [eq_add_of_sub_eq (fixed_action w x i l (-t) U)]
  have n := (pos_den (show (0:ℝ) ≤ 1 by norm_num) t).ne'
  simp only [exponent,c,b,neg_sq,show denom 1 (-t) = denom 1 t by simp [denom]]
  field_simp
  unfold denom
  ring

end


/-! ## Velocity -/
section
open Matrix Half
open Torus.Vacuum.Forest (hit hit_self hit_off)
variable {l α : Axis} {s₁ s₂ : Bool}

def orbitFactor (β f C P Q R t : ℝ) :=
  Real.exp (exponent β 1 f C t) * (P + sweep 1 1 Q R 1 t)

def orbitSpeed (β f C P Q R t : ℝ) :=
  Real.exp (exponent β 1 f C t) * rate β 1 f C t * (P + sweep 1 1 Q R 1 t) +
  Real.exp (exponent β 1 f C t) * slope 1 1 Q R 1 t

lemma orbit_diff (β f C P Q R t : ℝ) :
    HasDerivAt (orbitFactor β f C P Q R) (orbitSpeed β f C P Q R t) t :=
  (exp_diff β 1 f C t zero_le_one).exp.mul
    ((sweep_diff 1 1 Q R 1 t zero_le_one).const_add P)

lemma orbit_origin (β f C P Q R : ℝ) :
    orbitSpeed β f C P Q R 0 = β * f * (P+Q) - R := by
  norm_num [orbitSpeed,exponent,rate,sweep,slope,denom]
  ring

variable {f C P Q R : Field N → ℝ}

lemma orbit_con (β t : ℝ) (h : Continuous f) (c : Continuous C)
    (p : Continuous P) (q : Continuous Q) (r : Continuous R) :
    Continuous (fun U => orbitFactor β (f U) (C U) (P U) (Q U) (R U) t) := by
  unfold orbitFactor exponent sweep
  fun_prop

lemma speed_con (β : ℝ) (h : Continuous f) (c : Continuous C)
    (p : Continuous P) (q : Continuous Q) (r : Continuous R) :
    Continuous (fun z : ℝ × Field N =>
      orbitSpeed β (f z.2) (C z.2) (P z.2) (Q z.2) (R z.2) z.1) := by
  have v (t : ℝ) := (pos_den zero_le_one t).ne'
  have g : Continuous (fun z : ℝ × Field N => denom 1 z.1) := by unfold denom; fun_prop
  unfold orbitSpeed exponent sweep rate slope
  fun_prop (disch:=intro s; first | exact v _ | exact pow_ne_zero _ (v _))

end


/-! ## Polar -/
section
open Matrix Half
open Torus.Vacuum.Forest (hit hit_self hit_off)
variable {l α : Axis} {s₁ s₂ : Bool}

variable {P Q R : Field N → ℝ}

def polarizedSource (β : ℝ) (k : ℤ) (x : Site N) (i l : Axis) (P Q : Field N → ℝ)
    (F : Field N → ℂ) (t : ℝ) :=
  (∫ U, (gauge β U:ℂ) * F U * ((P U + Q U:ℝ):ℂ) *
    determinant k (hit (x,i) (axisTurn l t) U) ∂prior N) / Z N β k

def Transport (x : Site N) (i l : Axis) (P Q R : Field N → ℝ) :=
  ∀ (t : ℝ) (U : Field N), P (hit (x,i) (axisTurn l (-t)) U) +
    Q (hit (x,i) (axisTurn l (-t)) U) = P U + sweep 1 1 (Q U) (R U) 1 t

lemma polar_move (w : Regular N) (β : ℝ) (k : ℤ) (f : Continuous F) (o : Away x i F)
    (p : Continuous P) (q : Continuous Q) (b : Transport x i l P Q R) :
    polarizedSource β k x i l P Q F = fun t =>
      (∫ U, density β k U * F U * (orbitFactor β (componentForce x i l U) (scalar x i U)
        (P U) (Q U) (R U) t:ℂ) ∂prior N) / Z N β k := by
  funext t
  let A (U : Field N) := (gauge β U:ℂ) * F U * ((P U + Q U:ℝ):ℂ) *
    determinant k (hit (x,i) (axisTurn l t) U)
  have c : Continuous A := (((Complex.continuous_ofReal.comp
    (gauge_continuous β)).mul f).mul (Complex.continuous_ofReal.comp (p.add q))).mul
      ((determinant_continuous k).comp
        ((hit_cont (x,i)).comp (continuous_const.prodMk continuous_id)))
  unfold polarizedSource
  refine congrArg (fun y => y / Z N β k) ?_
  refine (fixed_turn (x,i) (axisTurn l (-t)) c).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with U
  dsimp only [A]
  rw [fixed_gauge w,o _ _,b,hit_twice,axis_turn_inv,mul_inv_cancel,hit_one]
  simp only [density,orbitFactor,Complex.ofReal_mul]
  ring

lemma polar_rate (w : Regular N) (β : ℝ) (k : ℤ) (f : Continuous F) (o : Away x i F)
    (p : Continuous P) (q : Continuous Q) (r : Continuous R) (b : Transport x i l P Q R) :
    HasDerivAt (polarizedSource β k x i l P Q F)
      (expectation β k (fun U => F U *
        (↑(β * componentForce x i l U * (P U + Q U) - R U):ℂ))) 0 := by
  have h := force_cont_chan x i l
  have c := scalar_cont x i
  have a : Continuous (fun U => density β k U * F U) := (density_continuous β k).mul f
  have v := compact_diff (f:=fun t U => density β k U * F U *
    (orbitFactor β (componentForce x i l U) (scalar x i U) (P U) (Q U) (R U) t:ℂ))
    (g:=fun t U => density β k U * F U *
      (orbitSpeed β (componentForce x i l U) (scalar x i U) (P U) (Q U) (R U) t:ℂ))
    (fun t => a.mul (Complex.continuous_ofReal.comp (orbit_con β t h c p q r)))
    ((a.comp (f:=fun z : ℝ × Field N => z.2) continuous_snd).mul
      (Complex.continuous_ofReal.comp (speed_con β h c p q r)))
    (fun U t => (orbit_diff β _ _ _ _ _ t).ofReal_comp.const_mul _) 0
  rw [polar_move w β k f o p q b]
  simpa only [expectation,orbit_origin,mul_assoc] using v.div_const (Z N β k)

end


/-! ## Triplet -/
section
open Matrix Half
open Torus.Vacuum.Forest (hit hit_self hit_off)
variable {l α : Axis} {s₁ s₂ : Bool}

def rearWeight (d : ℝ) (x : Site N) (i l : Axis) (s : Side) (U : Field N) :=
  d * backPart x i l s U

def faceWeight (v : ℝ) (x : Site N) (i l : Axis) (s : Side) (U : Field N) :=
  v * front x i l s U

def perColor (β : ℝ) (k : ℤ) (x : Site N) (i : Axis) (s : Side) (d v : ℝ) (l : Axis) :=
  polarizedSource β k x i l (rearWeight d x i l s) (faceWeight v x i l s)

def tick (β : ℝ) (x : Site N) (i : Axis) (s : Side) (d v : ℝ) (l : Axis) (U : Field N) :=
  β * componentForce x i l U * (rearWeight d x i l s U + faceWeight v x i l s U) -
    v * flux x i s U

lemma rear_cont (d : ℝ) (x : Site N) (i l : Axis) (s : Side) :
    Continuous (rearWeight d x i l s) :=
  continuous_const.mul ((color_cont ..).sub (front_cont ..))

lemma face_cont (v : ℝ) (x : Site N) (i l : Axis) (s : Side) :
    Continuous (faceWeight v x i l s) :=
  continuous_const.mul (front_cont ..)

lemma tick_cont (β : ℝ) (x : Site N) (i : Axis) (s : Side) (d v : ℝ) (l : Axis) :
    Continuous (tick β x i s d v l) :=
  ((continuous_const.mul (force_cont_chan ..)).mul
    ((rear_cont ..).add (face_cont ..))).sub (continuous_const.mul (flux_cont ..))

lemma channel_rate (w : Regular N) (β : ℝ) (k : ℤ) (f : Continuous F) (o : Away x i F)
    (s : Side) (d v : ℝ) (l : Axis) :
    HasDerivAt (perColor β k x i s d v l F)
      (expectation β k (fun U => F U * (tick β x i s d v l U:ℂ))) 0 := by
  refine polar_rate w β k f o (rear_cont ..) (face_cont ..)
    (R:=fun U => v * flux x i s U) (continuous_const.mul (flux_cont ..)) ?_
  intro t U
  rw [rearWeight,faceWeight,rearWeight,faceWeight,front_turn w,rear_same w]
  simp only [sweep,c,b,show denom 1 (-t) = denom 1 t by simp [denom],neg_sq]
  ring

end


/-! ## Nine -/
section
open Matrix Half
open Torus.Vacuum.Forest (hit hit_self hit_off)
variable {l α : Axis} {s₁ s₂ : Bool}

def coupledSource (β : ℝ) (k : ℤ) (x : Site N) (i : Axis) (s : Side)
    (d v : ℝ) (F : Field N → ℂ) (t : ℝ) :=
  ∑ l, perColor β k x i s d v l F t

def forcePart (x : Site N) (i : Axis) (s : Side) (d v : ℝ) (U : Field N) :=
  ∑ l, (d * backPart x i l s U + v * front x i l s U) * componentForce x i l U

lemma force_full (x : Site N) (i : Axis) (s : Side) (U : Field N) :
    forcePart x i s 1 1 U = contract x i (perpendicular i s) U := by
  simp only [forcePart,backPart,one_mul,sub_add_cancel,contract_eq]

lemma nine_ward (w : Regular N) (β : ℝ) (k : ℤ) (f : Continuous F) (o : Away x i F)
    (s : Side) (d v : ℝ) :
    HasDerivAt (coupledSource β k x i s d v F)
      (expectation β k (fun U => F U *
        (↑(β * forcePart x i s d v U - 3*v*flux x i s U):ℂ))) 0 := by
  let L (l : Axis) (U : Field N) := F U * (tick β x i s d v l U:ℂ)
  have c (l) : Continuous (L l) := f.mul (Complex.continuous_ofReal.comp (tick_cont ..))
  have h := HasDerivAt.fun_sum (A:=fun l => perColor β k x i s d v l F)
    (u:=univ) (A':=fun l => expectation β k (L l)) (fun l _ => channel_rate w β k f o s d v l)
  rw [LinkRP.sum_mean _ _ L c] at h
  have e (U : Field N) : (∑ l, L l U) =
      F U * (↑(β * forcePart x i s d v U - 3*v*flux x i s U):ℂ) := by
    simp only [L,← mul_sum,← Complex.ofReal_sum]
    refine congrArg (fun y : ℝ => F U * (y:ℂ)) ?_
    simp only [tick,sum_sub_distrib,sum_const,card_univ,Torus.Axis,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_ofNat,forcePart,rearWeight,faceWeight,Finset.mul_sum]
    rw [mul_assoc (3:ℝ)]
    exact congrArg (fun y => y - 3 * (v * flux x i s U)) (sum_congr rfl fun l _ => by ring)
  simp_rw [e] at h
  exact h

theorem all_axes (w : Regular N) (β : ℝ) (k : ℤ) (f : Continuous F) (o : Away x i F)
    (s : Side) :
    HasDerivAt (coupledSource β k x i s 1 1 F)
      (expectation β k (fun U => F U *
        (↑(β * contract x i (perpendicular i s) U - 3*flux x i s U):ℂ))) 0 := by
  simpa only [force_full,mul_one] using nine_ward w β k f o s 1 1

theorem rear_ward (w : Regular N) (β : ℝ) (k : ℤ) (f : Continuous F) (o : Away x i F)
    (side : Bool) :
    HasDerivAt (coupledSource β k x i (some side) 2 0 F)
      (expectation β k (fun U => F U * (↑(β * forcePart x i (some side) 2 0 U):ℂ))) 0 := by
  simpa only [mul_zero,zero_mul,sub_zero] using nine_ward w β k f o (some side) 2 0

end


/-! ## FixedBand -/
section
open Torus.Vacuum.Forest (hit hit_self hit_off)

def kick (x : Site N) (i α : Axis) (t : ℝ) (U : Field N) := hit (x,i) (axisTurn α t) U
def shield (t : ℝ) : ℂ := ↑(denom 1 t)

lemma shield_poly : Poly 2 shield := by
  refine ((poly_const 4 2).add (poly_t.pow 2)).equiv ?_
  intro t
  simp [shield,denom]

lemma kick_color (x : Site N) (i α : Axis) (U : Field N) (e : Site N × Axis) (l l' : Color) :
    Poly 2 (fun t => shield t * (kick x i α t U e).val l l') := by
  by_cases z : e = (x,i)
  · subst e
    let M := (U (x,i)).val
    let D := T α * M
    refine (((poly_const 4 2).sub ((poly_t.pow 2).scale ((1:ℝ)))).scale (M l l') |>.add
      ((poly_t.weaken (by decide : 1 ≤ 2)).scale (4 * D l l'))).equiv ?_
    intro t
    have v : (↑(denom ((1:ℝ)) t) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pos_den (zero_le_one) _).ne'
    simp only [M,D,shield,kick,hit_self,Submonoid.coe_mul,axisTurn,pair,add_mul,
      Matrix.smul_mul,one_mul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      c,b,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_pow,
      Complex.ofReal_mul,Complex.ofReal_ofNat]
    field_simp
    simp
  · simp only [kick,hit_off z]
    exact (shield_poly).mul (poly_const _ 0)

lemma kick_shift (x : Site N) (i α : Axis) (U : Field N) (j : Axis) (a b : State N) :
    Poly 2 (fun t => shield t * Torus.shift (kick x i α t U) j a.1 b.1 a.2.1 b.2.1) := by
  by_cases z : step a.1 j = b.1
  · simp only [Torus.shift,if_pos z,mul_left_comm (shield _) (seam _ _)]
    exact (kick_color ..).scale _
  · simp only [Torus.shift,if_neg z,mul_zero]
    exact poly_const _ _

lemma kick_hop (x : Site N) (i α : Axis) (U : Field N) (j : Axis) (a b : State N) :
    Poly 2 (fun t => shield t * Torus.hop (kick x i α t U) j a b) := by
  have v (t : ℝ) : star (shield t) = shield t := Complex.conj_ofReal _
  refine (((kick_shift x i α U j a b).scale ((1-gamma j) a.2.2 b.2.2/2)).add
    ((kick_shift x i α U j b a).starred.scale ((1+gamma j) a.2.2 b.2.2/2))).equiv ?_
  intro t
  rw [Torus.hop,star_mul,v]
  ring

lemma kick_dirac (x : Site N) (i α : Axis) (U : Field N) (a b : State N) :
    Poly 2 (fun t => shield t * dirac (kick x i α t U) a b) := by
  simp only [dirac,Matrix.of_apply,mul_sub,Finset.mul_sum]
  exact ((shield_poly).mul (poly_const _ 0)).sub
    (poly_sum (v:=fun j t => shield t * Torus.hop (kick x i α t U) j a b) univ
      (fun j => kick_hop x i α U j a b))

lemma kick_outside {α : Axis} {a : State N} (h : a.1 ≠ x) (z : a.1 ≠ step x i) (U : Field N) (t : ℝ)
    (j : Axis) (b : State N) :
    Torus.hop (kick x i α t U) j a b = Torus.hop U j a b := by
  have u : (a.1,j) ≠ (x,i) := by simp [h]
  unfold Torus.hop Torus.shift kick
  rw [hit_off u]
  by_cases e : (b.1,j) = (x,i)
  · obtain ⟨l,r⟩ := Prod.mk.inj e
    have v : step b.1 j ≠ a.1 := by rw [l,r]; exact Ne.symm z
    simp only [if_neg v]
  rw [hit_off e]

end


/-! ## FixedDegree -/
section
open Torus.Vacuum.Forest (hit hit_self hit_off)
lemma kick_row (w : Regular N) (x : Site N) (i α : Axis) (U : Field N) (a b : State N) :
    Poly (2 * charge x i a)
      (fun t => shield t ^ charge x i a * dirac (kick x i α t U) a b) := by
  by_cases h : a.1 = x
  · simp only [charge,h,if_true,if_neg (not_step w x i).symm,add_zero,mul_one,pow_one]
    exact kick_dirac ..
  by_cases v : a.1 = step x i
  · simp only [charge,if_neg h,if_pos v,zero_add,mul_one,pow_one]
    exact kick_dirac ..
  simp only [charge,if_neg h,if_neg v,add_zero,mul_zero,pow_zero,one_mul,
    dirac,Matrix.of_apply,kick_outside h v]
  exact poly_const _ _

lemma kick_perm (w : Regular N) (x : Site N) (i α : Axis) (U : Field N)
    (σ : Equiv.Perm (State N)) :
    Poly 16 (fun t => shield t ^ 8 * ∏ a, dirac (kick x i α t U) (σ a) a) := by
  have h : ∑ a, charge x i (σ a) = 8 := (Equiv.sum_comp σ (charge x i)).trans (eight x i)
  have v := poly_prod (v:=fun a t => shield t ^ charge x i (σ a) *
    dirac (kick x i α t U) (σ a) a) univ (fun a => 2*charge x i (σ a))
      (fun a => kick_row w x i α U (σ a) a)
  simp only [← mul_sum,h,prod_mul_distrib,Finset.prod_pow_eq_pow_sum] at v
  exact v

lemma kick_det (w : Regular N) (x : Site N) (i α : Axis) (U : Field N) :
    Poly 16 (fun t => shield t ^ 8 * (dirac (kick x i α t U)).det) := by
  simp only [Matrix.det_apply',mul_sum,mul_left_comm (shield _ ^ 8) (Int.cast _)]
  apply poly_sum (v:=fun σ t => (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ) *
    (shield t ^ 8 * ∏ a, dirac (kick x i α t U) (σ a) a))
  exact fun σ => (kick_perm w x i α U σ).scale _

def pad (t : ℝ) := shield t / 4

def kicked (k : ℤ) (x : Site N) (i α : Axis) (t : ℝ) (U : Field N) :=
  pad t ^ (8 * k.natAbs) * determinant k (kick x i α t U)

/-- Eight affected rows, total degree at most sixteen per flavor. -/
theorem kick_degree (w : Regular N) (k : ℤ) (x : Site N) (i α : Axis) (U : Field N) :
    Poly (16 * k.natAbs) (fun t => kicked k x i α t U) := by
  have l : Poly 16 (fun t => shield t ^ 8 *
      (if k < 0 then star (dirac (kick x i α t U)).det else (dirac (kick x i α t U)).det)) := by
    split_ifs
    · refine (kick_det w x i α U).starred.equiv ?_
      intro t
      rw [star_mul,star_pow,show star (shield t) = shield t from Complex.conj_ofReal _,mul_comm]
    exact kick_det w x i α U
  rw [Nat.mul_comm]
  refine ((l.pow k.natAbs).scale ((4:ℂ)⁻¹ ^ (8*k.natAbs))).equiv ?_
  intro t
  simp only [kicked,pad,determinant,div_eq_mul_inv,mul_pow,pow_mul]
  ring

end


/-! ## Project -/
section
open Matrix Half
open Torus.Vacuum.Forest (hit hit_self hit_off)
variable {l α : Axis} {s₁ s₂ : Bool}

lemma fixed_projection (w : Regular N) (k : ℤ) (x : Site N) (i α : Axis)
    (f : Continuous F) (Z₀ : ℂ) {z : SlotsAt k → ℝ} (e : Function.Injective z) (t : ℝ) :
    let L := fun u => pad u ^ (8*k.natAbs) *
      ((∫ U, F U * determinant k (kick x i α u U) ∂prior N) / Z₀)
    L t = ∑ j, L (z j) * (li z j).eval (t:ℂ) := by
  let B (s : ℝ) (U : Field N) := F U * kicked k x i α s U
  have q (u : ℝ) : pad u ^ (8*k.natAbs) *
      ((∫ U, F U * determinant k (kick x i α u U) ∂prior N) / Z₀) =
        (∫ U, B u U ∂prior N) / Z₀ := by
    rw [← mul_div_assoc,← integral_const_mul]
    refine congrArg (fun y => y / Z₀) (integral_congr_ae ?_)
    filter_upwards with U
    unfold B kicked
    ring
  have p : B t = fun U => ∑ j, B (z j) U * (li z j).eval (t:ℂ) := by
    funext U
    exact sample_poly ((kick_degree w k x i α U).scale (F U)) e t
  have a (j) (_ : j ∈ univ) : Integrable
      (fun U => B (z j) U * (li z j).eval (t:ℂ)) (prior N) := by
    have b : Continuous (kick x i α (z j)) :=
      (hit_cont _).comp (continuous_const.prodMk continuous_id)
    have g : Continuous (B (z j)) :=
      f.mul (continuous_const.mul ((determinant_continuous k).comp b))
    exact (g.mul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  dsimp only
  simp_rw [q]
  rw [p,integral_finsetSum _ a,Finset.sum_div]
  exact sum_congr rfl fun j _ => by rw [integral_mul_const,← div_mul_eq_mul_div]

end


/-! ## Linear -/
section
open Matrix Half
open Torus.Vacuum.Forest (hit hit_self hit_off)
variable {l α : Axis} {s₁ s₂ : Bool}

def completeSample (β : ℝ) (k : ℤ) (x : Site N) (i : Axis) (s : Side)
    (d v : ℝ) (F : Field N → ℂ) (t : ℝ) :=
  pad t ^ (8*k.natAbs) * coupledSource β k x i s d v F t

lemma complete_expand (w : Regular N) (β : ℝ) (k : ℤ) (x : Site N) (i : Axis)
    (s : Side) (d v : ℝ) (f : Continuous F)
    {z : SlotsAt k → ℝ} (e : Function.Injective z) (t : ℝ) :
    completeSample β k x i s d v F t =
      ∑ j, completeSample β k x i s d v F (z j) * (li z j).eval (t:ℂ) := by
  simp only [completeSample,coupledSource,Finset.mul_sum,Finset.sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro l _
  have a : Continuous (fun U => (gauge β U:ℂ) * F U *
      ((rearWeight d x i l s U + faceWeight v x i l s U:ℝ):ℂ)) :=
    ((Complex.continuous_ofReal.comp (gauge_continuous β)).mul f).mul
      (Complex.continuous_ofReal.comp ((rear_cont ..).add (face_cont ..)))
  exact fixed_projection w k x i l a (Z N β k) e t

lemma pad_origin (m : ℕ) : HasDerivAt (fun t => pad t ^ m) 0 0 := by
  have h : HasDerivAt pad 0 0 := by
    have v := ((((hasDerivAt_id' (0:ℝ)).pow 2).const_mul 1).const_add 4).ofReal_comp.div_const
      (4:ℂ)
    unfold pad shield denom
    convert v using 1 <;> first | rfl | norm_num
  simpa only [mul_zero] using h.fun_pow m

def finiteResponse (β : ℝ) (k : ℤ) (x : Site N) (i : Axis) (s : Side)
    (d v : ℝ) (F : Field N → ℂ) (z : SlotsAt k → ℝ) :=
  ∑ j, completeSample β k x i s d v F (z j) * fee z j

theorem finite_response (w : Regular N) (β : ℝ) (k : ℤ) (f : Continuous F)
    (o : Away x i F) (s : Side) (d v : ℝ)
    {z : SlotsAt k → ℝ} (e : Function.Injective z) :
    finiteResponse β k x i s d v F z =
      expectation β k (fun U => F U *
        (↑(β * forcePart x i s d v U - 3*v*flux x i s U):ℂ)) := by
  have h : HasDerivAt (completeSample β k x i s d v F)
      (finiteResponse β k x i s d v F z) 0 := by
    rw [funext (complete_expand w β k x i s d v f e)]
    exact sample_rate z (fun j => completeSample β k x i s d v F (z j))
  have u := (pad_origin (8*k.natAbs)).fun_mul (nine_ward w β k f o s d v)
  have y : pad 0 = 1 := by norm_num [pad,shield,denom]
  rw [y,one_pow,zero_mul,one_mul,zero_add] at u
  exact h.unique u

end


/-! ## Cost -/
section
open Matrix Half
open Torus.Vacuum.Forest (hit hit_self hit_off)
variable {l α : Axis} {s₁ s₂ : Bool}

lemma proj_cost (l : Axis) (P : SU) : vector (T l) P ^ 2 ≤ 2 * loss P := by
  let v := vector (T l) P
  have h := (loss_range (axisTurn l (-v) * P)).1
  have a := fixed_loss l (-v) P
  have p : 0 < denom 1 (-v) := pos_den zero_le_one _
  rw [sub_eq_iff_eq_add] at a
  rw [a] at h
  change 0 ≤ (1-c 1 (-v)) * halfTrace P + b 1 (-v) * v + loss P at h
  unfold c b at h
  field_simp at h
  unfold denom loss at h
  change v^2 ≤ 2 * loss P
  unfold loss
  have r : 0 ≤ v^2 * (1-halfTrace P) := mul_nonneg (sq_nonneg _) (loss_range P).1
  linarith only [r,h]

lemma proj_size (l : Axis) {P : SU} (w : loss P ≤ s) :
    |vector (T l) P| ≤ Real.sqrt (2*s) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((proj_cost l P).trans (by linarith))

lemma component_size (i l : Axis) (a : ∀ j z, loss (blades U x j z) ≤ s) :
    |componentForce x i l U| ≤ 4 * Real.sqrt (2*s) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (z : Corners) : loss (fan U x i z) ≤ s := by
    obtain ⟨j,t,e⟩ := fan_origin U x i z
    exact e.le.trans (a j t)
  exact (sum_le_sum (fun z _ => proj_size l (h z))).trans_eq (by norm_num [Corners])

lemma color_size (j l : Axis) (a : ∀ j z, loss (blades U x j z) ≤ s) :
    |color x j l U| ≤ Real.sqrt (2*s) := by
  rw [color_sum,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),div_le_iff₀ (by norm_num : (0:ℝ)<4)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (sum_le_sum (fun z _ => proj_size l (a j z))).trans_eq (by norm_num [Corners]; ring)

end


/-! ## RearCost -/
section
open Matrix Half
open Torus.Vacuum.Forest (hit hit_self hit_off)
variable {l α : Axis} {s₁ s₂ : Bool}

variable {v h : ℝ}

lemma front_size (i l : Axis) (u : Side) (a : ∀ j z, loss (blades U x j z) ≤ s) :
    |front x i l u U| ≤ Real.sqrt (2*s) := by
  cases u with
  | none => simp [front,stripe]
  | some t =>
    have h (z : Corners) : loss (fan U x i z) ≤ s := by
      obtain ⟨j,r,e⟩ := fan_origin U x i z
      exact e.le.trans (a j r)
    have b := proj_size l (h (t,t))
    have c := proj_size l (h (t,!t))
    rw [front,stripe,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
    refine (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add b c)) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
    linarith only [Real.sqrt_nonneg (2*s)]

lemma flux_size (i : Axis) (u : Side) (a : ∀ j z, loss (blades U x j z) ≤ s) :
    |flux x i u U| ≤ s/4 := by
  have h (z : Corners) : loss (fan U x i z) ≤ s := by
    obtain ⟨j,r,e⟩ := fan_origin U x i z
    exact e.le.trans (a j r)
  cases u with
  | none =>
    have b := (loss_range _).1.trans (h (false,false))
    simp only [flux,stripe,abs_zero]
    positivity
  | some t =>
    rw [flux,stripe,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [abs_le]
    have b (z : Corners) := And.intro (loss_range (fan U x i z)).1 (h z)
    have r := b (t,t)
    have l := b (t,!t)
    unfold loss at r l
    constructor <;> linarith

lemma force_cost (i : Axis) (u : Side) (a : ∀ j z, loss (blades U x j z) ≤ s)
    (b : |h| ≤ 2) (c : |v| ≤ 2) : |forcePart x i u h v U| ≤ 144*s := by
  have d : 0 ≤ s := (loss_range _).1.trans (a i (false,false))
  have p (l) : |h * backPart x i l u U + v * front x i l u U| ≤ 6 * Real.sqrt (2*s) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have r := front_size i l u a
    have q := (abs_sub _ _).trans (add_le_add (color_size (perpendicular i u) l a) r)
    exact (add_le_add (mul_le_mul b q (abs_nonneg _) (by norm_num))
      (mul_le_mul c r (abs_nonneg _) (by norm_num))).trans_eq (by ring)
  rw [forcePart]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul]
  refine (sum_le_sum (fun l _ => mul_le_mul (p l) (component_size i l a)
    (abs_nonneg _) (by positivity))).trans_eq ?_
  simp only [sum_const,card_univ,Torus.Axis,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  nlinarith only [Real.sq_sqrt (show 0 ≤ 2*s by positivity)]

end


/-! ## Bundle -/
section
open Matrix Half
open Torus.Vacuum.Forest (hit hit_self hit_off)
variable {l α : Axis} {s₁ s₂ : Bool}

/-- General raw linear measurement. The fifth component can also measure the
divergence term alone in units β. -/
structure ChannelData where
  dir : Axis
  side : Side
  rear : ℝ
  head : ℝ
  adjust : ℝ
  rear_cap : |rear| ≤ 2
  head_cap : |head| ≤ 2
  adjust_cap : |adjust| ≤ 6

def smallSignal (x : Site N) (p : ChannelData) (U : Field N) : ℝ :=
  forcePart x p.dir p.side p.rear p.head U - p.adjust * flux x p.dir p.side U

lemma signal_cost (p : ChannelData) (a : ∀ j z, loss (blades U x j z) ≤ s) :
    |smallSignal x p U| ≤ 150*s := by
  have v : 0 ≤ s := (loss_range _).1.trans (a 0 (false,false))
  rw [smallSignal]
  refine (abs_sub _ _).trans ((add_le_add
    (force_cost p.dir p.side a p.rear_cap p.head_cap) (show |p.adjust * flux x p.dir p.side U| ≤ 6*(s/4) from ?_)).trans ?_)
  · rw [abs_mul]
    exact mul_le_mul p.adjust_cap (flux_size _ _ a) (abs_nonneg _) (by norm_num)
  linarith only [v]

lemma signal_cont (x : Site N) (p : ChannelData) : Continuous (smallSignal x p) := by
  unfold smallSignal forcePart
  refine Continuous.sub (continuous_finsetSum _ fun l _ =>
    Continuous.mul ?_ (force_cont_chan ..)) (continuous_const.mul (flux_cont ..))
  exact (rear_cont ..).add (face_cont ..)

lemma signal_dep (e : ∀ j z, blades U x j z = blades V y j z) (p : ChannelData) :
    smallSignal x p U = smallSignal y p V := by
  have h := fan_lift (A:=fun _ : Unit => U) (B:=fun _ => V) (x:=x) (y:=y)
    (fun _ => e) () p.dir
  simp only [smallSignal,forcePart,backPart,color_sum,front,flux,componentForce,
    funext (e _),h]
  cases p.side <;> simp only [stripe,h]

end


/-! ## LinearHeat -/
section
def chip (x : Site N) (p : ChannelData) (U : Field N) := (smallSignal x p U:ℂ) / 300

lemma chip_heat (w : Wide N) (p : ChannelData) : HeatFactor (chip (pivot N) p) := by
  have c (U : Field N) : ‖chip (pivot N) p U‖ = |smallSignal (pivot N) p U| / 300 := by
    simp [chip,Real.norm_eq_abs]
  refine ⟨⟨((Complex.continuous_ofReal.comp
    (signal_cont (pivot N) p)).div_const _).measurable,fun U => ?_,fun U V e => ?_⟩,fun U => ?_⟩
  · rw [c]
    linarith only [signal_cost (x:=pivot N) (U:=U) (s:=2) p (fun _ _ => (loss_range _).2)]
  · have h : Unpaired.inner (Chart.input U) = Unpaired.inner (Chart.input V) := by
      funext z
      refine e _ _ fun d => ?_
      change (((z.1.2 d).val : ZMod (N d).val)).val < 7
      rw [ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans_lt (z.1.2 d).isLt
    rw [chip,chip,signal_dep (x:=pivot N) (y:=pivot N) (U:=U) (V:=V) ?_ p]
    intro j z
    rw [tile_blade w U,tile_blade w V,h]
  · rw [c]
    linarith only [signal_cost p (blade_cost U),cost_pos 6 U]

lemma chip_slide (x : Site N) (p : ChannelData) (U : Field N) :
    chip (pivot N) p (slide (x-pivot N) U) = chip x p U := by
  have v : addr (x-pivot N) (pivot N) = x := by
    change pivot N + (x-pivot N) = x
    abel
  have e (j z) : blades (slide (x-pivot N) U) (pivot N) j z = blades U x j z := by
    simp only [blades,leaf,path_slide,face_slide,addr_back,v]
  rw [chip,chip,signal_dep e]

lemma chip_word (w : Wide N) (x : Fin n → Site N) (p : Fin n → ChannelData)
    (S : Finset (Fin n)) :
    Heated S.card (fun U => ∏ j ∈ S, chip (x j) (p j) U) := by
  induction S using Finset.induction_on with
  | empty => simpa using (Heated.empty (N:=N))
  | @insert i S e ih =>
    have h := ih.insert (x i) (chip_heat w (p i))
    simp only [chip_slide,prod_insert e,card_insert_of_notMem e] at h ⊢
    exact h

end


/-! ## AllRaw -/
section
def linearMark (β : ℝ) (x : Site N) (p : ChannelData) (U : Field N) :=
  (β:ℂ) * smallSignal x p U

lemma mark_rate {B : ℝ} (w : Wide N) (p₀ : Products β k N d B) (a : 0 < β)
    (r : 0 < d) (h : n ≤ d) (x : Fin n → Site N) (p : Fin n → ChannelData) :
    ‖expectation β k (fun U => ∏ j, linearMark β (x j) (p j) U)‖ ≤
      300^n * (heatFee d ^ n * baseBound d B) := by
  have e := chip_word w x p univ
  rw [card_univ,Fintype.card_fin] at e
  have y (x : Site N) (p : ChannelData) (U : Field N) :
      linearMark β x p U = (300:ℂ)*(β:ℂ)*chip x p U := by
    rw [linearMark,chip]; ring
  simp only [y,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [expect_factor,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_of_nonneg a.le,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_left (e.bound p₀ a r h) (pow_nonneg a.le _)).trans_eq ?_
  rw [← mul_assoc,← mul_pow,mul_div_cancel₀ _ a.ne']

theorem all_linear (k : ℤ) (h : L ∈ sizes) (n : ℕ) :
    ∃ C : ℝ, ∀ᶠ o : Mesh 1 in approach thermalNode L, ∀ (x : Fin n → Site o.sides)
      (p : Fin n → ChannelData), ‖expectation (beta 1 o.a) k
        (fun U => ∏ j, linearMark (beta 1 o.a) (x j) (p j) U)‖ ≤ C := by
  obtain ⟨B,_,b⟩ := all_products k h (Nat.succ_pos n)
  refine ⟨300^n * (heatFee (n+1) ^ n * baseBound (n+1) B),?_⟩
  filter_upwards [b,wide_eventually h] with o e w
  exact mark_rate w e (beta_pos o) (Nat.succ_pos _) (Nat.le_succ _)

def classic (h : 1 ≤ β) (i : Axis) (s : Side) : ChannelData where
  dir := i
  side := s
  rear := 1
  head := 1
  adjust := 3/β
  rear_cap := by norm_num
  head_cap := by norm_num
  adjust_cap := by
    have a : 0 < β := by linarith
    rw [abs_of_pos (by positivity),div_le_iff₀ a]
    linarith

def opposite (i : Axis) (f : Bool) : ChannelData :=
  ⟨i,some f,2,0,0,by norm_num,by norm_num,by norm_num⟩

lemma classic_value (a : 1 ≤ β) (x : Site N) (i : Axis) (s : Side) (U : Field N) :
    linearMark β x (classic a i s) U =
      (↑(β * contract x i (perpendicular i s) U - 3*flux x i s U):ℂ) := by
  simp only [linearMark,smallSignal,classic,force_full,← Complex.ofReal_mul]
  congr 1
  have b : 0 < β := by linarith
  field_simp

lemma opposite_value (β : ℝ) (x : Site N) (i : Axis) (f : Bool) (U : Field N) :
    linearMark β x (opposite i f) U =
      (↑(β * forcePart x i (some f) 2 0 U):ℂ) := by
  simp [linearMark,opposite,smallSignal]

end


/-! ## Divergence -/
section
/-- Fix i. The Boolean chooses the other direction of a face.
The sign records which cyclic order gives the observed clover. -/
def faceDefect (i : Axis) (f : Bool) (U : Field N) (x : Site N) :=
  loss (face U x i (cross i f))

def hand (f : Bool) : ℝ := if f then -1 else 1

lemma by_parts (x : Site N) (i : Axis) (f : Bool) (U : Field N) :
    flux x i (some f) U = hand f *
      (faceDefect i f U (x - Pi.single (cross i f) 1) - faceDefect i f U x) / 4 := by
  have h (s : Bool) : halfTrace (fan U x i (f,s)) =
      1 - faceDefect i f U (back x (cross i f) s) := by
    have a := loop_loss x i (cross i f) U s
    unfold loss at a
    unfold fan faceDefect loss
    linarith
  cases f <;> simp only [flux,stripe,hand,h,back,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,if_true,if_false] <;> ring

theorem sum_flux (i : Axis) (f : Bool) (U : Field N) (v : Site N → ℝ) :
    ∑ x, v x * flux x i (some f) U =
      hand f / 4 * ∑ x, (v (step x (cross i f)) - v x) * faceDefect i f U x := by
  let j := cross i f
  have h : ∑ x, v x * faceDefect i f U (x - Pi.single j 1) =
      ∑ x, v (step x j) * faceDefect i f U x := by
    symm
    refine Fintype.sum_equiv (addr (Pi.single j 1)) _ _ fun x => ?_
    change v (x + Pi.single j 1) * _ = v (x + Pi.single j 1) *
      faceDefect i f U (x + Pi.single j 1 - Pi.single j 1)
    rw [add_sub_cancel_right]
  have t (x) : v x * flux x i (some f) U = hand f / 4 *
      (v x * faceDefect i f U (x - Pi.single j 1) - v x * faceDefect i f U x) := by
    rw [by_parts]
    unfold j
    ring
  simp only [t,← Finset.mul_sum,sum_sub_distrib,h,sub_mul]
  rfl

theorem zero_mode (i : Axis) (f : Bool) (U : Field N) (v : Site N → ℝ)
    (h : ∀ x, v (step x (cross i f)) = v x) :
    ∑ x, v x * flux x i (some f) U = 0 := by
  simp [sum_flux i f U v,h]

lemma defect_cont (i : Axis) (f : Bool) (x : Site N) :
    Continuous (fun U : Field N => (faceDefect i f U x:ℂ)) :=
  Complex.continuous_ofReal.comp
    (continuous_const.sub (continuous_half.comp (face_continuous _ _ _)))

lemma defect_mean (β : ℝ) (k : ℤ) (i : Axis) (f : Bool) (x y : Site N) :
    expectation β k (fun U => (faceDefect i f U x:ℂ)) =
    expectation β k (fun U => (faceDefect i f U y:ℂ)) := by
  have e : addr (y-x) x = y := by change x+(y-x)=y; abel
  rw [same_expectation (slide_law (y-x)) (fun U => density_slide _ U β k) _ (defect_cont ..)]
  simp only [faceDefect,face_slide,e]

theorem zero_flux_mean (β : ℝ) (k : ℤ) (x : Site N) (i : Axis) (s : Side) :
    expectation β k (fun U => (flux x i s U:ℂ)) = 0 := by
  cases s with
  | none => simp [flux,stripe,expectation]
  | some d =>
    have t := defect_mean β k i d (x - Pi.single (cross i d) 1) x
    simp only [by_parts,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_mul]
    rw [expect_div,expect_factor,← lin_sub β k (defect_cont ..) (defect_cont ..),t]
    simp

end


/-! ## Average -/
section
lemma contract_cont (x : Site N) (i j : Axis) : Continuous (contract x i j) :=
  continuous_finsetSum _ fun z _ => vec_cont (A_cont _ _) (fan_cont _ _ z)

/-- The divergence vanishes for a probe averaged along the remaining direction.
The spectator may touch links outside the support of the probe. -/
theorem averaged_current (w : Regular N) (β : ℝ) (k : ℤ) (i : Axis) (s : Bool)
    (v : Site N → ℝ) (invar : ∀ x, v (step x (cross i s)) = v x)
    (f : Continuous F) (o : ∀ x, v x ≠ 0 → Away x i F)
    {z : SlotsAt k → ℝ} (e : Function.Injective z) :
    ∑ x, (v x:ℂ) * finiteResponse β k x i (some s) 1 1 F z =
      expectation β k (fun U => F U * (↑(β * ∑ x,
        v x * contract x i (perpendicular i (some s)) U):ℂ)) := by
  let j := perpendicular i (some s)
  let A (x : Site N) (U : Field N) :=
    (v x:ℂ) * (F U * (↑(β * contract x i j U - 3*flux x i (some s) U):ℂ))
  have c (x) : Continuous (A x) :=
    continuous_const.mul (f.mul (Complex.continuous_ofReal.comp
      ((continuous_const.mul (contract_cont x i j)).sub
        (continuous_const.mul (flux_cont x i (some s))))))
  refine Eq.trans (b:=∑ x, expectation β k (A x)) ?_ ?_
  · apply sum_congr rfl
    intro x _
    by_cases u : v x = 0
    · simp [A,u,expectation]
    rw [finite_response w β k f (o x u) _ _ _ e]
    simp only [force_full,mul_one]
    exact (expect_factor ..).symm
  rw [LinkRP.sum_mean β k A c]
  apply congrArg (expectation β k)
  funext U
  have h (x : Site N) : A x U =
      F U * (↑(β * (v x * contract x i j U) - 3 * (v x * flux x i (some s) U)):ℂ) := by
    simp only [A,Complex.ofReal_mul,Complex.ofReal_sub]
    ring
  simp only [h,← mul_sum,← Complex.ofReal_sum,sum_sub_distrib,zero_mode i s U v invar,
    mul_zero,sub_zero]
  rfl

end

end YMCS.Marked.XJ
end
