import CrossDecay

/-!
# Passing rates through the cuts

Attach one scalar to each label on a common family of meshes. Keep
boundedness for every subproduct and decay for subproducts containing
at least one designated label. The mean changes obey the same rule.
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

variable {ι : Type} {P : Fin n → Label} {W : α → Label → ℂ} {B : Label → Prop}

/-- A bounded family, required to vanish if the flag is set. -/
def Controlled (H : Filter α) (b : Prop) (F : α → ℂ) :=
  Capped H F ∧ (b → Tendsto F H (𝓝 0))

variable {f g : α → ℂ} {b c : Prop}

lemma Controlled.weaken (a : Controlled H b f) (q : c → b) : Controlled H c f :=
  ⟨a.1,fun z => a.2 (q z)⟩

lemma Controlled.congr (a : Controlled H b f) (e : ∀ i, f i = g i) : Controlled H b g :=
  funext e ▸ a

lemma Controlled.mul (a : Controlled H b f) (d : Controlled H c g) :
    Controlled H (b ∨ c) (fun i => f i * g i) := by
  refine ⟨cap_product a.1 d.1,?_⟩
  rintro (h|h)
  · exact (d.1.small (a.2 h)).congr fun i => mul_comm _ _
  exact a.1.small (d.2 h)

lemma Controlled.constant (a : Controlled H b f) (z : ℂ) :
    Controlled H b (fun i => z*f i) :=
  ((Controlled.mul (f:=fun _ => z) (b:=False)
    ⟨⟨‖z‖,Eventually.of_forall fun _ => le_rfl⟩,False.elim⟩ a)).weaken Or.inr

lemma Controlled.neg (a : Controlled H b f) :
    Controlled H b (fun i => -f i) :=
  (a.constant (-1)).congr fun _ => neg_one_mul _

lemma Controlled.sum (T : Finset ι) {F : ι → α → ℂ} (a : ∀ j, Controlled H b (F j)) :
    Controlled H b (fun i => ∑ j ∈ T, F j i) := by
  refine ⟨Capped.sum T fun j => (a j).1,fun h => ?_⟩
  simpa only [sum_const_zero] using tendsto_finsetSum T (fun j _ => (a j).2 h)

lemma Controlled.prod (T : Finset ι) {F : ι → α → ℂ} {A : ι → Prop}
    (a : ∀ j, Controlled H (A j) (F j)) :
    Controlled H (∃ j ∈ T, A j) (fun i => ∏ j ∈ T, F j i) := by
  refine ⟨Capped.prod T fun j => (a j).1,?_⟩
  rintro ⟨j,q,u⟩
  have d := Capped.prod (T.erase j) fun l => (a l).1
  exact (d.small ((a j).2 u)).congr fun i => prod_erase_mul _ _ q

lemma Controlled.dominated (a : Controlled H b g) (C : ℝ)
    (l : ∀ᶠ i in H, ‖f i‖^2 ≤ ‖g i‖ * C) : Controlled H b f := by
  obtain ⟨M,m⟩ := a.1
  refine ⟨⟨Real.sqrt (M*|C|),?_⟩,fun h => ?_⟩
  · filter_upwards [l,m] with i y z
    exact Real.le_sqrt_of_sq_le (y.trans ((mul_le_mul_of_nonneg_left (le_abs_self _)
      (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right z (abs_nonneg _))))
  have t := ((a.2 h).norm).mul_const C
  rw [norm_zero,zero_mul] at t
  exact limit_of_squares l t

def flagged (B : Label → Prop) (P : Fin n → Label) (S : Finset (Fin n)) :=
  ∃ i ∈ S, B (P i)

def factorAt (W : α → Label → ℂ) (P : Fin n → Label) (S : Finset (Fin n)) (u : α) :=
  ∏ i ∈ S, W u (P i)

def scaledWord (k : ℤ) (W : α → Label → ℂ) (P : Fin n → Label)
    (x : Marks w n) (u : α) :=
  factorAt W P univ u * localRead k P (x.obs u)

def scaledGram (k : ℤ) (h : X.1 ∈ sizes) (r : 0 < ρ) (W : α → Label → ℂ)
    (P : Fin n → Label) (S : Finset (Fin n)) (x : Marks w n) (u : α) :=
  factorAt W P S u ^ 2 * gram k h r P S x x u

lemma pooled_factor (W : α → Label → ℂ) (P : Fin n → Label) (X : Samples n)
    (S : Finset (Fin n)) (u : α) :
    ∏ j ∈ phases X, factorAt W P (cluster X S j) u = factorAt W P S u :=
  prod_fiberwise_of_maps_to (fun i (_ : i ∈ S) => contains_phase X i) (fun i => W u (P i))

lemma pooled_gram (W : α → Label → ℂ) (k : ℤ) (h : X.1 ∈ sizes) (r : 0 < ρ)
    (P : Fin n → Label) (S : Finset (Fin n)) (t : x.Approaches H X) (j : ℝ) :
    ∀ᶠ u in H, ‖factorAt W P (cluster X S j) u‖^2 *
      legNorm k ρ (w u) (clusterPort k X ρ P S x j u)^2 ≤
        ‖scaledGram k h r W P (cluster X S j) x u‖ := by
  filter_upwards [slice_early k h r P (cluster X S j) t] with u d
  rw [scaledGram,norm_mul,norm_pow,legNorm,port_on_short k h r,d.square (beta_pos (w u)).le k]
  exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (sq_nonneg _)


theorem controlled_borrowed (h : X.1 ∈ sizes) (r : 0 < ρ) (s : IsSplit X ρ)
    (u : (phases X).Nonempty) (S : Finset (Fin n)) (t : x.Approaches H X)
    (d : ∀ T, Slice X T → Controlled H (flagged B P T) (scaledGram k h r W P T x)) :
    Controlled H (flagged B P S) (fun i => factorAt W P S i * borrowed k ρ P S x i) := by
  let A := clusterPort k X ρ P S x
  obtain ⟨D,C,f,g,v⟩ := group_control k h r s u
  have a (j : ℝ) := (d _ (by_time X S j)).constant (D:ℂ)
  have b := (Controlled.prod (phases X) a).weaken (c:=flagged B P S) (by
    rintro ⟨i,m,y⟩
    exact ⟨_,contains_phase X i,i,mem_filter.mpr ⟨m,rfl⟩,y⟩)
  apply b.dominated C
  have e : ∀ᶠ i in H, ∀ j ∈ phases X, Legal ρ (w i) j (A j i) ∧
      ‖factorAt W P (cluster X S j) i‖^2 * legNorm k ρ (w i) (A j i)^2 ≤
        ‖scaledGram k h r W P (cluster X S j) x i‖ := by
    rw [eventually_all_finset]
    exact fun j _ => (port_valid k h r P S t j).and (pooled_gram W k h r P S t j)
  filter_upwards [e,(x.thermal t).eventually v,long_eq k h r P S t] with i z c l
  have y := c (fun j => A j i) (fun j q => (z j q).1)
  rw [← l,norm_mul,mul_pow]
  refine (mul_le_mul_of_nonneg_left y (sq_nonneg _)).trans ?_
  rw [← pooled_factor W P X S i,norm_prod,norm_prod,← prod_pow,← mul_assoc,← prod_mul_distrib]
  apply mul_le_mul_of_nonneg_right _ g
  refine prod_le_prod (fun _ _ => mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) f)) ?_
  intro j q
  rw [← mul_assoc,norm_mul,Complex.norm_real,Real.norm_of_nonneg f,mul_comm D]
  exact mul_le_mul_of_nonneg_right (z j q).2 f

lemma controlled_shift (h : X.1 ∈ sizes) (r : 0 < ρ) (s : IsSplit X ρ)
    (i : Fin n) (t : x.Approaches H X)
    (d : ∀ T, Slice X T → Controlled H (flagged B P T) (scaledGram k h r W P T x)) :
    Controlled H (B (P i)) (fun u => W u (P i)*renormShift k ρ P i (w u)) := by
  have f := controlled_borrowed h r s ⟨_,contains_phase X i⟩ {i} t d
  refine (f.neg.weaken (c:=B (P i)) (fun a => ⟨i,mem_singleton_self _,a⟩)).congr ?_
  intro u
  rw [← mean_correction k ρ P i (w u) (x.loc u i),mul_neg]
  simp only [factorAt,borrowed,basedWord,moment,prod_singleton]

theorem controlled_read (h : X.1 ∈ sizes) (r : 0 < ρ) (s : IsSplit X ρ)
    (t : x.Approaches H X)
    (d : ∀ T, Slice X T → Controlled H (flagged B P T) (scaledGram k h r W P T x)) :
    Controlled H (flagged B P univ) (scaledWord k W P x) := by
  by_cases v : n = 0
  · subst n
    refine ⟨⟨1,Eventually.of_forall fun i => ?_⟩,?_⟩
    · simp [scaledWord,factorAt,local_empty]
    rintro ⟨i,_⟩
    exact Fin.elim0 i
  have u : (phases X).Nonempty := ⟨_,contains_phase X ⟨0,Nat.pos_of_ne_zero v⟩⟩
  have m (T : Finset (Fin n)) := ((Controlled.prod (univ \ T)
    (fun i => controlled_shift h r s i t d)).mul (controlled_borrowed h r s u T t d)).weaken
    (c:=flagged B P univ) (by
      rintro ⟨i,b,z⟩
      by_cases l : i ∈ T
      · exact Or.inr ⟨i,l,z⟩
      exact Or.inl ⟨i,mem_sdiff.mpr ⟨b,l⟩,z⟩)
  refine (Controlled.sum univ.powerset m).congr fun i => ?_
  rw [scaledWord,exact_recenter k ρ,Finset.mul_sum]
  refine sum_congr rfl fun T _ => ?_
  rw [prod_mul_distrib,mul_mul_mul_comm]
  unfold factorAt
  rw [prod_sdiff (subset_univ T)]


def rolled (P : Fin n → Label) (e : Fin m ≃ Bool × S) :=
  backLabel ∘ fun i => P (e i).2.val

lemma rolled_factor (a : ∀ u p, W u (backLabel p) = W u p)
    (P : Fin n → Label) (e : Fin m ≃ Bool × S) (u : α) :
    factorAt W (rolled P e) univ u = factorAt W P S u ^ 2 := by
  simp only [factorAt,rolled,Function.comp_apply,a]
  let F := fun v : Bool × S => W u (P v.2.val)
  change ∏ i, F (e i) = _
  rw [Equiv.prod_comp e F,Fintype.prod_prod_type,Fintype.prod_bool]
  unfold F
  rw [sq]
  exact congrArg₂ (· * ·) (prod_attach S (fun i => W u (P i)))
    (prod_attach S (fun i => W u (P i)))

lemma rolled_read (k : ℤ) (h : X.1 ∈ sizes) (r : 0 < ρ)
    (a : ∀ u p, W u (backLabel p) = W u p)
    (P : Fin n → Label) (x : Marks w n) (e : Fin m ≃ Bool × S) (u : α) :
    (∏ i ∈ S, parity 2 (P i))*scaledWord k W (rolled P e) (foldedMarks x h r e) u =
      scaledGram k h r W P S x u := by
  rw [scaledWord,rolled_factor a,scaledGram,gram_formula,← cross_eq k h r P x x e,
    ← rotate_local k (fun i => P (e i).2.val),mul_left_comm]
  rfl

lemma rolled_flag (a : ∀ p, B p → B (backLabel p)) (e : Fin m ≃ Bool × S)
    (b : flagged B P S) : flagged B (rolled P e) univ := by
  obtain ⟨i,g,q⟩ := b
  obtain ⟨j,u⟩ := e.surjective (false,⟨i,g⟩)
  exact ⟨j,mem_univ _,by simpa only [rolled,Function.comp_apply,u] using a _ q⟩

variable {W : ℝ → Label → ℂ}

def PatternRate (k : ℤ) (J : Set Axis) (B : Label → Prop) (W : ℝ → Label → ℂ)
    (H : Filter α) : Prop :=
  ∀ {n : ℕ} {X : Samples n} {P : Fin n → Label}, X ∈ separated n → Pattern J X P →
    ∀ {w : α → Mesh 1} {x : Marks w n}, x.Approaches H X →
      Controlled H (flagged B P univ) (scaledWord k (fun u => W (w u).a) P x)

theorem rate_step (a : ∀ u p, W u (backLabel p) = W u p)
    (z : ∀ p, B p → B (backLabel p)) {J : Set Axis}
    (b : PatternRate k (nextAxes J) B W H) : PatternRate k J B W H := by
  intro n X P h d w x t
  obtain ⟨ρ,r,q⟩ := choose_split (show X.1 ∈ sizes from h.1)
  refine controlled_read h.1 r q t fun S s => ?_
  let e := (Fintype.equivFin (Bool × S)).symm
  have g := b (rotate_separated (doubled_clear (shorter_pos h.1 r) (projected h s) e))
    (cut_pattern d s e _) (folded_limit h.1 r e t)
  exact ((g.weaken (rolled_flag z e (P:=P))).constant _).congr (rolled_read k h.1 r (fun u => a (w u).a) P x e)

theorem rate_cuts (a : ∀ u p, W u (backLabel p) = W u p)
    (z : ∀ p, B p → B (backLabel p)) (b : PatternRate k Set.univ B W H)
    (h : X ∈ separated n) (P : Fin n → Label) (t : x.Approaches H X) :
    Controlled H (flagged B P univ) (scaledWord k (fun u => W (w u).a) P x) := by
  rw [← three_axes] at b
  exact rate_step a z (rate_step a z (rate_step a z b)) h (initial_pattern h P) t

lemma controlled_empty (k : ℤ) (B : Label → Prop) (W : ℝ → Label → ℂ)
    (H : Filter α) (P : Fin 0 → Label) (x : Marks w 0) :
    Controlled H (flagged B P univ) (scaledWord k (fun u => W (w u).a) P x) := by
  refine ⟨⟨1,Eventually.of_forall fun i => ?_⟩,?_⟩
  · simp [scaledWord,factorAt,local_empty]
  rintro ⟨i,_⟩
  exact Fin.elim0 i

/-- Only single-label tests on a subset of the eight corners are needed.
The weights may depend on the label and the mesh spacing. -/
theorem single_rate (a : ∀ u p, W u (backLabel p) = W u p)
    (z : ∀ p, B p → B (backLabel p))
    (b : ∀ {m : ℕ} {Y : Samples m} (p : Label), 0 < m → m ≤ 8 →
      Y ∈ separated m → (∀ i j, Quarter (Y.2 i j)) →
      ∀ {v : α → Mesh 1} {y : Marks v m}, y.Approaches H Y →
        Controlled H (B p) (scaledWord k (fun u => W (v u).a) (fun _ => p) y))
    (h : X ∈ separated n) (P : Fin n → Label) (t : x.Approaches H X) :
    Controlled H (flagged B P univ) (scaledWord k (fun u => W (w u).a) P x) := by
  refine rate_cuts a z ?_ h P t
  intro m Y Q j u v y f
  by_cases g : m = 0
  · subst m
    exact controlled_empty ..
  let i : Fin m := ⟨0,Nat.pos_of_ne_zero g⟩
  have c : m ≤ 8 := by
    simpa only [Fintype.card_fin,vertex_count] using Fintype.card_le_of_injective _ (code_inj j u)
  have d : Q = fun _ => Q i :=
    funext fun l => u.2 l i (fun a e => False.elim (e (Set.mem_univ a)))
  rw [d]
  exact (b (Q i) (Nat.pos_of_ne_zero g) c j (fun l a => u.1 l a (Set.mem_univ _)) f).weaken
    (by rintro ⟨l,_,p⟩; exact p)


def centeredY (k : ℤ) (P : Fin n → Label) (o : Observation 1 n) :=
  expectation (beta 1 o.grid.a) k (fun U => ∏ i, (Y (beta 1 o.grid.a) U (o.node i) (P i) -
    target (beta 1 o.grid.a) k (P i) (o.node i)))

lemma centered_scale (k : ℤ) (P : Fin n → Label) (o : Observation 1 n) :
    centeredY k P o = ((o.grid.a^(3*n):ℝ):ℂ)*localRead k P o := by
  have m : ((o.grid.a^(3*n):ℝ):ℂ) = ∏ _i : Fin n, (o.grid.a:ℂ)^3 := by
    rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,Complex.ofReal_pow]
  rw [m,localRead,prodMean,← expect_factor]
  apply congrArg (expectation _ _)
  funext U
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => (mul_div_cancel₀ _
    (pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr o.grid.pos.ne'))).symm

lemma centered_cost (k : ℤ) (P : Fin n → Label) (x : Marks w n) (u : α) :
    scaledWord k (fun u _ => ((w u).a:ℂ)^3) P x u = centeredY k P (x.obs u) := by
  rw [scaledWord,factorAt,prod_const,card_univ,Fintype.card_fin,← pow_mul,
    centered_scale,Complex.ofReal_pow]
  rfl

/-- Decay in lattice units for all separated mixed products. Only one
entry needs to be off-diagonal. Other labels may vary independently. -/
theorem mixed_decay (k : ℤ) (P : Fin n → Label) (i : Fin n) (z : ShearLabel (P i))
    (h : X ∈ separated n) (t : x.Approaches H X) :
    Tendsto (fun u => centeredY k P (x.obs u)) H (𝓝 0) := by
  let R := fun u : ℝ => fun _ : Label => (u:ℂ)^3
  have b : ∀ {m : ℕ} {Y : Samples m} (p : Label), 0 < m → m ≤ 8 →
      Y ∈ separated m → (∀ i j, Quarter (Y.2 i j)) →
      ∀ {v : α → Mesh 1} {y : Marks v m}, y.Approaches H Y →
        Controlled H (ShearLabel p) (scaledWord k (fun u => R (v u).a) (fun _ => p) y) := by
    intro m Y p a _ f _ v y l
    have g : Controlled H (ShearLabel p) (fun i => rawWord k p (y.obs i)) :=
      ⟨raw_cap k p f.1 l,fun c => shear_decay k c a f l⟩
    refine g.congr fun u => ?_
    simp only [scaledWord,factorAt,R,rawWord,Marks.obs,prod_const,card_univ,
      Fintype.card_fin,← pow_mul,Complex.ofReal_pow]
  have y := single_rate (W:=R) (B:=ShearLabel) (k:=k) (fun _ _ => rfl)
    (fun _ g => g.turn) b h P t
  exact (y.2 ⟨i,mem_univ _,z⟩).congr (centered_cost k P x)

end YMCS.Marked.XJ.Match.Cross.Gram.Board
