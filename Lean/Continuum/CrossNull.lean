import CrossSweep

/-!
# Vanishing of a sector from reflected pairs

Keep both the spacing and the scalar normalization fixed along the
chosen family. A time cut changes the box but neither of these data.
The statement therefore covers subsequences and different choices of
field units.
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

def singleWord (k : ℤ) (R : α → ℝ) (p : Label) (x : Marks w n) (u : α) :=
  ((R u:ℂ)^n)*localRead k (fun _ => p) (x.obs u)

def singleGram (k : ℤ) (R : α → ℝ) (h : X.1 ∈ sizes) (r : 0 < ρ)
    (p : Label) (S : Finset (Fin n)) (x : Marks w n) :=
  scaledGram k h r (fun u _ => R u) (fun _ => p) S x

def amplitude (k : ℤ) (R : α → ℝ) (h : X.1 ∈ sizes) (r : 0 < ρ)
    (p : Label) (S : Finset (Fin n)) (x : Marks w n) (u : α) :=
  |R u|^S.card * normRP (beta 1 (w u).a) k (sliceValue k h r (fun _ => p) S x false u)

def AtSpacing (v : α → ℝ) (w : α → Mesh 1) := ∀ u, (w u).a = v u

/-- Bounds on repeated-label separated words on the same spacing family. -/
def WordBudget (k : ℤ) (H : Filter α) (v R : α → ℝ) (B : Label → Prop) :=
  ∀ {n : ℕ} {X : Samples n} {p : Label}, B p → X ∈ separated n →
    ∀ {w : α → Mesh 1} {x : Marks w n}, AtSpacing v w →
      x.Approaches H X → Capped H (singleWord k R p x)

def NullSingles (k : ℤ) (H : Filter α) (v R : α → ℝ) (B : Label → Prop) :=
  ∀ {n : ℕ} {X : Samples n} {p : Label}, B p → ∀ (h : X ∈ separated n)
    {ρ : ℝ} (r : 0 < ρ) {w : α → Mesh 1} {x : Marks w n}, AtSpacing v w →
      x.Approaches H X → ∀ i, Tendsto (amplitude k R h.1 r p {i} x) H (𝓝 0)

lemma single_word_eq (k : ℤ) (R : α → ℝ) (p : Label) (x : Marks w n) :
    scaledWord k (fun u _ => R u) (fun _ => p) x = singleWord k R p x := by
  funext u
  rw [scaledWord,factorAt,prod_const,card_univ,Fintype.card_fin]
  rfl

lemma single_gram_eq (k : ℤ) (R : α → ℝ) (h : X.1 ∈ sizes) (r : 0 < ρ)
    (p : Label) (S : Finset (Fin n)) (x : Marks w n) (u : α) :
    singleGram k R h r p S x u = ↑((R u)^(2*S.card)) * gram k h r (fun _ => p) S x x u := by
  rw [singleGram,scaledGram,factorAt,prod_const,← pow_mul,mul_comm S.card,Complex.ofReal_pow]

lemma single_gram_join (k : ℤ) (R : α → ℝ) (h : X.1 ∈ sizes) (r : 0 < ρ)
    (p : Label) (x : Marks w n) (e : Fin m ≃ Bool × S) (u : α) :
    singleGram k R h r p S x u = (∏ _i ∈ S, parity 2 p) *
      (((R u:ℂ)^m)*localRead k (fun _ => p) (joined x x h r e u)) := by
  have q : m = 2*S.card := by
    simpa only [Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe]
      using Fintype.card_congr e
  rw [single_gram_eq,gram_formula,← cross_eq k h r (fun _ => p) x x e,
    Complex.ofReal_pow,mul_left_comm,← q]

theorem WordBudget.gram (a : WordBudget k H v R B) (z : B p) (h : X ∈ separated n)
    (r : 0 < ρ) (s : Slice X S) (g : AtSpacing v w) (t : x.Approaches H X) :
    Capped H (singleGram k R h.1 r p S x) := by
  let e := (Fintype.equivFin (Bool × S)).symm
  let y : Marks (fun u => auxiliary h.1 r (w u)) (Fintype.card (Bool × S)) :=
    ⟨fun u => (joined x x h.1 r e u).node,fun u => (joined x x h.1 r e u).turns⟩
  have u := doubled_clear (shorter_pos h.1 r) (projected h s) e
  obtain ⟨C,b⟩ := a (x:=y) z u (fun i => g i) (joined_limit h.1 r e t t)
  refine ⟨‖∏ _i ∈ S, parity 2 p‖*C,?_⟩
  filter_upwards [b] with i f
  rw [single_gram_join k R h.1 r p x e,norm_mul]
  exact mul_le_mul_of_nonneg_left f (norm_nonneg _)

lemma amplitude_square (k : ℤ) (R : α → ℝ) (h : X.1 ∈ sizes) (r : 0 < ρ)
    (p : Label) (S : Finset (Fin n)) (t : x.Approaches H X) :
    ∀ᶠ u in H, amplitude k R h r p S x u ^ 2 = ‖singleGram k R h r p S x u‖ := by
  filter_upwards [slice_early k h r (fun _ => p) S t] with u d
  erw [single_gram_eq,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_pow,
    amplitude,mul_pow,← pow_mul,mul_comm S.card,d.square (beta_pos (w u)).le k,gram,
    pos_real_norm (d.pos (beta_pos (w u)).le k)]

lemma amplitude_iff (k : ℤ) (R : α → ℝ) (h : X.1 ∈ sizes) (r : 0 < ρ)
    (p : Label) (S : Finset (Fin n)) (t : x.Approaches H X) :
    Tendsto (amplitude k R h r p S x) H (𝓝 0) ↔
      Tendsto (singleGram k R h r p S x) H (𝓝 0) := by
  have g := amplitude_square k R h r p S t
  rw [tendsto_zero_iff_norm_tendsto_zero (f:=singleGram k R h r p S x)]
  constructor
  · intro f
    have y := f.pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at y
    exact y.congr' g
  intro f
  have m := f.sqrt
  rw [Real.sqrt_zero] at m
  refine m.congr' ?_
  filter_upwards [g] with i z
  rw [← z,Real.sqrt_sq (by unfold amplitude normRP; positivity)]


lemma amplitude_cap (a : WordBudget k H v R B) (z : B p) (h : X ∈ separated n)
    (r : 0 < ρ) (s : Slice X S) (g : AtSpacing v w) (t : x.Approaches H X) :
    ∃ M : ℝ, ∀ᶠ u in H, amplitude k R h.1 r p S x u ≤ M := by
  obtain ⟨M,c⟩ := a.gram z h r s g t
  refine ⟨Real.sqrt M,?_⟩
  filter_upwards [c,amplitude_square k R h.1 r p S t] with i l b
  exact Real.le_sqrt_of_sq_le (b.trans_le l)

lemma null_gram (a : WordBudget k H v R B) (z : B p) (h : X ∈ separated n)
    (r : 0 < ρ) (s : Slice X S) (g : AtSpacing v w) (t : x.Approaches H X)
    (d : S.Nonempty → Tendsto (amplitude k R h.1 r p S x) H (𝓝 0)) :
    Controlled H (flagged (fun _ => True) (fun _ => p) S) (singleGram k R h.1 r p S x) := by
  refine ⟨a.gram z h r s g t,?_⟩
  rintro ⟨i,b,_⟩
  exact (amplitude_iff k R h.1 r p S t).mp (d ⟨i,b⟩)

theorem null_recenter_at (a : WordBudget k H v R B) (z : B p) (h : X ∈ separated n)
    (g : AtSpacing v w) (t : x.Approaches H X) (c : 0 < n)
    (r : 0 < ρ) (s : IsSplit X ρ)
    (d : ∀ S, Slice X S → S.Nonempty →
      Tendsto (amplitude k R h.1 r p S x) H (𝓝 0)) :
    Tendsto (singleWord k R p x) H (𝓝 0) := by
  rw [← single_word_eq]
  have y := controlled_read (B:=fun _ => True) (P:=fun _ => p) (W:=fun u _ => R u)
    (k:=k) h.1 r s t (fun T l => null_gram a z h r l g t (d T l))
  exact y.2 ⟨⟨0,c⟩,mem_univ _,trivial⟩

theorem null_recenter (a : WordBudget k H v R B) (z : B p) (h : X ∈ separated n)
    (g : AtSpacing v w) (t : x.Approaches H X) (c : 0 < n)
    (d : ∀ {ρ : ℝ} (r : 0 < ρ) S, Slice X S → S.Nonempty →
      Tendsto (amplitude k R h.1 r p S x) H (𝓝 0)) :
    Tendsto (singleWord k R p x) H (𝓝 0) := by
  obtain ⟨ρ,r,s⟩ := choose_split (show X.1 ∈ sizes from h.1)
  exact null_recenter_at a z h g t c r s (d r)

/-- Local input for changing the subtraction between two time lengths. -/
def NullAt (k : ℤ) (H : Filter α) (R : α → ℝ) (w : α → Mesh 1) (p : Label) (σ : ℝ) :=
  ∀ {Y : Samples 1} (j : Y ∈ separated 1) (r : 0 < σ) {y : Marks w 1}, y.Approaches H Y →
    ∀ i, Tendsto (amplitude k R j.1 r p {i} y) H (𝓝 0)

lemma singleton_shift (a : WordBudget k H v R B) (b : NullAt k H R w p σ)
    (z : B p) {Y : Samples 1} (j : Y ∈ separated 1) (r : 0 < σ) (m : IsSplit Y σ)
    (g : AtSpacing v w) {y : Marks w 1} (l : y.Approaches H Y) :
    Tendsto (fun u => (R u:ℂ)*renormShift k σ (fun _ : Fin 1 => p) 0 (w u)) H (𝓝 0) := by
  have d := controlled_shift (B:=fun _ => True) (P:=fun _ => p) (W:=fun u _ => R u)
    (k:=k) j.1 r m 0 l (fun T s => null_gram a z j r s g l (by
      intro f
      have u : T.card ≤ 1 := by simpa using card_le_univ T
      obtain ⟨y,rfl⟩ := card_eq_one.mp (le_antisymm u (card_pos.mpr f))
      exact b j r l y))
  exact d.2 trivial

theorem null_rate (a : WordBudget k H v R B)
    (z : B p) (h : X.1 ∈ sizes) (r : 0 < σ) (q : σ < ρ)
    (b : NullAt k H R (fun u => auxiliary h (r.trans q) (w u)) p σ)
    (g : AtSpacing v w) (t : Tendsto w H (approach thermalNode X.1)) (i : Fin n) :
    Tendsto (fun u => (R u:ℂ)*rate (X:=X) k h (r.trans q) σ (fun _ => p) (w u) i) H (𝓝 0) := by
  let Y := singlePoint (dimensions h (r.trans q))
  have j : Y ∈ separated 1 := one_clear (shorter_pos h (r.trans q))
  have l := Marks.model_limit (X:=Y) j.1 (shorter h (r.trans q) t)
  have m : IsSplit Y σ := by
    have e (x : ℝ) (f : x ∈ phases Y) : x = 0 := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp f
      simp [phaseOf,Y,singlePoint]
    constructor
    · intro x f
      rw [e _ f,zero_mul,zero_add]
      change 4*σ < 4*ρ
      linarith
    intro x f y n u
    exact False.elim (ne_of_lt u ((e _ f).trans (e _ n).symm))
  have f := (singleton_shift (w:=fun u => auxiliary h (r.trans q) (w u)) a b z j r m
    (fun i => g i) l).neg
  rw [neg_zero] at f
  refine f.congr fun u => ?_
  rw [rate,mul_neg]
  rfl


def liftedAmp (k : ℤ) (R : α → ℝ) (X : Samples n) (ρ σ : ℝ)
    (p : Label) (S : Finset (Fin n)) (x : Marks w n) (u : α) :=
  |R u|^S.card * normRP (beta 1 (w u).a) k (foreign k X ρ σ (fun _ => p) S x u)

lemma lifted_cost (k : ℤ) (R : α → ℝ) (h : X.1 ∈ sizes) (r : 0 < ρ)
    (σ : ℝ) (p : Label) (S : Finset (Fin n)) (t : x.Approaches H X) :
    ∀ᶠ u in H, amplitude k R h r p S x u ≤ liftedAmp k R X ρ σ p S x u +
      ∑ T ∈ S.powerset.erase S,
        ‖∏ i ∈ S \ T, (R u:ℂ)*rate (X:=X) k h r σ (fun _ => p) (w u) i‖ *
        amplitude k R h r p T x u := by
  let P := fun _ : Fin n => p
  have e : ∀ᶠ u in H, ∀ T : Finset (Fin n), Early (edge_cut ρ (w u)) (sliceValue k h r P T x false u) := by
    rw [eventually_all]
    exact fun T => slice_early k h r P T t
  filter_upwards [e] with u a
  let D := fun T => ∏ i ∈ S \ T, rate (X:=X) k h r σ P (w u) i
  have y : (fun U => sliceValue k h r P S x false u U +
      ∑ T ∈ S.powerset.erase S, D T * sliceValue k h r P T x false u U) =
      foreign k X ρ σ P S x u := by
    funext U
    rw [rebase k h r,← sum_erase_add _ _ (mem_powerset.mpr (Subset.rfl : S ⊆ S)),
      Finset.sdiff_self,prod_empty,one_mul,add_comm]
  have b := delete (beta_pos (w u)).le k (a S) (S.powerset.erase S)
    (G:=fun T U => D T * sliceValue k h r P T x false u U) (fun T _ => early_times (a T) (D T))
  simp only [normRP_mul,y] at b
  refine (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ |R u|^S.card)).trans_eq ?_
  rw [mul_add,Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun T v => ?_
  have q := mem_powerset.mp (mem_erase.mp v).2
  rw [prod_mul_distrib,prod_const,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    amplitude,mul_mul_mul_comm (|R u| ^ (S \ T).card),← pow_add,card_sdiff_add_card_eq_card q]


lemma cost_product {T : Finset (Fin n)} (a : WordBudget k H v R B)
    (z : B p) (h : X ∈ separated n) (r : 0 < σ) (q : σ < ρ)
    (b : NullAt k H R (fun u => auxiliary h.1 (r.trans q) (w u)) p σ)
    (s : Slice X S) (g : AtSpacing v w) (t : x.Approaches H X) (y : T ∈ S.powerset.erase S) :
    Tendsto (fun u => ‖∏ i ∈ S \ T, (R u:ℂ)*rate (X:=X) k h.1 (r.trans q) σ (fun _ => p) (w u) i‖ *
      amplitude k R h.1 (r.trans q) p T x u) H (𝓝 0) := by
  obtain ⟨d,m⟩ := mem_erase.mp y
  have l := mem_powerset.mp m
  have e := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨l,d⟩)
  have f : (S \ T).Nonempty := by
    rw [← card_pos,card_sdiff_of_subset l]
    omega
  have n := tendsto_finsetProd (S \ T) (fun i _ => null_rate a z h.1 r q b g (x.thermal t) i)
  rw [prod_eq_zero (f:=fun _ => (0:ℂ)) f.choose_spec rfl] at n
  obtain ⟨M,c⟩ := amplitude_cap a z h (r.trans q) (S:=T)
    (fun i u j v => s i (l u) j (l v)) g t
  have p' := n.norm.mul_const M
  rw [norm_zero,zero_mul] at p'
  refine squeeze_zero' (Eventually.of_forall fun _ => by unfold amplitude normRP; positivity) ?_ p'
  filter_upwards [c] with u y'
  exact mul_le_mul_of_nonneg_left y' (norm_nonneg _)

theorem restore_at (a : WordBudget k H v R B)
    (z : B p) (h : X ∈ separated n) (r : 0 < σ) (q : σ < ρ)
    (b : NullAt k H R (fun u => auxiliary h.1 (r.trans q) (w u)) p σ)
    (s : Slice X S) (g : AtSpacing v w) (t : x.Approaches H X)
    (m : Tendsto (liftedAmp k R X ρ σ p S x) H (𝓝 0)) :
    Tendsto (amplitude k R h.1 (r.trans q) p S x) H (𝓝 0) := by
  have d := m.add (tendsto_finsetSum (S.powerset.erase S)
    (fun _ y => cost_product a z h r q b s g t y))
  simp only [sum_const_zero,add_zero] at d
  exact squeeze_zero' (Eventually.of_forall fun _ => by unfold amplitude normRP; positivity)
    (lifted_cost k R h.1 (r.trans q) σ p S t) d

theorem restore_null (a : WordBudget k H v R B) (b : NullSingles k H v R B)
    (z : B p) (h : X ∈ separated n) (r : 0 < σ) (q : σ < ρ)
    (s : Slice X S) (g : AtSpacing v w) (t : x.Approaches H X)
    (m : Tendsto (liftedAmp k R X ρ σ p S x) H (𝓝 0)) :
    Tendsto (amplitude k R h.1 (r.trans q) p S x) H (𝓝 0) :=
  restore_at a z h r q (by
    intro Y j f y l i
    exact b z j f (x:=y) (fun u => g u) l i) s g t m

end YMCS.Marked.XJ.Match.Cross.Gram.Board
