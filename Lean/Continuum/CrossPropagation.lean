import CrossNull

/-!
# Propagation from one insertion to all orders

Spread translated pairs in a shorter time interval. The diagonal uses
the assumed bounds. The off-diagonal pairs split into smaller slices
after a change of time direction. This argument works for diagonal
fields as well as mixed ones.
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

lemma moved_lift (k : ℤ) (h : X.1 ∈ sizes) (a : 0 < σ) (q : σ < ρ) (p : Label)
    (S : Finset (Fin n)) (g : j ≠ 2) (t : x.Approaches H X) :
    ∀ᶠ u in H, ∀ s : ℝ, let F := pad (gap ρ σ (w u)) (moved k h a p S x j u s)
      let G := foreign k X ρ σ (fun _ => p) S x u
      readPair k ρ (w u) F F = innerRP (beta 1 (w u).a) k G G := by
  filter_upwards [port_long k h a q (fun _ => p) S t] with u c
  intro s
  let y := LocalPhase.node (shortShape ρ (w u)) (step (auxiliary h a (w u)) j s)
  have b : y 2 = 0 := by simp only [y,LocalPhase.node,step_time _ _ g,Nat.cast_zero]
  dsimp only [readPair,moved]
  rw [c]
  exact place_fixed y b (foreign_cont ..) _ _

lemma moved_weight (k : ℤ) (R : α → ℝ) (h : X.1 ∈ sizes) (a : 0 < σ) (p : Label)
    (x : Marks w n) (g : j ≠ 2) (e : Fin m ≃ Bool × S) (r : Bool → ℝ) (u : α) :
    ((R u^(2*S.card):ℝ):ℂ) * readPair k σ (w u)
      (moved k h a p S x j u (r false)) (moved k h a p S x j u (r true)) =
    (∏ _i ∈ S, parity 2 p) * singleWord k R p (duo x x h a j r e) u := by
  have q : m = 2*S.card := by
    simpa only [Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe]
      using Fintype.card_congr e
  rw [readPair,moved_short,moved_short]
  erw [paired_read k h a (fun _ => p) S g r x x u,
    ← duo_read k h a (fun _ => p) x x e,singleWord,Complex.ofReal_pow,mul_left_comm,← q]

theorem null_pad (a : WordBudget k H v R B) (z : B p)
    (h : X ∈ separated n) (r : 0 < σ) (q : σ < ρ) (s : Slice X S)
    (e : Fin m ≃ Bool × S) (g : j ≠ 2) (f : AtSpacing v w) (t : x.Approaches H X)
    (y : ∀ r' : Bool → ℝ, (∀ i, 0 ≤ r' i) →
      Scatter (fun i => X.2 i j) (r' false) (r' true) →
      Tendsto (singleWord k R p (duo x x h.1 r j r' e)) H (𝓝 0)) :
    Tendsto (liftedAmp k R X ρ σ p S x) H (𝓝 0) := by
  obtain ⟨C,b⟩ := a.gram z h r s f t
  let G := foreign k X ρ σ (fun _ => p) S x
  suffices m : Tendsto (fun u => R u^(2*S.card) *
      (innerRP (beta 1 (w u).a) k (G u) (G u)).re) H (𝓝 0) by
    have d := m.sqrt
    rw [Real.sqrt_zero] at d
    refine d.congr fun u => ?_
    rw [mul_comm 2, pow_mul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_pow]
    rfl
  apply scaled_shrink (C:=C) h.1 r q k (x.thermal t)
  intro l
  obtain ⟨m,c,d⟩ := scatter (fun i => X.2 i j) l
  refine ⟨fun u i => moved k h.1 r p S x j u (m i),?_,?_⟩
  · intro i b u
    let A := fun o : Bool => if o then m i else m b
    have l' := (y A (by intro o; cases o; exact c b; exact c i)
      (d b i u.symm)).const_mul (∏ _i ∈ S, parity 2 p)
    rw [mul_zero] at l'
    exact l'.congr fun u => (moved_weight k R h.1 r p x g e A u).symm
  filter_upwards [b,short_code k h.1 r (fun _ => p) S t,moved_lift k h.1 r q p S g t] with u l y' e'
  intro i
  have o := y' _ (step_time (auxiliary h.1 r (w u)) (m i) g)
  refine ⟨code_complex k o.support o.meas o.bounded,?_,congrArg Complex.re (e' _)⟩
  rw [moved_self k h.1 r p S x g,← single_gram_eq]
  exact l

def ThinNull (k : ℤ) (H : Filter α) (v R : α → ℝ) (d : ℕ) (j : Axis) (p : Label) :=
  ∀ {n : ℕ} {X : Samples n}, 0 < n → Thin X d j → X ∈ separated n →
    ∀ {w : α → Mesh 1} {x : Marks w n}, AtSpacing v w → x.Approaches H X →
      Tendsto (singleWord k R p x) H (𝓝 0)

lemma ThinNull.cycle (b : ThinNull k H v R d j (backLabel p)) : ThinNull k H v R d (cyc j) p := by
  intro n X a c h w x f t
  have u : (turned x).Approaches H (rotateData X) := (rotate_limit X).comp t
  refine (b a c (rotate_separated h) (w:=rotateGrid ∘ w) (fun i => f i) u).congr fun i => ?_
  exact congrArg (fun z => ((R i:ℂ)^n)*z) (rotate_local k (fun _ => p) (x.obs i))


theorem thin_null (a : WordBudget k H v R B) (b : NullSingles k H v R B)
    (y : ∀ p, B p → B (backLabel p)) (d : ℕ) :
    ∀ (j : Axis) (p : Label), B p → ThinNull k H v R d j p := by
  induction d with
  | zero =>
    intro j p _ n X c f
    have l := f {⟨0,c⟩} (by simp)
    simp at l
  | succ d ih =>
    have l (p : Label) (z : B p) : ThinNull k H v R (d+1) 2 p := by
      intro n X c w' h w x f t
      refine null_recenter a z h f t c ?_
      intro ρ r S s u
      rcases le_or_gt S.card 1 with m | m
      · obtain ⟨i,rfl⟩ := card_eq_one.mp (le_antisymm m (card_pos.mpr u))
        exact b z h r f t i
      obtain ⟨j,g,e⟩ := separates h s m
      let E := (Fintype.equivFin (Bool × S)).symm
      have q : 0 < Fintype.card (Bool × S) := by
        rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe]
        exact Nat.mul_pos (by decide) (card_pos.mpr u)
      refine restore_null a b z h (half_pos r) (half_lt_self r) s f t ?_
      refine null_pad a z h (half_pos r) (half_lt_self r) s E g f t ?_
      intro D p' u'
      exact ih j p z q (shifted_thin g e E u' (w' S s) _)
        (shifted_clear h s j D g E (shorter_pos h.1 (half_pos r)))
        (w:=fun i => auxiliary h.1 (half_pos r) (w i)) (fun i => f i)
        (duo_limit h.1 (half_pos r) j p' E t t)
    intro j p z
    fin_cases j
    · exact ThinNull.cycle (j:=2) (l _ (y _ z))
    · exact ThinNull.cycle (j:=0) (ThinNull.cycle (j:=2) (l _ (y _ (y _ z))))
    exact l p z

theorem repeated_null (a : WordBudget k H v R B) (b : NullSingles k H v R B)
    (y : ∀ p, B p → B (backLabel p)) (z : B p) (h : X ∈ separated n)
    (g : AtSpacing v w) (t : x.Approaches H X) (c : 0 < n) :
    Tendsto (singleWord k R p x) H (𝓝 0) := by
  have f : Thin X n 2 := fun U _ => by simpa only [Fintype.card_fin] using card_le_univ U
  exact thin_null a b y n 2 p z c f h g t

/-- The filter and spacing family stay fixed throughout the reduction. -/
def RateAlong (k : ℤ) (H : Filter α) (v R : α → ℝ) (B : Label → Prop) (J : Set Axis) :=
  ∀ {n : ℕ} {X : Samples n} {P : Fin n → Label}, X ∈ separated n → Pattern J X P →
    ∀ {w : α → Mesh 1} {x : Marks w n}, AtSpacing v w → x.Approaches H X →
      Controlled H (flagged B P univ) (scaledWord k (fun u _ => R u) P x)

theorem along_step {J : Set Axis} (y : ∀ p, B p → B (backLabel p))
    (a : RateAlong k H v R B (nextAxes J)) : RateAlong k H v R B J := by
  intro n X P h d w x g t
  obtain ⟨ρ,r,q⟩ := choose_split (show X.1 ∈ sizes from h.1)
  refine controlled_read h.1 r q t fun S s => ?_
  let e := (Fintype.equivFin (Bool × S)).symm
  have f := a (rotate_separated (doubled_clear (shorter_pos h.1 r) (projected h s) e))
    (cut_pattern d s e _) (x:=foldedMarks x h.1 r e) (fun i => g i) (folded_limit h.1 r e t)
  exact ((f.weaken (rolled_flag y e (P:=P))).constant _).congr
    (rolled_read (W:=fun u _ => R u) k h.1 r (fun _ _ => rfl) P x e)

/-- A null two-point sector is invisible in every separated product
under the repeated-label bounds. -/
theorem sector_null (a : WordBudget k H v R (fun _ => True)) (b : NullSingles k H v R B)
    (y : ∀ p, B p → B (backLabel p)) (h : X ∈ separated n) (P : Fin n → Label)
    (g : AtSpacing v w) (t : x.Approaches H X) (i : Fin n) (z : B (P i)) :
    Tendsto (scaledWord k (fun u _ => R u) P x) H (𝓝 0) := by
  have e : RateAlong k H v R B Set.univ := by
    intro m Y Q j u o d f l
    by_cases r : m = 0
    · subst m
      refine ⟨⟨1,Eventually.of_forall fun i => ?_⟩,?_⟩
      · simp [scaledWord,factorAt,local_empty]
      rintro ⟨i,_⟩
      exact Fin.elim0 i
    let l' : Fin m := ⟨0,Nat.pos_of_ne_zero r⟩
    have c : Q = fun _ => Q l' :=
      funext fun p => u.2 p l' (fun y e => False.elim (e (Set.mem_univ y)))
    rw [c,single_word_eq]
    refine ⟨a trivial j f l,?_⟩
    rintro ⟨p,_,m'⟩
    have a' : WordBudget k H v R B := fun _ h _ _ g t => a trivial h g t
    exact repeated_null a' b y m' j f l (Nat.pos_of_ne_zero r)
  rw [← three_axes] at e
  have d := along_step y (along_step y (along_step y e)) h (initial_pattern h P) g t
  exact d.2 ⟨i,mem_univ _,z⟩

end YMCS.Marked.XJ.Match.Cross.Gram.Board
