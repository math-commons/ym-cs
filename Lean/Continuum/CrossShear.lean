import CrossThree

/-!
# Mixed clovers in lattice units

The dimensionless clover has a uniformly bounded moment at any fixed
order. The proof here uses that bound only on the diagonal. Off-diagonal
terms of the transfer estimate can then be studied in a different
time direction.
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

def ShearLabel (p : Label) := p.val.1 ≠ p.val.2

lemma ShearLabel.turn (z : ShearLabel p) : ShearLabel (backLabel p) := by
  fin_cases p <;> first | exact False.elim (z rfl) | unfold ShearLabel; decide

lemma shear_of_odd (v : parity j p = -1) : ShearLabel p := by
  intro h
  simp [parity,h] at v
  norm_num at v

lemma shear_direction (z : ShearLabel p) : ∃ j : Axis, j ≠ 2 ∧ parity j p = -1 := by
  by_cases c : p.val.1 = 2
  · refine ⟨p.val.2,fun h => z (c.trans h.symm),?_⟩
    simp [parity,show p.val.1 ≠ p.val.2 from z]
  exact ⟨p.val.1,c,by simp [parity,Ne.symm z]⟩

/-- For a shear the centering vanishes on every box. -/
lemma shear_based (z : ShearLabel p) (k : ℤ) (o : Mesh 1) (N M : Shape)
    (v : Site M) (U : Field M) :
    (LeafTest.curvature o.a (beta 1 o.a) p).based (beta 1 o.a) k N v U =
      localQ o.a (beta 1 o.a) k p v U := by
  unfold LeafTest.based LeafTest.mean LeafTest.curvature LeafTest.scale LeafTest.cloverAt
  simp only [expect_factor]
  have h : expectation (beta 1 o.a) k (fun V => Y (beta 1 o.a) V (pivot N) p) = 0 :=
    off_diag _ _ _ _ z
  rw [h,mul_zero,sub_zero,localQ,off_diag _ _ _ _ z,sub_zero,div_eq_inv_mul]

lemma shear_borrowed (z : ShearLabel p) (k : ℤ) (ρ : ℝ) (x : Marks w n) (u : α) :
    borrowed k ρ (fun _ => p) univ x u = localRead k (fun _ => p) (x.obs u) := by
  unfold borrowed basedWord moment
  apply congrArg (expectation (beta 1 (w u).a) k)
  funext U
  exact prod_congr rfl fun i _ => shear_based z k (w u) _ _ (x.loc u i) U

lemma shear_foreign (z : ShearLabel p) (k : ℤ) (h : X.1 ∈ sizes) (r : 0 < ρ)
    (σ : ℝ) (S : Finset (Fin n)) (x : Marks w n) (u : α) :
    foreign k X ρ σ (fun _ => p) S x u = sliceValue k h r (fun _ => p) S x false u := by
  funext U
  exact prod_congr rfl fun i _ => shear_based z k (w u) _ _ (x.frontNode X ρ u i) U

def rawWord (k : ℤ) (p : Label) (o : Observation 1 n) :=
  ((o.grid.a^(3*n) : ℝ):ℂ) * localRead k (fun _ => p) o

theorem raw_cap (k : ℤ) (p : Label) (h : X.1 ∈ sizes) (t : x.Approaches H X) :
    Capped H (fun u => rawWord k p (x.obs u)) := by
  obtain ⟨V,K,_,b⟩ := word_hot k (fun _ => p) h 0
  refine ⟨|K| * 4^(3*n),?_⟩
  filter_upwards [t.eventually b] with u z
  have l := z.value _ (cell_in _)
  rw [← curve_read] at l
  have m : (w u).a * scaleCount (w u) ≤ 4 :=
    (le_div_iff₀ (count_positive (w u))).mp (step_bound (w u))
  have f := (w u).pos
  have g := count_positive (w u)
  rw [rawWord,norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg (x.obs u).grid.pos.le _)]
  refine (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (w u).a^(3*n))).trans ?_
  change (w u).a^(3*n) * (K * scaleCount (w u)^(3*n)) ≤ _
  rw [mul_left_comm,← mul_pow]
  exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (mul_nonneg (w u).pos.le
    (count_positive (w u)).le) m _) (by positivity) (abs_nonneg _)

def rawGram (k : ℤ) (h : X.1 ∈ sizes) (r : 0 < ρ) (p : Label)
    (S : Finset (Fin n)) (x : Marks w n) (u : α) :=
  (((w u).a^(3*(2*S.card)):ℝ):ℂ) * gram k h r (fun _ => p) S x x u

lemma rawGram_join (k : ℤ) (h : X.1 ∈ sizes) (r : 0 < ρ) (p : Label)
    (x : Marks w n) (e : Fin m ≃ Bool × S) (u : α) :
    rawGram k h r p S x u = (∏ _i ∈ S, parity 2 p) * rawWord k p (joined x x h r e u) := by
  have q : m = 2*S.card := by
    simpa only [Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe]
      using Fintype.card_congr e
  rw [rawGram,gram_formula,← cross_eq k h r (fun _ => p) x x e,rawWord,mul_left_comm]
  rw [← q]
  rfl

theorem rawGram_cap (k : ℤ) (p : Label) (h : X.1 ∈ sizes) (r : 0 < ρ)
    (S : Finset (Fin n)) (t : x.Approaches H X) : Capped H (rawGram k h r p S x) := by
  let e := (Fintype.equivFin (Bool × S)).symm
  obtain ⟨C,c⟩ := raw_cap k p (X:=doubled (dimensions h r) (projection X S) e)
    (shorter_pos h r) (x:=⟨fun u => (joined x x h r e u).node,fun u => (joined x x h r e u).turns⟩)
    (joined_limit h r e t t)
  refine ⟨‖∏ _i ∈ S, parity 2 p‖*C,?_⟩
  filter_upwards [c] with u a
  rw [rawGram_join k h r p x e,norm_mul]
  exact mul_le_mul_of_nonneg_left a (norm_nonneg _)


lemma cluster_pow (X : Samples n) (a : ℝ) :
    ∏ j ∈ phases X, a^(3*(cluster X univ j).card) = a^(3*n) := by
  have z : ∀ i ∈ (univ : Finset (Fin n)), phaseOf X i ∈ phases X := fun i _ => contains_phase _ _
  have b := prod_fiberwise_of_maps_to z (fun _ => a^3)
  change ∏ j ∈ phases X, ∏ _i ∈ cluster X univ j, a^3 = ∏ _i : Fin n, a^3 at b
  simp only [Finset.prod_const,card_univ,Fintype.card_fin,← pow_mul] at b
  exact b

lemma raw_leg (h : X.1 ∈ sizes) (r : 0 < ρ) (k : ℤ) (p : Label)
    (t : x.Approaches H X) (j : ℝ) :
    ∀ᶠ u in H, (rawGram k h r p (cluster X univ j) x u).re =
      ((w u).a^(3*(cluster X univ j).card))^2 *
      legNorm k ρ (w u) (clusterPort k X ρ (fun _ => p) univ x j u)^2 := by
  filter_upwards [slice_early k h r (fun _ => p) (cluster X univ j) t] with u b
  rw [rawGram,Complex.re_ofReal_mul,gram,legNorm,port_on_short k h r,
    b.square (beta_pos (w u)).le k,← pow_mul, show 3*(2*(cluster X univ j).card) =
      3*(cluster X univ j).card*2 by ring]
  rfl

theorem raw_vanish (a : 0 < n) (h : X.1 ∈ sizes) (z : ShearLabel p)
    (t : x.Approaches H X)
    (d : ∀ {ρ : ℝ} (r : 0 < ρ) (S : Finset (Fin n)), S.Nonempty → Slice X S →
      Tendsto (fun u => (rawGram k h r p S x u).re) H (𝓝 0)) :
    Tendsto (fun u => rawWord k p (x.obs u)) H (𝓝 0) := by
  obtain ⟨ρ,r,s⟩ := choose_split h
  have u : (phases X).Nonempty := ⟨_,contains_phase X ⟨0,a⟩⟩
  let A := clusterPort k X ρ (fun _ => p) univ x
  have b (j : ℝ) (v : j ∈ phases X) : (cluster X univ j).Nonempty := by
    obtain ⟨i,m,rfl⟩ := mem_image.mp v
    exact ⟨i,mem_filter.mpr ⟨m,rfl⟩⟩
  obtain ⟨B,C,_,_,v⟩ := group_control k h r s u
  have g : Tendsto (fun i => (∏ j ∈ phases X, (rawGram k h r p (cluster X univ j) x i).re * B)*C)
      H (𝓝 ((∏ _j ∈ phases X, (0:ℝ)*B)*C)) :=
    (tendsto_finsetProd _ fun j e => (d r _ (b j e) (by_time X univ j)).mul_const B).mul_const C
  rw [prod_eq_zero (f:=fun _ => (0:ℝ)*B) u.choose_spec (zero_mul B),zero_mul] at g
  have e : ∀ᶠ i in H, ∀ j ∈ phases X, Legal ρ (w i) j (A j i) ∧
      (rawGram k h r p (cluster X univ j) x i).re =
        ((w i).a^(3*(cluster X univ j).card))^2 * legNorm k ρ (w i) (A j i)^2 := by
    rw [eventually_all_finset]
    exact fun j _ => (port_valid k h r (fun _ => p) univ t j).and (raw_leg h r k p t j)
  refine limit_of_squares ?_ g
  filter_upwards [e,(x.thermal t).eventually v,long_eq k h r (fun _ => p) univ t] with i f c l
  have y := c (fun j => A j i) (fun j q => (f j q).1)
  rw [rawWord,← shear_borrowed z k ρ x i,← l,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs]
  refine (mul_le_mul_of_nonneg_left y (sq_nonneg _)).trans_eq ?_
  change ((w i).a^(3*n))^2 * _ = _
  rw [← cluster_pow X (w i).a,← prod_pow,← mul_assoc,← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun j q => ?_
  rw [(f j q).2,mul_assoc]


/-- Transfer spreading with a common real normalization at each mesh. -/
theorem scaled_shrink {C : ℝ} {f c : α → ℝ}
    (h : L ∈ sizes) (p : 0 < σ) (q : σ < ρ) (k : ℤ)
    (t : Tendsto w H (approach thermalNode L))
    (g : ∀ l : ℕ, ∃ A : α → Fin l → Input → ℂ,
      (∀ i j, i ≠ j → Tendsto (fun u => (c u:ℂ)*readPair k σ (w u) (A u j) (A u i)) H (𝓝 0)) ∧
      ∀ᶠ u in H, ∀ i, (∃ P, Code k (depth σ (w u)) (A u i) P) ∧
        ‖(c u:ℂ)*readPair k σ (w u) (A u i) (A u i)‖ ≤ C ∧
        (readPair k ρ (w u) (pad (gap ρ σ (w u)) (A u i))
          (pad (gap ρ σ (w u)) (A u i))).re = f u) :
    Tendsto (fun u => c u * f u) H (𝓝 0) := by
  obtain ⟨D,d⟩ := widening h p q k
  apply spread (C:=C) (D:=D)
  intro l
  obtain ⟨A,s,bnd⟩ := g l
  refine ⟨fun u i j => (c u:ℂ)*readPair k σ (w u) (A u j) (A u i),s,?_⟩
  filter_upwards [bnd,t.eventually d] with u a b
  refine ⟨fun i => (a i).2.1,?_⟩
  have m : gap ρ σ (w u) + depth σ (w u) + gap ρ σ (w u) = depth ρ (w u) := by
    have := b.1
    unfold depth width gap; omega
  have y := finite ((beta_pos (w u)).le) k (m:=depth σ (w u)) (2*depth ρ (w u))
    (lengthA (w u)) (lengthB (w u)) (show 0 < gap ρ σ (w u) from Nat.sub_pos_of_lt b.1)
    (A u) (fun i => (a i).1)
  dsimp only at y
  rw [m,show weight _ _ _ _ _ _ = 1 from b.2.1,one_mul] at y
  have v := y.trans (mul_le_mul_of_nonneg_right b.2.2 (by positivity))
  have r (i : Fin l) := (a i).2.2
  unfold readPair shortShape paired doubleShape at r
  unfold pair depth at v
  simp only [r,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at v
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,← Finset.mul_sum]
  rw [mul_left_comm ((l:ℝ)^2),← mul_pow (l:ℝ),mul_left_comm (D^2)]
  exact mul_le_mul_of_nonneg_left v (sq_nonneg _)

def moved (k : ℤ) (h : X.1 ∈ sizes) (a : 0 < σ) (p : Label)
    (S : Finset (Fin n)) (x : Marks w n) (j : Axis) (u : α) (s : ℝ) :=
  ports k X σ (fun _ => p) S x u (step (auxiliary h a (w u)) j s)

lemma moved_short (k : ℤ) (h : X.1 ∈ sizes) (a : 0 < σ) (p : Label)
    (S : Finset (Fin n)) (x : Marks w n) (j : Axis) (u : α) (s : ℝ) :
    pullTest (shortShape σ (w u)) (moved k h a p S x j u s) =
      placed k h a (fun _ => p) S j s x u := port_short k h a _ _ _ _ _

lemma moved_self (k : ℤ) (h : X.1 ∈ sizes) (a : 0 < σ) (p : Label)
    (S : Finset (Fin n)) (x : Marks w n) (g : j ≠ 2) (u : α) (s : ℝ) :
    readPair k σ (w u) (moved k h a p S x j u s) (moved k h a p S x j u s) =
      gram k h a (fun _ => p) S x x u := by
  rw [readPair,moved_short]
  exact place_fixed _ (shift_time (auxiliary h a (w u)) s g) (slice_cont ..) _ _

lemma moved_long (k : ℤ) (h : X.1 ∈ sizes) (a : 0 < σ) (q : σ < ρ) (z : ShearLabel p)
    (S : Finset (Fin n)) (g : j ≠ 2) (t : x.Approaches H X) :
    ∀ᶠ u in H, ∀ s : ℝ, let F := pad (gap ρ σ (w u)) (moved k h a p S x j u s)
      readPair k ρ (w u) F F = gram k h (a.trans q) (fun _ => p) S x x u := by
  filter_upwards [port_long k h a q (fun _ => p) S t] with u c
  intro s
  let v := LocalPhase.node (shortShape ρ (w u)) (step (auxiliary h a (w u)) j s)
  have b : v 2 = 0 := by simp only [v,LocalPhase.node,step_time _ _ g,Nat.cast_zero]
  dsimp only [readPair,moved]
  rw [c,shear_foreign z k h (a.trans q)]
  exact place_fixed v b (slice_cont ..) _ _


lemma moved_pair (k : ℤ) (h : X.1 ∈ sizes) (a : 0 < σ) (p : Label)
    (x : Marks w n) (g : j ≠ 2) (e : Fin m ≃ Bool × S) (r : Bool → ℝ) (u : α) :
    (((w u).a^(3*(2*S.card)):ℝ):ℂ) * readPair k σ (w u)
      (moved k h a p S x j u (r false)) (moved k h a p S x j u (r true)) =
    (∏ _i ∈ S, parity 2 p) * rawWord k p ((duo x x h a j r e).obs u) := by
  have q : m = 2*S.card := by
    simpa only [Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe]
      using Fintype.card_congr e
  rw [readPair,moved_short,moved_short]
  erw [paired_read k h a (fun _ => p) S g r x x u,
    ← duo_read k h a (fun _ => p) x x e,rawWord,mul_left_comm,← q]
  rfl

/-- Reduce a diagonal to translated pairs in a shorter box. -/
theorem pad_zero (h : X.1 ∈ sizes) (a : 0 < σ) (q : σ < ρ) (z : ShearLabel p)
    (e : Fin m ≃ Bool × S) (g : j ≠ 2) (t : x.Approaches H X)
    (v : ∀ r : Bool → ℝ, (∀ i, 0 ≤ r i) →
      Scatter (fun i => X.2 i j) (r false) (r true) →
      Tendsto (fun u => rawWord k p ((duo x x h a j r e).obs u)) H (𝓝 0)) :
    Tendsto (fun u => (rawGram k h (a.trans q) p S x u).re) H (𝓝 0) := by
  obtain ⟨C,b⟩ := rawGram_cap k p h a S t
  simp only [rawGram,Complex.re_ofReal_mul]
  apply scaled_shrink (C:=C) h a q k (x.thermal t)
  intro l
  obtain ⟨r,y,s⟩ := scatter (fun i => X.2 i j) l
  refine ⟨fun u i => moved k h a p S x j u (r i),?_,?_⟩
  · intro i f w'
    let R := fun o : Bool => if o then r i else r f
    have l' := (v R (by intro o; cases o; exact y f; exact y i)
      (s f i w'.symm)).const_mul (∏ _i ∈ S, parity 2 p)
    rw [mul_zero] at l'
    exact l'.congr fun u => (moved_pair k h a p x g e R u).symm
  filter_upwards [b,short_code k h a (fun _ => p) S t,moved_long k h a q z S g t] with u c d f
  intro i
  have o := d _ (step_time (auxiliary h a (w u)) (r i) g)
  refine ⟨code_complex k o.support o.meas o.bounded,?_,congrArg Complex.re (f _)⟩
  rw [moved_self k h a p S x g]
  exact c

end YMCS.Marked.XJ.Match.Cross.Gram.Board
