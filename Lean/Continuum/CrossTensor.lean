import CrossOpposite

/-!
# Reflection positivity for two independent signed copies

Tensor the complex reflection forms before taking linear combinations.
For a chosen subset of the eight corners, put a difference of fields
there and the first centered field elsewhere.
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


open Matrix
open scoped Kronecker MatrixOrder

variable {ι : Type} [Fintype ι] {A : Matrix ι ι ℂ}

theorem form_psd (h : formPositive A) : A.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · apply Matrix.ext
    intro i j
    rw [Matrix.conjTranspose_apply,Complex.star_def,LinkRP.adjoint_entry h i j,starRingEnd_self_apply]
  intro x
  apply (h (fun i => conj (x i))).trans_eq
  simp only [dotProduct,Pi.star_apply,Complex.star_def,Matrix.mulVec,mul_sum,
    starRingEnd_self_apply]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem psd_form (h : A.PosSemidef) : formPositive A := by
  intro c
  apply (h.dotProduct_mulVec_nonneg (fun i => conj (c i))).trans_eq
  simp only [dotProduct,Pi.star_apply,Complex.star_def,Matrix.mulVec,mul_sum,
    starRingEnd_self_apply]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma product_psd {B : Matrix ι ι ℂ} (a : formPositive A) (b : formPositive B) :
    (Matrix.of fun i j => A i j * B i j).PosSemidef :=
  ((form_psd a).kronecker (form_psd b)).submatrix (fun i => (i,i))

variable {S T R P Q : Finset Vertex} {r : ℕ} {o : Mesh 1} {x : Site o.sides}

/-- Contribution when the second field is chosen exactly on S. -/
def splitRead (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides) (S : Finset Vertex) :=
  read k p o x S * read k p o x (univ \ S)

/-- T is the set of difference insertions. -/
def mixedRead (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides) (T : Finset Vertex) :=
  ∑ S ∈ T.powerset, (-1:ℂ)^S.card * splitRead k p o x S

lemma front_iff : Front T ↔ T ⊆ face := by
  simp [Front,subset_iff,face]

lemma join_low (_a : Front T) (b : Front S) {v : Vertex} (c : v 2 = false) :
    v ∈ join T S ↔ v ∈ T := by
  have h : flip 2 v ∉ S := fun g => by simpa [flip,c] using b _ g
  rw [join,mem_union,flip_mem]
  simp [h]

lemma join_high (a : Front T) (_b : Front S) {v : Vertex} (c : v 2 = true) :
    v ∈ join T S ↔ flip 2 v ∈ S := by
  have h : v ∉ T := fun g => by simpa [c] using a _ g
  rw [join,mem_union,flip_mem]
  simp [h]

lemma join_rest (a : Front T) (b : Front S) :
    join (face \ T) (face \ S) = univ \ join T S := by
  have l : Front (face \ T) := front_iff.mpr sdiff_subset
  have h : Front (face \ S) := front_iff.mpr sdiff_subset
  ext v
  cases c : v 2
  · rw [join_low l h c,Finset.mem_sdiff,Finset.mem_sdiff,join_low a b c]
    simp [face,c]
  rw [join_high l h c,Finset.mem_sdiff,Finset.mem_sdiff,join_high a b c]
  simp [face,flip,c]

lemma split_inner (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides)
    (a : Front T) (b : Front S) :
    innerRP (beta 1 o.a) k (insertions k p o x T) (insertions k p o x S) *
    innerRP (beta 1 o.a) k (insertions k p o x (face \ T)) (insertions k p o x (face \ S)) =
      splitRead k p o x (join T S) := by
  have q : parity 2 p ^ 4 = 1 := by unfold parity; split <;> norm_num
  rw [pair_read_eq k p o x a b,
    pair_read_eq k p o x (front_iff.mpr sdiff_subset) (front_iff.mpr sdiff_subset),
    mul_mul_mul_comm,prod_const,prod_const,← pow_add,add_comm S.card,
    card_sdiff_add_card_eq_card (front_iff.mp b),face_count,q,one_mul,join_rest a b]
  rfl

def pairMatrix (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides) :
    Matrix (Finset Vertex) (Finset Vertex) ℂ :=
  Matrix.of fun T S => splitRead k p o x (join (face ∩ T) (face ∩ S))

theorem pairMatrix_pos (k : ℤ) (p : Label) (e : Cut o.sides r) (q : LinkRP.margin r 2 x) :
    (pairMatrix k p o x).PosSemidef := by
  let F := fun T : Finset Vertex => insertions k p o x (face ∩ T)
  let G := fun T : Finset Vertex => insertions k p o x (face \ (face ∩ T))
  have a := form e (beta_pos o).le k F
    (fun _ => front_early k p e q (front_iff.mpr inter_subset_left))
  have b := form e (beta_pos o).le k G
    (fun _ => front_early k p e q (front_iff.mpr sdiff_subset))
  have y : pairMatrix k p o x = Matrix.of (fun T S =>
      innerRP (beta 1 o.a) k (F T) (F S) * innerRP (beta 1 o.a) k (G T) (G S)) := by
    ext T S
    exact (split_inner k p o x (front_iff.mpr inter_subset_left)
      (front_iff.mpr inter_subset_left)).symm
  rw [y]
  exact product_psd (A:=Matrix.of (fun T S => innerRP (beta 1 o.a) k (F T) (F S)))
    (B:=Matrix.of (fun T S => innerRP (beta 1 o.a) k (G T) (G S))) a b


lemma take_front (T : Finset Vertex) {v : Vertex} (c : v 2 = false) :
    v ∈ frontPart false T ↔ v ∈ T := by simp [frontPart,c]

lemma take_back (T : Finset Vertex) {v : Vertex} (c : v 2 = false) :
    v ∈ frontPart true T ↔ flip 2 v ∈ T := by simp [frontPart,c]

lemma part_join (T : Finset Vertex) : join (frontPart false T) (frontPart true T) = T := by
  ext v; rw [join_parts,copy_mem]; cases v 2 <;> simp

lemma front_join (a : Front T) (b : Front S) : frontPart false (join T S) = T := by
  ext v
  cases c : v 2
  · rw [take_front _ c,join_low a b c]
  have h : v ∉ T := fun g => by simpa [c] using a _ g
  simp [frontPart,c,h]

lemma back_join (a : Front T) (b : Front S) : frontPart true (join T S) = S := by
  ext v
  cases c : v 2
  · rw [take_back _ c,join_high a b (by simp [flip,c]),flip_self]
  have h : v ∉ S := fun g => by simpa [c] using b _ g
  simp [frontPart,c,h]

lemma joined_subset (a : P ⊆ T) (b : Q ⊆ S) : join P Q ⊆ join T S :=
  union_subset_union a (image_mono _ b)

lemma front_subset (a : Front T) (b : Front S) (h : R ⊆ join T S) :
    frontPart false R ⊆ T ∧ frontPart true R ⊆ S := by
  constructor
  · intro v u
    have c := part_front _ _ _ u
    exact (join_low a b c).mp (h ((take_front _ c).mp u))
  intro v u
  have c := part_front _ _ _ u
  have t := (join_high a b (v:=flip 2 v) (by simp [flip,c])).mp (h ((take_back _ c).mp u))
  rwa [flip_self] at t

lemma sum_join (a : Front T) (b : Front S) (F : Finset Vertex → ℂ) :
    (∑ R ∈ (join T S).powerset, F R) =
      ∑ P ∈ T.powerset, ∑ Q ∈ S.powerset, F (join P Q) := by
  symm
  rw [← sum_product' (f:=fun P Q => F (join P Q))]
  refine sum_bij' (fun g _ => join g.1 g.2) (fun R _ => (frontPart false R,frontPart true R))
    ?_ ?_ ?_ (fun R _ => part_join R) (fun _ _ => rfl)
  · intro g u
    obtain ⟨p,q⟩ := mem_product.mp u
    exact mem_powerset.mpr (joined_subset (mem_powerset.mp p) (mem_powerset.mp q))
  · intro R u
    obtain ⟨p,q⟩ := front_subset a b (mem_powerset.mp u)
    exact mem_product.mpr ⟨mem_powerset.mpr p,mem_powerset.mpr q⟩
  intro g u
  obtain ⟨p,q⟩ := mem_product.mp u
  have l := front_iff.mpr ((mem_powerset.mp p).trans (front_iff.mp a))
  have h := front_iff.mpr ((mem_powerset.mp q).trans (front_iff.mp b))
  exact Prod.ext (front_join l h) (back_join l h)


def signs : Matrix (Finset Vertex) (Finset Vertex) ℂ :=
  Matrix.of fun T S => if S ⊆ T then (-1:ℂ)^S.card else 0

def mixedMatrix (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides) :=
  signs * pairMatrix k p o x * signsᴴ

theorem mixed_form (k : ℤ) (p : Label) (e : Cut o.sides r) (q : LinkRP.margin r 2 x) :
    formPositive (mixedMatrix k p o x) :=
  psd_form ((pairMatrix_pos k p e q).mul_mul_conjTranspose_same signs)

lemma signs_sum (F : Finset Vertex → ℂ) (T : Finset Vertex) :
    ∑ S, signs T S * F S = ∑ S ∈ T.powerset, (-1:ℂ)^S.card * F S := by
  have g : univ.filter (fun S => S ⊆ T) = T.powerset := by ext; simp
  simp only [signs,Matrix.of_apply,ite_mul,zero_mul,← sum_filter,g]

lemma mixedMatrix_entry (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides)
    (a : Front T) (b : Front S) : mixedMatrix k p o x T S = mixedRead k p o x (join T S) := by
  let A := pairMatrix k p o x
  have z (i : Finset Vertex) : signsᴴ i S = signs S i := by
    simp only [conjTranspose_apply,signs,Matrix.of_apply]
    split <;> simp
  have e : mixedMatrix k p o x T S =
      ∑ P, signs T P * ∑ Q, signs S Q * A P Q := by
    rw [mixedMatrix,mul_assoc,Matrix.mul_apply]
    refine sum_congr rfl fun P _ => congrArg _ ?_
    rw [Matrix.mul_apply]
    exact sum_congr rfl fun Q _ => by rw [z,mul_comm]
  rw [e,mixedRead,sum_join a b,signs_sum]
  apply sum_congr rfl
  intro P u
  rw [signs_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro Q v
  have l := (mem_powerset.mp u).trans (front_iff.mp a)
  have h := (mem_powerset.mp v).trans (front_iff.mp b)
  have g : (join P Q).card = P.card + Q.card := by
    rw [join,card_union_of_disjoint (disjoint (front_iff.mpr l) (front_iff.mpr h)),
      card_image_of_injective _ (flip_inj 2)]
  rw [g,pow_add,mul_assoc]
  simp only [A,pairMatrix,Matrix.of_apply,inter_eq_right.mpr l,inter_eq_right.mpr h]

theorem mixed_positive (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides) (h : Interior x) :
    0 ≤ mixedRead k p o x univ := by
  obtain ⟨r,e,v⟩ := h 2
  have t := diag_pos (mixed_form (o:=o) (x:=x) k p (r:=r) e v) face
  rwa [mixedMatrix_entry _ _ _ _ face_front face_front,face_join] at t

def MixedCS (j : Axis) : Prop :=
  ∀ (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides), Interior x → ∀ T : Finset Vertex,
    ‖mixedRead k p o x T‖^2 ≤
      ‖mixedRead k p o x (copyFace j false T)‖ * ‖mixedRead k p o x (copyFace j true T)‖

theorem mixed_time : MixedCS 2 := by
  intro k p o x h T
  obtain ⟨r,e,v⟩ := h 2
  have b := mixed_form (o:=o) (x:=x) k p (r:=r) e v
  have u := LinkRP.schwarz b (frontPart false T) (frontPart true T)
  have g := u.trans (mul_le_mul (Complex.re_le_norm _) (Complex.re_le_norm _)
    (Complex.nonneg_iff.mp (diag_pos b _)).1 (norm_nonneg _))
  have same (a : Bool) : join (frontPart a T) (frontPart a T) = copyFace 2 a T := by
    ext v; rw [join_parts,ite_self]
  simpa only [mixedMatrix_entry k p o x (part_front _ _) (part_front _ _),part_join,same] using g


lemma turn_rest (T : Finset Vertex) :
    univ \ T.image turn = (univ \ T).image turn := by
  ext v
  obtain ⟨u,rfl⟩ := (Finite.injective_iff_surjective.mp turn_inj) v
  rw [turn_mem,Finset.mem_sdiff,Finset.mem_sdiff,turn_mem]
  simp

lemma turn_mixed (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides) (T : Finset Vertex) :
    mixedRead k (backLabel p) (rotateGrid o) (rotateNode x) (T.image turn) =
    mixedRead k p o x T := by
  symm
  unfold mixedRead
  apply sum_bij (fun S _ => S.image turn)
  · exact fun _ u => mem_powerset.mpr (image_mono _ (mem_powerset.mp u))
  · intro S _ R _ e
    ext v
    rw [← turn_mem (T:=S),← turn_mem (T:=R),e]
  · intro S u
    let R := T.filter (fun v => turn v ∈ S)
    refine ⟨R,mem_powerset.mpr (filter_subset ..),?_⟩
    ext v
    obtain ⟨w,rfl⟩ := (Finite.injective_iff_surjective.mp turn_inj) v
    rw [turn_mem,show w ∈ R ↔ _ from mem_filter]
    exact and_iff_right_of_imp fun h => (turn_mem w).mp (mem_powerset.mp u h)
  intro S _
  rw [card_image_of_injective _ turn_inj,splitRead,splitRead,turn_rest,turn_read,turn_read]

lemma MixedCS.cycle {j : Axis} (h : MixedCS j) : MixedCS (cyc j) := by
  intro k p o x b T
  have g := h k (backLabel p) (rotateGrid o) (rotateNode x) (fun a => b (cyc a)) (T.image turn)
  rwa [← turn_copy,← turn_copy,turn_mixed,turn_mixed,turn_mixed] at g

theorem mixed_cs (j : Axis) : MixedCS j := by
  fin_cases j
  · exact mixed_time.cycle
  · exact mixed_time.cycle.cycle
  exact mixed_time

lemma empty_read (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides) :
    read k p o x ∅ = 1 := by
  rw [read,show insertions k p o x ∅ = fun _ => 1 from
    funext fun _ => prod_empty,normalized (beta_pos o).le]

lemma empty_mixed (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides) :
    mixedRead k p o x ∅ = read k p o x univ := by simp [mixedRead,splitRead,empty_read]

lemma singleton_read (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides) (v : Vertex) :
    read k p o x {v} = 0 := by
  unfold read insertions
  simp only [prod_singleton]
  rw [← LeafTest.curvature_eq]
  exact mean_zero (beta_pos o).le k ((LeafTest.curvature ..).cont _)

lemma singleton_mixed (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides) (v : Vertex) :
    mixedRead k p o x {v} = read k p o x univ := by
  rw [mixedRead,show ({v} : Finset Vertex) = insert v ∅ by rfl,
    sum_powerset_insert (notMem_empty v)]
  simp [splitRead,empty_read,singleton_read]

/-- Each choice of a second-copy subset has absolute contribution
bounded by the single-copy reading, even if that reading vanishes. -/
theorem split_upper (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides) (h : Interior x)
    (S : Finset Vertex) : ‖splitRead k p o x S‖ ≤ ‖read k p o x univ‖ := by
  apply le_of_pow_le_pow_left₀ (n:=8) (by decide) (norm_nonneg _)
  rw [splitRead,norm_mul,mul_pow]
  refine (mul_le_mul (chessboard_pow k p o x h S) (chessboard_pow k p o x h (univ \ S))
    (by positivity) (by positivity)).trans_eq ?_
  rw [← pow_add,add_comm,card_sdiff_add_card_eq_card (subset_univ _),card_univ,vertex_count]

theorem mixed_upper (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides) (h : Interior x) :
    ‖mixedRead k p o x univ‖ ≤ 256 * ‖read k p o x univ‖ := by
  unfold mixedRead
  refine (norm_sum_le ..).trans ?_
  calc
    _ ≤ ∑ _S ∈ (univ : Finset Vertex).powerset, ‖read k p o x univ‖ := by
      apply sum_le_sum
      intro S _
      rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
      exact split_upper k p o x h S
    _ = _ := by rw [sum_const,card_powerset,card_univ,vertex_count,nsmul_eq_mul]; norm_num


lemma mixed_exponents (i : Axis) (T : Finset Vertex) (B D : ℝ) :
    (D^T.card * B^(8-T.card))^2 =
      D^(copyFace i false T).card * B^(8-(copyFace i false T).card) *
      (D^(copyFace i true T).card * B^(8-(copyFace i true T).card)) := by
  have q (R : Finset Vertex) : R.card ≤ 8 := by
    rw [← vertex_count]; exact card_le_univ R
  have u := q T
  have v := q (copyFace i false T)
  have w := q (copyFace i true T)
  have a := copied_card i T
  rw [mul_mul_mul_comm (D^_),← pow_add,← pow_add,a,sq,mul_mul_mul_comm,← pow_add,← pow_add]
  congr 2
  omega

/-- A mixed chessboard with either a single field or a difference at
each vertex. A zero endpoint needs no division. -/
theorem mixed_chessboard (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides) (h : Interior x)
    (T : Finset Vertex) : ‖mixedRead k p o x T‖^8 ≤
      ‖mixedRead k p o x univ‖^T.card * ‖read k p o x univ‖^(8-T.card) := by
  let B := ‖read k p o x univ‖
  let D := ‖mixedRead k p o x univ‖
  have z : 0 ≤ B := norm_nonneg _
  have q : 0 ≤ D := norm_nonneg _
  have g (J : Finset Axis) : ∀ T : Finset Vertex, (∀ j, j ∉ J → ClosedOn j T) →
      ‖mixedRead k p o x T‖^8 ≤ D^T.card * B^(8-T.card) := by
    induction J using Finset.induction_on with
    | empty =>
      intro R c
      rcases R.eq_empty_or_nonempty with rfl|t
      · simp only [empty_mixed,card_empty,pow_zero,one_mul,tsub_zero,B,le_refl]
      rw [closed_all t (fun j => c j (notMem_empty _)),card_univ,vertex_count,
        tsub_self,pow_zero,mul_one]
    | @insert i J _ ih =>
      intro R c
      have bound (b : Bool) : ‖mixedRead k p o x (copyFace i b R)‖^8 ≤
          D^(copyFace i b R).card * B^(8-(copyFace i b R).card) := by
        apply ih
        intro j d
        by_cases v : j = i
        · subst j; exact closed_copy i b R
        exact keep_closed (c j (by simp [d,v])) i b
      apply le_of_sq_le_sq _ (by positivity)
      rw [← pow_mul, Nat.mul_comm 8 2, pow_mul,mixed_exponents i]
      have y := pow_le_pow_left₀ (sq_nonneg _) (mixed_cs i k p o x h R) 8
      rw [mul_pow] at y
      exact y.trans (mul_le_mul (bound false) (bound true) (by positivity) (by positivity))
  exact g univ T (fun _ a => False.elim (a (mem_univ _)))

/-- Replacing just one factor by the difference has no effect on
the integral because the second field is centered. -/
theorem mixed_lower (k : ℤ) (p : Label) (o : Mesh 1) (x : Site o.sides) (h : Interior x) :
    ‖read k p o x univ‖ ≤ ‖mixedRead k p o x univ‖ := by
  have g := mixed_chessboard k p o x h {fun _ => false}
  rw [singleton_mixed,card_singleton,pow_one,show 8-1=7 by decide,pow_succ'] at g
  rcases (norm_nonneg (read k p o x univ)).eq_or_lt with e|v
  · rw [← e]; exact norm_nonneg _
  exact le_of_mul_le_mul_right g (pow_pos v 7)

end YMCS.Marked.XJ.Match.Cross.Gram.Board
