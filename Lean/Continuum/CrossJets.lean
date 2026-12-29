import CrossCenter

/-!
# Interpolation between even orders

Each even Newton coefficient is a reflected square of an iterated
two-tick difference. Cross pairings give intermediate orders.
Cauchy–Schwarz bounds a geometrically scaledJet sequence between
two even endpoints by its endpoint values.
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


variable {N : Shape} {β : ℝ} {k : ℤ} {m r : ℕ} {e : Cut N r}

lemma jet_succ (f : ℤ → ℝ) (j : ℕ) (t : ℤ) :
    jet f (j+1) t = jet f j (t+1) - jet f j t := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih => exact ih (advance f)

/-- Shifting an insertion by two advances a paired reading by one. -/
def jump (A : Path N) : ℕ → ℤ → Field N → ℂ
  | 0, t => A.atTime t
  | i+1,t => fun U => jump A i (t+2) U - jump A i t U

lemma jump_cont (A : Path N) (i : ℕ) (t : ℤ) : Continuous (jump A i t) := by
  induction i generalizing t with
  | zero => exact A.cont _
  | succ i ih => exact (ih (t+2)).sub (ih t)

lemma jump_early (A : Path N) (c : ℤ) (h : A.Safe e c m) (i : ℕ) (t : ℤ)
    (l : c ≤ t) (u : t + 2*i ≤ c+m) : Early e (jump A i t) := by
  induction i generalizing t with
  | zero => exact h _ (by omega) (by omega)
  | succ i ih => exact (ih (t+2) (by omega) (by omega)).sub (ih t l (by omega))

lemma jump_next (A : Path N) (i : ℕ) (t : ℤ) :
    jump A (i+1) t = fun U => jump A i (t+2) U - jump A i t U := rfl

theorem jump_inner (A : Path N) (β : ℝ) (k : ℤ) (i j : ℕ) (t u w : ℤ) (a : t+u=w+w) :
    (innerRP β k (jump A i t) (jump A j u)).re = jet (A.valAt β k) (i+j) w := by
  induction i generalizing t w with
  | zero =>
    rw [zero_add]
    induction j generalizing u w with
    | zero =>
      rw [jump,jump,A.move _ _ _ _ _ _ a]
      rfl
    | succ j ih =>
      rw [jump_next,inner_sub_right _ _ (jump_cont ..) (jump_cont ..) (jump_cont ..),
        Complex.sub_re,ih (u+2) (w+1) (by omega),ih u w a,jet_succ]
  | succ i ih =>
    rw [jump_next,inner_sub_left _ _ (jump_cont ..) (jump_cont ..) (jump_cont ..),
      Complex.sub_re,ih (t+2) (w+1) (by omega),ih t w a,Nat.succ_add,jet_succ]

theorem jump_square (A : Path N) (b : 0 ≤ β) (k : ℤ) (c : ℤ)
    (h : A.Safe e c m) (i : ℕ) (v : 2*i ≤ m) :
    jet (A.valAt β k) (2*i) c = normRP β k (jump A i c)^2 := by
  rw [two_mul,(jump_early A c h i c le_rfl (by omega)).square b k]
  exact (jump_inner _ _ _ _ _ _ _ _ rfl).symm

def scaledJet (f : ℤ → ℝ) (c : ℤ) (t : ℝ) (i : ℕ) := t^i * jet f i c

theorem jet_mid (A : Path N) (b : 0 ≤ β) (k : ℤ) (c : ℤ) (h : A.Safe e c m)
    {t : ℝ} (z : 0 ≤ t) (i j : ℕ) (v : 2*i ≤ m) (w : 2*j ≤ m) :
    2 * scaledJet (A.valAt β k) c t (i+j) ≤
      scaledJet (A.valAt β k) c t (2*i) + scaledJet (A.valAt β k) c t (2*j) := by
  have x := jump_early A c h i c le_rfl (by omega)
  have y := jump_early A c h j c le_rfl (by omega)
  have a := (Complex.re_le_norm _).trans (rp_schwarz b k x y)
  rw [jump_inner _ _ _ _ _ _ _ c rfl] at a
  unfold scaledJet
  rw [jump_square A b k c h i v,jump_square A b k c h j w,pow_add,mul_comm 2 i,mul_comm 2 j,
    pow_mul,pow_mul]
  have u := mul_le_mul_of_nonneg_left a (show 0 ≤ t^i * t^j by positivity)
  nlinarith only [u,sq_nonneg (t^i * normRP β k (jump A i c) - t^j * normRP β k (jump A j c))]

/-- At a maximum use the nearer endpoint and reflect it across the
maximizer. Both ends of this comparison are even, including when the
maximizer is odd. -/
theorem jet_interval (A : Path N) (b : 0 ≤ β) (k : ℤ) (c : ℤ) (h : A.Safe e c m)
    {t : ℝ} (z : 0 ≤ t) {u v j : ℕ} (d : 2*v ≤ m) (l : 2*u ≤ j) (q : j ≤ 2*v) :
    scaledJet (A.valAt β k) c t j ≤
      max (scaledJet (A.valAt β k) c t (2*u)) (scaledJet (A.valAt β k) c t (2*v)) := by
  let F := scaledJet (A.valAt β k) c t
  have w := mem_Icc.mpr (And.intro l q)
  obtain ⟨i,y,g⟩ := exists_max_image (Icc (2*u) (2*v)) F ⟨j,w⟩
  obtain ⟨a,x⟩ := mem_Icc.mp y
  refine (g j w).trans ?_
  by_cases p : i ≤ u+v
  · have r : 2*F (u+(i-u)) ≤ F (2*u) + F (2*(i-u)) :=
      jet_mid A b k c h z _ _ (by omega) (by omega)
    rw [show u+(i-u)=i by omega] at r
    refine le_max_of_le_left ?_
    change F i ≤ F (2*u)
    linarith only [r,g (2*(i-u)) (mem_Icc.mpr ⟨by omega,by omega⟩)]
  have r : 2*F (v+(i-v)) ≤ F (2*v) + F (2*(i-v)) :=
    jet_mid A b k c h z _ _ (by omega) (by omega)
  rw [show v+(i-v)=i by omega] at r
  refine le_max_of_le_right ?_
  change F i ≤ F (2*v)
  linarith only [r,g (2*(i-v)) (mem_Icc.mpr ⟨by omega,by omega⟩)]


/-! ## Binomial weights on a dyadic interval -/

variable {n l i j : ℕ}

lemma choose_step (n j : ℕ) :
    ((n.choose (j+1)):ℝ) * (j+1:ℝ) = (n.choose j:ℝ) * ((n-j:ℕ):ℝ) := by
  exact_mod_cast Nat.choose_succ_right_eq n j

lemma choose_upper (p : 0 < l) (v : l ≤ j) :
    (n.choose j:ℝ) * (n/(l:ℝ))^l ≤ (n.choose l:ℝ) * (n/(l:ℝ))^j := by
  have t : 0 < (l:ℝ) := Nat.cast_pos.mpr p
  induction j, v using Nat.le_induction with
  | base => exact le_rfl
  | succ j u ih =>
    have a : (n.choose (j+1):ℝ) ≤ n.choose j * (n/(l:ℝ)) := by
      rw [← mul_div_assoc,le_div_iff₀ t]
      calc
        _ ≤ (n.choose (j+1):ℝ) * (j+1:ℝ) := mul_le_mul_of_nonneg_left
          (by exact_mod_cast (show l ≤ j+1 by omega)) (by positivity)
        _ = _ := choose_step n j
        _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le n j)) (by positivity)
    rw [pow_succ,← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right a (by positivity)) ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right ih (by positivity)

lemma choose_lower_step (p : 0 < l) (a : 32*l ≤ n) (z : 3*n ≤ 2*m) (v : j < 2*l) :
    (m.choose j:ℝ) * (23/32 * (n/(l:ℝ))) ≤ (m.choose (j+1):ℝ) := by
  have t : 0 < (l:ℝ) := Nat.cast_pos.mpr p
  have u : (j:ℝ)+1 ≤ 2*l := by exact_mod_cast v
  have q : 23*(n:ℝ) ≤ 16*↑(m-j:ℕ) := by exact_mod_cast (show 23*n ≤ 16*(m-j) by omega)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (j:ℝ)+1)
  rw [choose_step,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left u (by positivity)) ?_
  field_simp
  linarith

lemma choose_lower (p : 0 < l) (a : 32*l ≤ n) (z : 3*n ≤ 2*m) :
    (n.choose l:ℝ) * (69/64:ℝ)^l * (n/(l:ℝ))^l ≤ (m.choose (2*l):ℝ) := by
  have g (i : ℕ) (u : i ≤ l) :
      (m.choose l:ℝ) * (23/32 * (n/(l:ℝ)))^i ≤ (m.choose (l+i):ℝ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,← mul_assoc,← Nat.add_assoc]
      exact (mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)).trans
        (choose_lower_step p a z (by omega))
  rw [two_mul]
  refine le_trans ?_ (g l le_rfl)
  have q := mul_le_mul_of_nonneg_right (scaled_choose z l)
    (show (0:ℝ) ≤ (23/32 * (n/(l:ℝ)))^l by positivity)
  refine le_trans (le_of_eq ?_) q
  rw [mul_comm ((3/2:ℝ)^l),mul_assoc (n.choose l:ℝ),mul_assoc (n.choose l:ℝ),← mul_pow,← mul_pow]
  congr 2
  ring


lemma power_slack (u : j ≤ 2*l) : (33/32:ℝ)^j ≤ (69/64:ℝ)^l := by
  refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 33/32) u).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

/-- Two binomially weighted moments with even orders l and 2l pay
for an entire dyadic interval at a smaller distance. -/
theorem jet_dyadic (A : Path N) (b : 0 ≤ β) (k : ℤ) (c : ℤ) (h : A.Safe e c m)
    (s : SymmetricAt (A.valAt β k) c m)
    (p : 0 < l) (a : 32*l ≤ n) (z : 3*n ≤ 2*m) (u : l ≤ j) (v : j ≤ 2*l)
    (d : Even l) {C : ℝ}
    (x : addend (A.valAt β k) c m l ≤ C) (y : addend (A.valAt β k) c m (2*l) ≤ C) :
    (33/32:ℝ)^j * addend (A.valAt β k) c n j ≤ C := by
  let F := A.valAt β k
  let t := (n:ℝ)/l
  let D := (n.choose l:ℝ) * (69/64:ℝ)^l
  have t₀ : 0 < t := div_pos (by exact_mod_cast (show 0 < n by omega)) (by positivity)
  have D₀ : 0 ≤ D := by unfold D; positivity
  have g : AbsoluteAt F c m := absolute_path A b k c h s
  have q : D ≤ (m.choose l:ℝ) := by
    unfold D
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 69/64)
      (by norm_num : (69/64:ℝ) ≤ 3/2) l) (by positivity)).trans (scaled_choose z l)
  have q' : D * t^l ≤ (m.choose (2*l):ℝ) := choose_lower p a z
  have r : scaledJet F c t j ≤ max (scaledJet F c t l) (scaledJet F c t (2*l)) := by
    obtain ⟨w,e⟩ := d
    have r := jet_interval A b k c h t₀.le (u:=w) (v:=l) (j:=j) (by omega) (by omega) v
    rwa [show 2*w = l by omega] at r
  apply le_of_mul_le_mul_right _ (pow_pos t₀ l)
  calc
    _ = (33/32:ℝ)^j * ((n.choose j:ℝ) * t^l) * jet F j c := by unfold addend F; ring
    _ ≤ (69/64:ℝ)^l * ((n.choose l:ℝ) * t^j) * jet F j c :=
      mul_le_mul_of_nonneg_right (mul_le_mul (power_slack v) (choose_upper p u)
        (by positivity) (by positivity)) (g _ (by omega))
    _ = D * scaledJet F c t j := by unfold D scaledJet; ring
    _ ≤ D * max (scaledJet F c t l) (scaledJet F c t (2*l)) :=
      mul_le_mul_of_nonneg_left r D₀
    _ ≤ C * t^l := by
      rw [mul_max_of_nonneg _ _ D₀]
      apply max_le
      · rw [scaledJet,mul_left_comm,mul_comm C]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right q (g _ (by omega))).trans x) (by positivity)
      rw [scaledJet,two_mul,pow_add]
      calc
        _ = (D*t^l * jet F (l+l) c) * t^l := by ring
        _ ≤ _ := by
          rw [← two_mul]
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_right q' (g _ (by omega))).trans y) (by positivity)

/-- The bracket for order one uses only the zeroth and second moments. -/
theorem jet_one (A : Path N) (b : 0 ≤ β) (k : ℤ) (c : ℤ) (h : A.Safe e c m)
    (s : SymmetricAt (A.valAt β k) c m) (a : 32 ≤ n) (z : 3*n ≤ 2*m) {C : ℝ}
    (x : addend (A.valAt β k) c m 0 ≤ C) (y : addend (A.valAt β k) c m 2 ≤ C) :
    addend (A.valAt β k) c n 1 ≤ C := by
  have q : n^2 ≤ m.choose 2 := by
    have w := Nat.choose_succ_right_eq m 1
    rw [Nat.choose_one_right] at w
    have t : m-1+1 = m := by omega
    nlinarith [show 3*n ≤ 2*(m-1)+2 by omega]
  have r := jet_interval A b k c h (Nat.cast_nonneg (α:=ℝ) n)
    (u:=0) (v:=1) (j:=1) (by omega) (by omega) (by omega)
  rw [addend,Nat.choose_one_right]
  simp only [scaledJet,pow_one,mul_zero,pow_zero,one_mul,mul_one] at r
  refine r.trans (max_le ?_ ?_)
  · simpa only [addend,Nat.choose_zero_right,Nat.cast_one,one_mul] using x
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast q : (n:ℝ)^2 ≤ m.choose 2)
    ((absolute_path A b k c h s) 2 (by omega))).trans y


def SparseOrder (i : ℕ) := i = 0 ∨ ∃ d : ℕ, i = 2^(d+1)

lemma SparseOrder.even (s : SparseOrder i) : Even i := by
  rcases s with rfl|⟨d,rfl⟩
  · exact ⟨0,rfl⟩
  exact ⟨2^d,by rw [pow_succ,mul_two]⟩

lemma dyadic_bracket (v : 2 ≤ j) :
    ∃ l, 0 < l ∧ l ≤ j ∧ j ≤ 2*l ∧ SparseOrder l ∧ SparseOrder (2*l) := by
  have a : 1 ≤ Nat.log 2 j := Nat.le_log_of_pow_le (by decide) v
  refine ⟨2^(Nat.log 2 j),by positivity,Nat.pow_log_le_self _ (by omega),?_,?_,?_⟩
  · rw [← pow_succ']
    exact (Nat.lt_pow_succ_log_self (by decide) _).le
  · exact Or.inr ⟨Nat.log 2 j - 1,by rw [Nat.sub_add_cancel a]⟩
  exact Or.inr ⟨_,(pow_succ' 2 (Nat.log 2 j)).symm⟩

theorem sparse_sum (A : Path N) (b : 0 ≤ β) (k : ℤ) (c : ℤ) (h : A.Safe e c m)
    (s : SymmetricAt (A.valAt β k) c m) (z : 3*n ≤ 2*m)
    {d : ℕ} (p : 1 ≤ d) (a : 32*d ≤ n) {C : ℝ} (t : 0 ≤ C)
    (u : ∀ j ≤ 2*d, SparseOrder j → addend (A.valAt β k) c m j ≤ C) :
    partialSum (A.valAt β k) c n d ≤ 66*C := by
  have f (j : ℕ) (w : j < d) : (33/32:ℝ)^j * addend (A.valAt β k) c n j ≤ 2*C := by
    have x := u 0 (by omega) (Or.inl rfl)
    rcases j with _|_|j
    · simp only [pow_zero,one_mul,addend,Nat.choose_zero_right,Nat.cast_one] at x ⊢
      linarith
    · have y := u 2 (by omega) (Or.inr ⟨0,rfl⟩)
      have g := jet_one A b k c h s (by omega) z x y
      rw [pow_one]
      linarith
    obtain ⟨l,q,e,r,o,i⟩ := dyadic_bracket (show 2 ≤ j+2 by omega)
    exact (jet_dyadic A b k c h s q (by omega) z e r o.even (u l (by omega) o)
      (u _ (by omega) i)).trans (by linarith)
  have g : partialSum (A.valAt β k) c n d ≤ ∑ j ∈ range d, (32/33:ℝ)^j * (2*C) := by
    apply sum_le_sum
    intro j w
    have q := mul_le_mul_of_nonneg_left (f j (mem_range.mp w)) (by positivity : 0 ≤ (32/33:ℝ)^j)
    rw [← mul_assoc,← mul_pow,show (32/33:ℝ)*(33/32) = 1 by norm_num,one_pow,one_mul] at q
    exact q
  refine g.trans ?_
  rw [← sum_mul,geom_sum_eq (by norm_num : (32/33:ℝ) ≠ 1),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ t
  rw [div_mul_eq_mul_div,div_le_iff_of_neg (by norm_num : (32/33:ℝ)-1 < 0)]
  linarith only [show 0 ≤ (32/33:ℝ)^d by positivity]

end YMCS.Marked.XJ.Match.Cross.Gram.Board
