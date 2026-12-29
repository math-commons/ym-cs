import DepthTail
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Transfer from a common grid on a band to the bare scalar.
Here H B F n is a reading on the grid chosen for the band starting at B.
The proof never asks for continuity of this reading. -/
set_option autoImplicit false
open Set Filter
namespace YMCS.Depth

abbrev Table := ℝ → ℝ → ℕ → ℝ

def Accurate (l : ℝ) (D : ℝ → ℝ) (H : Table) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ B : ℝ in atTop, ∀ F, B ≤ F → F < B*l →
    ∀ n, |H B F n - D (F*l^n)| ≤ ε

/-- The two depths correspond to a quotient of powers and to a power. -/
def First (l m : ℝ) (H : Table) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ C : ℝ, ∃ B : ℝ, C ≤ B ∧ ∃ d : ℕ,
    ∀ F, B ≤ F → F < B*l → ∀ n : ℕ, d ≤ n → ∀ k i : ℕ, F*l^(n+k) = m^i →
      |H B F n - H B F (n+k)| ≤ ε

/-- Only one direction of the consecutive difference is tested. The
band endpoint and the start of the run may depend on its finite length. -/
def Second (m : ℝ) (G : Table) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ K A : ℕ, ∃ h : ℕ, A ≤ h ∧ ∃ j : ℕ,
    ∀ n : ℕ, j ≤ n → n < j+K → G (m^h) (m^h) (n+1) - G (m^h) (m^h) n ≤ ε

/-- Paper condition (9n). -/
def RationalDepth (l : ℝ) (H : Table) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ C : ℝ, ∃ B : ℝ, C ≤ B ∧ ∃ d : ℕ,
    ∀ q : ℚ, B ≤ (q:ℝ) → (q:ℝ) < B*l →
      ∀ n n' : ℕ, d ≤ n → d ≤ n' → |H B q n - H B q n'| ≤ ε

/-- Paper condition (9o). -/
def PowerDepth (m : ℝ) (G : Table) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ A : ℕ, ∃ h : ℕ, A ≤ h ∧ ∃ d : ℕ,
    ∀ n n' : ℕ, d ≤ n → d ≤ n' →
      |G (m^h) (m^h) n - G (m^h) (m^h) n'| ≤ ε

variable {l m : ℝ} {D : ℝ → ℝ} {H G : Table}

theorem RationalDepth.first {a b : ℕ} (h : RationalDepth a H) (ha : 1 < a) :
    First a b H := by
  intro ε he C
  obtain ⟨B,c,d,g⟩ := h ε he C
  refine ⟨B,c,d,fun F p q n dn k i y => ?_⟩
  let r : ℚ := (b:ℚ)^i/(a:ℚ)^(n+k)
  have ap : 0 < a := by omega
  have e : (r:ℝ) = F := by
    dsimp [r]
    rw [Rat.cast_div,Rat.cast_pow,Rat.cast_pow,Rat.cast_natCast,Rat.cast_natCast,← y,
      mul_div_cancel_right₀ _ (by positivity)]
  simpa only [e] using g r (e.symm ▸ p) (e.symm ▸ q) n (n+k) dn (by omega)

theorem PowerDepth.second (h : PowerDepth m G) : Second m G := by
  intro ε he K A
  obtain ⟨a,c,d,g⟩ := h ε he A
  exact ⟨a,c,d,fun n p _ => (abs_le.mp (g (n+1) n (by omega) p)).2⟩

lemma split_power (hl : 1 < l) {B x : ℝ} {d : ℕ} (p : 0 < B) (b : B*l^d ≤ x) :
    ∃ F : ℝ, ∃ n : ℕ, B ≤ F ∧ F < B*l ∧ d ≤ n ∧ F*l^n = x := by
  have lp := zero_lt_one.trans hl
  have c : l^d ≤ x/B := (le_div_iff₀ p).mpr (by rwa [mul_comm])
  obtain ⟨n,u,v⟩ := exists_nat_pow_near ((one_le_pow₀ hl.le).trans c) hl
  rw [le_div_iff₀ p] at u
  have g : d ≤ n := by
    by_contra! hn
    exact v.not_ge ((pow_le_pow_right₀ hl.le (Nat.succ_le_of_lt hn)).trans c)
  rw [div_lt_iff₀ p,pow_succ] at v
  refine ⟨x/l^n,n,?_,?_,g,div_mul_cancel₀ _ (by positivity)⟩
  · rwa [le_div_iff₀ (by positivity),mul_comm]
  rw [div_lt_iff₀ (by positivity)]
  exact v.trans_eq (by ring)

lemma three_errors {x y s t ε : ℝ} (a : |s-x| ≤ ε/3) (b : |t-y| ≤ ε/3)
    (c : |s-t| ≤ ε/3) : |x-y| ≤ ε := by
  rw [abs_le] at a b c ⊢
  constructor <;> linarith only [a,b,c]

theorem First.shadow (h : First l m H) (a : Accurate l D H) (hl : 1 < l) :
    Shadow l m D (fun i => D (m^i)) := by
  intro ε he
  have e : 0 < ε/3 := by positivity
  obtain ⟨T,g⟩ := eventually_atTop.mp (a _ e)
  obtain ⟨B,c,d,u⟩ := h _ e (max T 1)
  have bp := zero_lt_one.trans_le ((le_max_right _ _).trans c)
  have lp := zero_lt_one.trans hl
  refine ⟨B*l^d,fun i k b => ?_⟩
  obtain ⟨F,n,p,q,j,w⟩ := split_power hl bp b
  have z : F*l^(n+k) = m^i := by
    rw [pow_add,← mul_assoc,w,div_mul_cancel₀ _ (by positivity)]
  have f := g B ((le_max_left _ _).trans c) F p q
  have v := three_errors (f n) (f (n+k)) (u F p q n j k i z)
  rwa [w,z] at v

theorem Second.runs (h : Second m G) (a : Accurate m D G) (hm : 1 < m) :
    Runs (fun i => D (m^i)) := by
  intro ε he K J
  have e : 0 < ε/3 := by positivity
  have mp := zero_lt_one.trans hm
  obtain ⟨A,w⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hm).eventually (a _ e))
  obtain ⟨r,b,j,u⟩ := h _ e K (max A J)
  have p : m^r < m^r*m := lt_mul_of_one_lt_right (by positivity) hm
  have g := w r ((le_max_left _ _).trans b) _ le_rfl p
  refine ⟨r+j,by omega,fun i lo hi => ?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show r ≤ i by omega)
  have x := g n
  have y := g (n+1)
  have v := u n (by omega) (by omega)
  rw [← pow_add,← add_assoc] at y
  rw [← pow_add] at x
  linarith only [(abs_le.mp x).2,(abs_le.mp y).1,v]

theorem compare_bands (hl : 1 < l) (hm : 1 < m) (irr : Irrational (Real.log m / Real.log l))
    (right : ∀ x, 0 < x → ContinuousWithinAt D (Ioi x) x)
    (a : Accurate l D H) (b : Accurate m D G)
    (u : First l m H) (v : Second m G) : TailSmall D :=
  (u.shadow a hl).tail (v.runs b hm) hl hm irr right


theorem TailSmall.band (h : TailSmall D) (a : Accurate l D H) (hl : 1 < l)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ B : ℝ in atTop, ∀ F, B ≤ F → F < B*l → ∀ F', B ≤ F' → F' < B*l →
      ∀ n n' : ℕ, |H B F n - H B F' n'| ≤ ε := by
  have e : 0 < ε/3 := by positivity
  obtain ⟨T,z⟩ := h _ e
  filter_upwards [a _ e,eventually_ge_atTop T,eventually_ge_atTop (0:ℝ)]
    with B f b p F x y G r s n j
  have u (X : ℝ) (c : B ≤ X) (i : ℕ) : T ≤ X*l^i :=
    (b.trans c).trans (le_mul_of_one_le_right (p.trans c) (one_le_pow₀ hl.le))
  exact three_errors (by rw [abs_sub_comm]; exact f F x y n)
    (by rw [abs_sub_comm]; exact f G r s j) (z _ _ (u F x n) (u G r j))

theorem TailSmall.rationalDepth (h : TailSmall D) (a : Accurate l D H) (hl : 1 < l) :
    RationalDepth l H := by
  intro ε e C
  obtain ⟨B,b,g⟩ := ((eventually_ge_atTop C).and (h.band a hl e)).exists
  exact ⟨B,b,0,fun q x y n j _ _ => g q x y q x y n j⟩

theorem TailSmall.powerDepth (h : TailSmall D) (b : Accurate m D G) (hm : 1 < m) :
    PowerDepth m G := by
  intro ε e A
  obtain ⟨j,x,g⟩ := ((eventually_ge_atTop A).and
    ((tendsto_pow_atTop_atTop_of_one_lt hm).eventually (h.band b hm e))).exists
  have p := zero_lt_one.trans hm
  have v : m^j < m^j*m := lt_mul_of_one_lt_right (by positivity) hm
  exact ⟨j,x,0,fun n i _ _ => g _ le_rfl v _ le_rfl v n i⟩

end YMCS.Depth
