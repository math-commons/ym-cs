import DepthAny
/-! The weighted errors can be charged on different admissible upper
histories for each individual comparison. No upper absolute mass enters. -/
set_option autoImplicit false
open Real Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements Bridge.Chart ShortTrace
open Vacuum.Slice.Continuation.Combined.Axial RegularCover
open Vacuum.Slice.Continuation (inputGrid)
open Vacuum.Forest (count)
open YMCS.Depth
variable {l m : ℕ+} {k : ℤ} {τ R t x y V b σ : ℝ}
open Vacuum.Comparison Vacuum.Slice.Continuation Vacuum.Forest.Repeated
open MeasureTheory
variable {r : Recipe l τ k} {P : ℝ → Shape} {M H : Shape}
variable {B F ε : ℝ} {n n' : ℕ}

variable {Y Y' : Laws H} {K : ℝ}

def PairError (r : Recipe l τ k) (M : Shape) {H : Shape} (Y Y' : Laws H) (K ε : ℝ) :=
  ∃ (u : Rect M H) (v : Rect (twiceTime M) H) (z : ℂ) (a b : ℝ),
    z ≠ 0 ∧ 0 ≤ a ∧ 0 ≤ b ∧ K*a ≤ 1/2 ∧ K*b ≤ 1/2 ∧ 2*K*(2*a+b) ≤ ε ∧
    Relative (prior M) (topCap r.setup u Y) (topCap r.setup u Y') z a ∧
    Relative (prior (twiceTime M)) (topCap r.setup v Y) (topCap r.setup v Y') (z^2) b

def RiseError (r : Recipe l τ k) (M : Shape) {H : Shape} (Y Y' : Laws H) (K ε : ℝ) :=
  ∃ (u : Rect M H) (v : Rect (twiceTime M) H) (z : ℂ) (a b : ℝ),
    z ≠ 0 ∧ 0 ≤ a ∧ 0 ≤ b ∧ K*(2*a+b) ≤ ε ∧
    Relative (prior M) (topCap r.setup u Y) (topCap r.setup u Y') z a ∧
    Relative (prior (twiceTime M)) (topCap r.setup v Y') (topCap r.setup v Y) (z^2)⁻¹ b

lemma Lower.at_rect (a : Lower r M Y K) (s : Rect M H) :
    MassBound (prior M) (topCap r.setup s Y) K := a.choose_spec

lemma cover_eq (r : Recipe l τ k) (Y : Laws H)
    (u : Rect M H) (v : Rect (twiceTime M) H) :
    coverBill r M Y = bill (prior M) (prior (twiceTime M))
      (topCap r.setup u Y) (topCap r.setup v Y) := by
  simp only [coverBill,YMCS.Depth.bill,topTable,dif_pos u,dif_pos v]

theorem PairError.bound (h : PairError r M Y Y' K ε)
    (a : Lower r M Y K) (b : Lower r (twiceTime M) Y K) :
    |coverBill r M Y' - coverBill r M Y| ≤ ε := by
  obtain ⟨u,v,z,_,_,hz,p,q,i,j,c,d,e⟩ := h
  rw [cover_eq r Y' u v,cover_eq r Y u v]
  exact (compare_caps (a.at_rect u) (b.at_rect v) d e hz p q i j).trans c

theorem RiseError.bound (h : RiseError r M Y Y' K ε)
    (a : Lower r M Y K) (b : Lower r (twiceTime M) Y K)
    (a' : Lower r M Y' K) (b' : Lower r (twiceTime M) Y' K) :
    coverBill r M Y' - coverBill r M Y ≤ ε := by
  obtain ⟨u,v,z,_,_,hz,p,q,c,d,e⟩ := h
  rw [cover_eq r Y' u v,cover_eq r Y u v]
  exact (rise_caps (a.at_rect u) (b'.at_rect v) d e hz p q
    (a'.at_rect u).2.1 (b.at_rect v).2.1).trans c

/-- Compare one pair of depths. The two integrals in each bill must
use a common upper law. The laws at different depths are independent. -/
def Paid (r : Recipe l τ k) (M H : Shape) (K F : ℝ) (n n' : ℕ) (ε : ℝ) :=
  ∃ Y Y' : Laws H, Admissible r F n Y ∧ Admissible r F n' Y' ∧ PairError r M Y Y' K ε

def RisePaid (r : Recipe l τ k) (M H : Shape) (K F : ℝ) (n n' : ℕ) (ε : ℝ) :=
  ∃ Y Y' : Laws H, Admissible r F n Y ∧ Admissible r F n' Y' ∧ RiseError r M Y Y' K ε

lemma Samples.paid (u : Samples r P R b) (h : ShortTriple R t x y) (e : 0 < ε) :
    ∀ᶠ B : ℝ in atTop, ∀ F, B ≤ F → F < B*l.val → ∀ n n',
      Paid r (atStop t x y F) (P B) (amplification R b F) F n n' (ε/3) →
      |onPair r P t x y B F n - onPair r P t x y B F n'| ≤ ε := by
  filter_upwards [u t x y h _ (by positivity : 0 < ε/3)] with B a F g i n m v
  obtain ⟨Y,Y',y,y',c⟩ := v
  obtain ⟨a₁,b₁,t₁⟩ := a F g i n _ y
  obtain ⟨_,_,t₂⟩ := a F g i m _ y'
  apply three_errors t₁ t₂
  rw [abs_sub_comm]
  exact c.bound a₁ b₁

lemma Samples.rise (u : Samples r P R b) (h : ShortTriple R t x y) (e : 0 < ε) :
    ∀ᶠ B : ℝ in atTop, ∀ F, B ≤ F → F < B*l.val → ∀ n n',
      RisePaid r (atStop t x y F) (P B) (amplification R b F) F n n' (ε/3) →
      onPair r P t x y B F n' - onPair r P t x y B F n ≤ ε := by
  filter_upwards [u t x y h _ (by positivity : 0 < ε/3)] with B a F g i n m v
  obtain ⟨Y,Y',y,y',c⟩ := v
  obtain ⟨a₁,b₁,t₁⟩ := a F g i n _ y
  obtain ⟨a₂,b₂,t₂⟩ := a F g i m _ y'
  linarith only [(abs_le.mp t₁).2,(abs_le.mp t₂).1,c.bound a₁ b₁ a₂ b₂]

def WeightedFirst (r : Recipe l τ k) (m : ℕ+) (P : ℝ → Shape) (R b t x y : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ C : ℝ, ∃ B : ℝ, C ≤ B ∧ ∃ d : ℕ,
    ∀ F, B ≤ F → F < B*l.val → ∀ n : ℕ, d ≤ n → ∀ i j : ℕ,
      F*l.val^(n+i) = (m.val:ℝ)^j →
      Paid r (atStop t x y F) (P B) (amplification R b F) F n (n+i) ε

def WeightedSecond (r : Recipe l τ k) (P : ℝ → Shape) (R b t x y : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ K A : ℕ, ∃ h : ℕ, A ≤ h ∧ ∃ j : ℕ,
    ∀ n : ℕ, j ≤ n → n < j+K →
    let F := (l.val:ℝ)^h
    RisePaid r (atStop t x y F) (P F) (amplification R b F) F n (n+1) ε

theorem WeightedFirst.first (h : WeightedFirst r m P R b t x y) (u : Samples r P R b)
    (a : ShortTriple R t x y) : First l.val m.val (onPair r P t x y) := by
  intro ε e C
  obtain ⟨T,g⟩ := eventually_atTop.mp (u.paid a e)
  obtain ⟨B,v,d,w⟩ := h (ε/3) (by positivity) (max C T)
  refine ⟨B,(le_max_left _ _).trans v,d,fun F p q n z i j s => ?_⟩
  exact g B ((le_max_right _ _).trans v) F p q n (n+i) (w F p q n z i j s)

theorem WeightedSecond.second (h : WeightedSecond r P R b t x y)
    (hl : 1 < (l.val:ℝ)) (u : Samples r P R b)
    (a : ShortTriple R t x y) : Second l.val (onPair r P t x y) := by
  intro ε e K A
  obtain ⟨T,g⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hl).eventually (u.rise a e))
  obtain ⟨i,v,d,w⟩ := h (ε/3) (by positivity) K (max A T)
  have x : (l.val:ℝ)^i < (l.val:ℝ)^i*l.val := lt_mul_of_one_lt_right (by positivity) hl
  exact ⟨i,(le_max_left _ _).trans v,d,fun n p q =>
    g i ((le_max_right _ _).trans v) _ le_rfl x n (n+1) (w n p q)⟩

end
end YMCS.Torus.ObservationGrid
