import DepthPattern
import DepthCriterion

/-! Tests directly on upper logs and on weighted differences. The upper
law at each end can be any admissible law on the selected grid. -/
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

def Patterns (r : Recipe l τ k) (M H : Shape) (F : ℝ) (n n' : ℕ) (δ : ℝ) :=
  ∃ (s : Rect (twiceTime M) H) (Y Y' : Laws H) (χ : ℂ),
    Admissible r F n Y ∧ Admissible r F n' Y' ∧ Near r s Y Y' χ δ

/-- No uniformity across bands is required. Each precision has its own
depth threshold on the chosen band. -/
def PatternFirst (r : Recipe l τ k) (m : ℕ+) (P : ℝ → Shape) (t x y : ℝ) :=
  ∀ C : ℝ, ∃ B : ℝ, C ≤ B ∧ ∀ δ : ℝ, 0 < δ → ∃ d : ℕ,
    ∀ F, B ≤ F → F < B*l.val → ∀ n : ℕ, d ≤ n → ∀ i j : ℕ,
      F*l.val^(n+i) = (m.val:ℝ)^j →
      Patterns r (atStop t x y F) (P B) F n (n+i) δ

/-- On the second block take arbitrarily long finite runs of small
consecutive differences on arbitrarily late power bands. -/
def PatternSecond (r : Recipe l τ k) (P : ℝ → Shape) (t x y : ℝ) :=
  ∀ K A : ℕ, ∃ h : ℕ, A ≤ h ∧ ∀ δ : ℝ, 0 < δ → ∃ j : ℕ,
    ∀ n : ℕ, j ≤ n → n < j+K →
    let F := (l.val:ℝ)^h
    Patterns r (atStop t x y F) (P F) F n (n+1) δ

lemma allow_small {N D : ℝ} (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ N*δ ≤ 1 ∧ D*(2*(N*δ)) ≤ 1/2 ∧ 8*D*(N*δ) ≤ ε := by
  have u : Tendsto (fun z : ℝ => N*z) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi 0) (a := (0:ℝ)) tendsto_id).const_mul N
  have v := (u.const_mul 2).const_mul D
  have w := u.const_mul (8*D)
  simp only [mul_zero] at v w
  have p : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z := self_mem_nhdsWithin
  exact (p.and ((u.eventually (ge_mem_nhds zero_lt_one)).and
    ((v.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))).and
    (w.eventually (ge_mem_nhds e))))).exists

lemma Measurement.afford (g : Measurement r P R V b) (a : ShortTriple R t x y)
    (e : 0 < ε) :
    ∀ᶠ B : ℝ in atTop, ∃ δ : ℝ, 0 < δ ∧
    ∀ F, B ≤ F → F < B*l.val → ∀ n n',
      Patterns r (atStop t x y F) (P B) F n n' δ →
      Paid r (atStop t x y F) (P B) (amplification R b F) F n n' ε ∧
      RisePaid r (atStop t x y F) (P B) (amplification R b F) F n n' ε := by
  filter_upwards [g.samples t x y a _ zero_lt_one,eventually_ge_atTop R⁻¹]
    with B z q
  let N : ℝ := V*fraction R*(B*l.val)^3
  let D := amplification R b (B*l.val)
  obtain ⟨δ,p,d₁,d₂,d₃⟩ := allow_small (N := N) (D := D) e
  refine ⟨δ,p,?_⟩
  intro F i j n m h
  obtain ⟨s,Y,Y',χ,u,v,w⟩ := h
  obtain ⟨a₁,b₁,_⟩ := z F i j _ _ u
  obtain ⟨a₂,b₂,_⟩ := z F i j _ _ v
  have f := (inv_pos.mpr g.radius).trans_le (q.trans i)
  have hv := g.volume
  have hb := g.rate
  have hf := fraction_pos g.radius
  have nc := (a.room g.radius g.room (q.trans i)).2.2.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ f.le j.le 3) (mul_pos hv hf).le)
  have pr : amplification R b F ≤ D := by
    unfold D amplification
    gcongr
  have ca : Allow (atStop t x y F) (amplification R b F) δ ε := by
    have cp := Vacuum.Forest.count_pos (twiceTime (atStop t x y F))
    have kp : 0 < amplification R b F := by unfold amplification; positivity
    have hd : 0 < D := kp.trans_le pr
    refine ⟨p.le,kp.le,(mul_le_mul_of_nonneg_right nc p.le).trans d₁,?_,?_⟩
    · apply le_trans _ d₂
      unfold N
      gcongr
    · apply le_trans _ d₃
      unfold N
      gcongr
  exact ⟨⟨Y,Y',u,v,w.pair ca a₁ a₂ b₁ b₂⟩,⟨Y,Y',u,v,w.rise ca a₁ a₂ b₁ b₂⟩⟩

theorem PatternFirst.paid (h : PatternFirst r m P t x y)
    (g : Measurement r P R V b) (a : ShortTriple R t x y) : WeightedFirst r m P R b t x y := by
  intro ε e C
  obtain ⟨T,u⟩ := eventually_atTop.mp (g.afford a e)
  obtain ⟨B,x,v⟩ := h (max C T)
  obtain ⟨δ,p,w⟩ := u B ((le_max_right _ _).trans x)
  obtain ⟨d,q⟩ := v δ p
  exact ⟨B,(le_max_left _ _).trans x,d,fun F i j n z s k b =>
    (w F i j n _ (q F i j n z s k b)).1⟩

theorem PatternSecond.paid (h : PatternSecond r P t x y) (hl : 1 < (l.val:ℝ))
    (g : Measurement r P R V b) (a : ShortTriple R t x y) : WeightedSecond r P R b t x y := by
  intro ε e K A
  obtain ⟨T,u⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hl).eventually (g.afford a e))
  obtain ⟨i,x,v⟩ := h K (max A T)
  obtain ⟨δ,p,w⟩ := u i ((le_max_right _ _).trans x)
  obtain ⟨d,q⟩ := v δ p
  have y : (l.val:ℝ)^i < (l.val:ℝ)^i*l.val := lt_mul_of_one_lt_right (by positivity) hl
  exact ⟨i,(le_max_left _ _).trans x,d,fun n j s => (w _ le_rfl y n _ (q n j s)).2⟩

variable {s : Recipe m τ k} {Q : ℝ → Shape} {W d : ℝ}

theorem weighted_sufficient (hl : 1 < l.val) (hm : 1 < m.val)
    (cop : Nat.Coprime l.val m.val) (g : Measurement r P R V b) (u : Measurement s Q R W d)
    (h : ∀ t x y, ShortTriple R t x y →
      WeightedFirst r m P R b t x y ∧ WeightedSecond s Q R d t x y) :
    PartitionLimit k := by
  have v : Sparse r P s Q R := by
    intro t x y a
    obtain ⟨f,e⟩ := h t x y a
    exact ⟨f.first g.samples a,e.second (by exact_mod_cast hm) u.samples a⟩
  exact fun {_ _} c a => g.criterion.mpr (v.test g.radius hl hm cop g.reads u.reads) c a

theorem pattern_sufficient (hl : 1 < l.val) (hm : 1 < m.val)
    (cop : Nat.Coprime l.val m.val) (g : Measurement r P R V b) (u : Measurement s Q R W d)
    (h : ∀ t x y, ShortTriple R t x y →
      PatternFirst r m P t x y ∧ PatternSecond s Q t x y) :
    PartitionLimit k := by
  apply weighted_sufficient hl hm cop g u
  intro t x y a
  obtain ⟨f,e⟩ := h t x y a
  exact ⟨f.paid g a,e.paid (by exact_mod_cast hm) u a⟩

end
end YMCS.Torus.ObservationGrid
