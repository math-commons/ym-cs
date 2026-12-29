import DepthBare
import TowerEquiv

/-! Rerounding the common-cover measurements gives a criterion for the
actual unmarked partition limit at a fixed integer level. -/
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

variable {r : Recipe l τ k} {P : ℝ → Shape}

lemma Certified.tracks (g : Certified r P R V b) (hb : 0 < b) (p : 0 < R)
    (v : 54*R^3 ≤ V*fraction R) (a : ShortTriple R t x y) (s : CanonicalPrices k)
    (h : 0 < σ) (j : ∀ᶠ F in atTop, CenterWindow r.setup r.γ r.D R σ F) :
    Accurate l.val (bareBill k t x y) (onPair r P t x y) := by
  obtain ⟨ht,hx,hy⟩ := a.live p
  have d := mul_pos hb (fraction_pos p)
  have w := period_error d h (V*fraction R)
  intro ε e
  have y := reround l s ht hx hy _ (half_pos e)
  obtain ⟨B₀,w₀⟩ := eventually_atTop.mp
    (j.and (y.and ((w.eventually (ge_mem_nhds (half_pos e))).and
      ((eventually_ge_atTop R⁻¹).and (higher 5 d)))))
  filter_upwards [g,eventually_ge_atTop B₀] with B x₀ h₀ F b₀ f₀ n
  obtain ⟨z,l₀,s,i,k₀⟩ := w₀ F (h₀.trans b₀)
  have f := (inv_pos.mpr p).trans_le i
  obtain ⟨L,U⟩ := a.room p v i
  obtain ⟨_,h₁⟩ := x₀ _ b₀ f₀ n
  obtain ⟨s₁,_,o₁⟩ := h₁ _ L
  obtain ⟨s₂,_,o₂⟩ := h₁ _ U
  have y₀ := o₁.compare o₂ k₀ (twice_count _) f z L.1 (twoFold _)
  have y₁ := (y₀.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right U.2 (exp_pos _).le))).trans s
  have y₂ := l₀ n
  rw [sub_zero] at y₂
  simp only [onPair,tableOn,topTable,dif_pos s₁,dif_pos s₂]
  exact (abs_sub_le _ _ _).trans ((add_le_add y₁ y₂).trans (add_halves ε).le)

def Reads (r : Recipe l τ k) (P : ℝ → Shape) (R : ℝ) :=
  ∀ t x y, ShortTriple R t x y → Accurate l.val (bareBill k t x y) (onPair r P t x y)

def Sparse (r : Recipe l τ k) (P : ℝ → Shape)
    (s : Recipe m τ k) (Q : ℝ → Shape) (R : ℝ) :=
  ∀ t x y, ShortTriple R t x y →
    First l.val m.val (onPair r P t x y) ∧ Second m.val (onPair s Q t x y)

def Paper (r : Recipe l τ k) (P : ℝ → Shape)
    (s : Recipe m τ k) (Q : ℝ → Shape) (R : ℝ) :=
  ∀ t x y, ShortTriple R t x y →
    RationalDepth l.val (onPair r P t x y) ∧ PowerDepth m.val (onPair s Q t x y)

variable {s : Recipe m τ k} {Q : ℝ → Shape}

theorem Paper.sparse (u : Paper r P s Q R) (hl : 1 < l.val) : Sparse r P s Q R :=
  fun t x y h => ⟨(u t x y h).1.first hl,(u t x y h).2.second⟩

theorem PartitionLimit.paper (z : PartitionLimit k) (w : CanonicalPrices k)
    (p : 0 < R) (hl : 1 < l.val) (hm : 1 < m.val)
    (a : Reads r P R) (b : Reads s Q R) : Paper r P s Q R := by
  intro t x y h
  obtain ⟨i,j,c⟩ := h.live p
  have v := z.bare w i j c
  exact ⟨v.rationalDepth (a t x y h) (by exact_mod_cast hl),
    v.powerDepth (b t x y h) (by exact_mod_cast hm)⟩

theorem Sparse.test (u : Sparse r P s Q R) (p : 0 < R) (hl : 1 < l.val) (hm : 1 < m.val)
    (cop : Nat.Coprime l.val m.val) (a : Reads r P R) (b : Reads s Q R) :
    r.gridTest R P := by
  intro t x y h ε e C
  obtain ⟨i,j,c⟩ := h.live p
  obtain ⟨f,g⟩ := u t x y h
  have v : 1 < (l.val:ℝ) := by exact_mod_cast hl
  have d := compare_bands v (by exact_mod_cast hm) (coprime_logs hm hl cop.symm)
    (bare_right k i j c) (a t x y h) (b t x y h) f g
  obtain ⟨B,x,z⟩ := ((eventually_ge_atTop C).and (d.band (a t x y h) v e)).exists
  exact ⟨B,x,0,fun F n G m b₁ b₂ => z F b₁.1 b₁.2.1 G b₂.1 b₂.2.1 n m⟩

theorem depth_equivalence (w : CanonicalPrices k) (p : 0 < R)
    (hl : 1 < l.val) (hm : 1 < m.val) (cop : Nat.Coprime l.val m.val)
    (a : Reads r P R) (b : Reads s Q R) (z : r.gridTest R P → PartitionLimit k) :
    (PartitionLimit k ↔ Sparse r P s Q R) ∧ (PartitionLimit k ↔ Paper r P s Q R) := by
  have x := fun (h : PartitionLimit k) => h.paper w p hl hm a b
  have y : Sparse r P s Q R → PartitionLimit k := fun h => z (h.test p hl hm cop a b)
  exact ⟨⟨fun h => (x h).sparse hl,y⟩,⟨x,fun h => y (h.sparse hl)⟩⟩

end
end YMCS.Torus.ObservationGrid
