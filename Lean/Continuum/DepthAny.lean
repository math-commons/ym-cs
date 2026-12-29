import DepthCompare
import DepthPriced

/-! The upper histories can be chosen separately for each pair of
depths being compared, including histories with extra information which
the nonconstructive exampleLaw does not retain. -/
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

def Admissible (r : Recipe l τ k) (F : ℝ) (n : ℕ) {H : Shape} (Y : Laws H) :=
  ReadAt r.setup r.γ r.D H F n Y

def Universal (r : Recipe l τ k) (P : ℝ → Shape) (R V b : ℝ) : Prop :=
  ∀ᶠ B : ℝ in atTop, ∀ F, B ≤ F → F < B*l.val → ∀ n,
    (∃ Y : Laws (P B), Admissible r F n Y) ∧
    ∀ Y : Laws (P B), Admissible r F n Y →
      ∀ M, WindowSize R (V*fraction R) F M →
        ∃ s : Rect M (P B), Consistent r.setup (topLog r.setup s Y) ∧
          Estimates r.setup r.γ r.D F n M (b*fraction R*F) (topCap r.setup s Y)

lemma universal_choice (h : SingleGrid r.setup r.γ r.D R V b) :
    ∃ P, Universal r P R V b ∧ Certified r P R V b := by
  obtain ⟨F₀,w⟩ := h
  choose P u using fun B : ℝ => w (B*l.val)
  have z : Universal r P R V b := by
    filter_upwards [eventually_ge_atTop F₀] with B d F g i n
    obtain ⟨t,e⟩ := u B F (d.trans g) i.le n
    exact ⟨t,fun Y y M m => ⟨(e M m).1,(e M m).2 _ y⟩⟩
  refine ⟨P,z,?_⟩
  filter_upwards [z] with B a F g i n
  obtain ⟨t,e⟩ := a F g i n
  change ∃ Y, ReadAt r.setup r.γ r.D (P B) F n Y at t
  have v : Admissible r F n (exampleLaw r.setup r.γ r.D F n (P B)) := by
    rw [exampleLaw,dif_pos t]
    exact t.choose_spec
  exact ⟨v,e _ v⟩

def coverBill (r : Recipe l τ k) (M : Shape) {H : Shape} (Y : Laws H) :=
  2*log ‖topTable r.setup Y M‖ - log ‖topTable r.setup Y (twiceTime M)‖

def amplification (R b F : ℝ) := 2*exp (b*fraction R*F)

def Lower (r : Recipe l τ k) (M : Shape) {H : Shape} (Y : Laws H) (K : ℝ) :=
  ∃ s : Rect M H, MassBound (prior M) (topCap r.setup s Y) K

def Samples (r : Recipe l τ k) (P : ℝ → Shape) (R b : ℝ) :=
  ∀ t x y, ShortTriple R t x y → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ B : ℝ in atTop, ∀ F, B ≤ F → F < B*l.val → ∀ n,
    ∀ Y : Laws (P B), Admissible r F n Y →
    let M := atStop t x y F
    Lower r M Y (amplification R b F) ∧ Lower r (twiceTime M) Y (amplification R b F) ∧
    |coverBill r M Y - onPair r P t x y B F n| ≤ ε

lemma Universal.samples (g : Universal r P R V b) (pr : Priced r.setup r.γ r.D R V b)
    (hb : 0 < b) (p : 0 < R) (v : 54*R^3 ≤ V*fraction R)
    (h : 0 < σ) (j : ∀ᶠ F in atTop, CenterWindow r.setup r.γ r.D R σ F) :
    Samples r P R b := by
  intro t x y a ε e
  have d := mul_pos hb (fraction_pos p)
  have w := period_error d h (V*fraction R)
  obtain ⟨B₀,w₀⟩ := eventually_atTop.mp
    (j.and (pr.and ((w.eventually (ge_mem_nhds (half_pos e))).and
      ((eventually_ge_atTop R⁻¹).and (higher 5 d)))))
  filter_upwards [g,eventually_ge_atTop B₀] with B x₀ h₀ F b₀ f₀ n Y ha
  obtain ⟨z,l₀,s,i,k₀⟩ := w₀ F (h₀.trans b₀)
  have f := (inv_pos.mpr p).trans_le i
  obtain ⟨L,U⟩ := a.room p v i
  obtain ⟨u,h₁⟩ := x₀ _ b₀ f₀ n
  obtain ⟨s₁,_,o₁⟩ := h₁ _ ha _ L
  obtain ⟨s₂,_,o₂⟩ := h₁ _ ha _ U
  refine ⟨⟨s₁,l₀ _ L n ha s₁ o₁.1⟩,⟨s₂,l₀ _ U n ha s₂ o₂.1⟩,?_⟩
  have approx (W : Laws (P B)) (hw : Admissible r F n W) :
      |coverBill r (atStop t x y F) W - actualBill l k F (atStop t x y F) n| ≤ ε/2 := by
    obtain ⟨s₁,_,o₁⟩ := h₁ _ hw _ L
    obtain ⟨s₂,_,o₂⟩ := h₁ _ hw _ U
    have y₀ := o₁.compare o₂ k₀ (twice_count _) f z L.1 (twoFold _)
    simp only [coverBill,topTable,dif_pos s₁,dif_pos s₂]
    exact (y₀.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right U.2 (exp_pos _).le))).trans s
  change ∃ W, ReadAt r.setup r.γ r.D (P B) F n W at u
  have t₁ : Admissible r F n (exampleLaw r.setup r.γ r.D F n (P B)) := by
    rw [exampleLaw,dif_pos u]
    exact u.choose_spec
  have t₂ := approx _ t₁
  rw [abs_sub_comm] at t₂
  exact (abs_sub_le _ _ _).trans ((add_le_add (approx Y ha) t₂).trans (add_halves ε).le)

end
end YMCS.Torus.ObservationGrid
