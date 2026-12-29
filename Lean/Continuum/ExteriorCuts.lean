import ExteriorStep
/-! Two crossed panels of the actual cyclic heat trace at scale t. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

variable {m : ℕ} {s : ℝ}

structure Spectrum (F : Box) where
  L : ℝ → ℝ → ℕ → ℝ
  heat : ∀ x y, 0 < x → 0 < y → HeatList (fun s => F s x y) (L x y)
  tr : Trace F

theorem spectra (h : Trace F) : Nonempty (Spectrum F) := by
  classical
  have v (x y : ℝ) : ∃ X, 0 < x → 0 < y → HeatList (fun s => F s x y) X := by
    by_cases a : 0 < x ∧ 0 < y
    · obtain ⟨X,hX⟩ := h.lists a.1 a.2
      exact ⟨X,fun _ _ => hX⟩
    exact ⟨0,fun i j => (a ⟨i,j⟩).elim⟩
  choose L u using v
  exact ⟨L,u,h⟩

def atTime (X : ℕ → ℝ) (t : ℝ) := fun i => X i ^ t

lemma heat_scale {X : ℕ → ℝ} {f : ℝ → ℝ} (h : HeatList f X) (ht : 0 < t) :
    HeatList (fun s => f (s*t)) (atTime X t) := by
  refine ⟨fun i => rpow_nonneg (h.1 i) t,fun i _ u =>
    rpow_le_rpow (h.1 _) (h.2.1 u) ht.le,?_⟩
  intro s a
  simp only [atTime,← rpow_mul (h.1 _),mul_comm t s]
  exact h.2.2 _ (mul_pos a ht)

lemma unit_time (X : ℕ → ℝ) (t : ℝ) : thermal (atTime X t) 1 = thermal X t := by
  funext i
  simp [thermal,atTime]

namespace Spectrum
variable (S : Spectrum F)

def cutX (ht : 0 < t) (hy : 0 < y) : Panel where
  G l s := F (l*t) (s*t) (y*t)
  A s := atTime (S.L (s*t) (y*t)) t
  D l := atTime (S.L (y*t) (l*t)) t
  row s hs := heat_scale (S.heat _ _ (mul_pos hs ht) (mul_pos hy ht)) ht
  col l hl := by
    have a := mul_pos hl ht
    have b := mul_pos hy ht
    obtain ⟨c,d,e⟩ := heat_scale (S.heat _ _ b a) ht
    refine ⟨c,d,fun s hs => ?_⟩
    dsimp only
    rw [← S.tr.turn (mul_pos hs ht) b a]
    exact e s hs

def cutY (ht : 0 < t) (hx : 0 < x) : Panel where
  G l s := F (l*t) (x*t) (s*t)
  A s := atTime (S.L (x*t) (s*t)) t
  D l := atTime (S.L (l*t) (x*t)) t
  row s hs := heat_scale (S.heat _ _ (mul_pos hx ht) (mul_pos hs ht)) ht
  col l hl := by
    have a := mul_pos hl ht
    have b := mul_pos hx ht
    obtain ⟨c,d,e⟩ := heat_scale (S.heat _ _ a b) ht
    refine ⟨c,d,fun s hs => ?_⟩
    dsimp only
    rw [S.tr.turn a b (mul_pos hs ht)]
    exact e s hs

def value (r : ℕ) (t x y : ℝ) := u (thermal (S.L (x*t) (y*t)) t) (r+1)

def test (r : ℕ) (t ε : ℝ) :=
  ∀ x ∈ Set.Icc 1 (2*degree r), ∀ y ∈ Set.Icc 1 (2*degree r), S.value r t x y ≤ ε

lemma multiple (hm : 0 < m) (h : m ≤ r+1) : (m:ℝ) ∈ Set.Icc 1 (2*degree r) := by
  have e : (m:ℝ) ≤ degree r := by rw [degree_cast]; exact_mod_cast h
  exact ⟨by exact_mod_cast hm,by linarith [degree_one r]⟩

lemma row_step (ht : 0 < t) (hy : 0 < y) (hr : 0 < r)
    (he : 0 ≤ ε) (e : cost r * ε < 1)
    (a : ∀ m ∈ Set.Icc 1 (2*degree r), S.value r t y m ≤ ε)
    (b : ∀ m ∈ Set.Icc 1 (2*degree r), S.value r t m y ≤ ε)
    (hx : x ∈ Set.Icc 1 (4*degree r)) : S.value r t x y ≤ cost r * ε := by
  have v := (S.cutX ht hy).step (s := x) hr he e
  simp only [cutX,unit_time] at v
  exact v (fun m u l => a _ (multiple u l)) b hx

lemma col_step (ht : 0 < t) (hx : 0 < x) (hr : 0 < r)
    (he : 0 ≤ ε) (e : cost r * ε < 1)
    (a : ∀ m ∈ Set.Icc 1 (2*degree r), S.value r t m x ≤ ε)
    (b : ∀ m ∈ Set.Icc 1 (2*degree r), S.value r t x m ≤ ε)
    (hy : y ∈ Set.Icc 1 (4*degree r)) : S.value r t x y ≤ cost r * ε := by
  have v := (S.cutY ht hx).step (s := y) hr he e
  simp only [cutY,unit_time] at v
  exact v (fun m u l => a _ (multiple u l)) b hy

end Spectrum

end Exterior
end YMCS.Five
end
