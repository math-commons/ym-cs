import AdjacentCriterion

/-!
# Physical difference quotients for moving convex arrays
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Marked.Stress.Time
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
open Torus.Bridge.Chart Real
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {t x y z u v a b : ℝ} {n m j r : ℕ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}
variable {A C : ι → ℝ} {N M J K : ι → ℕ} {Q : ι → Mesh 1}
variable {F G X : ℕ → ℝ} {B D Y : ι → ℕ → ℝ}

def down (a : ℝ) (F : ℕ → ℝ) (m : ℕ) := (F m - F (m+1))/a

def delta (A : ι → ℝ) (B : ι → ℕ → ℝ) (i : ι) := down (A i) (B i)

def negD (f : ℝ → ℝ) (t : ℝ) := -deriv f t

def Rising (F : ℕ → ℝ) := ∀ n, 2 ≤ n → rise F n ≤ rise F (n+1)

lemma incline (e : Rising F) (i : 2 ≤ n) (h : n ≤ m) : rise F n ≤ rise F m := by
  induction m,h using Nat.le_induction with
  | base => exact le_rfl
  | succ m v ih => exact ih.trans (e m (i.trans v))

lemma chord (e : Rising F) (i : 2 ≤ n) (l : n ≤ m) :
    ((m:ℝ)-n) * rise F n ≤ F m - F n ∧ F m - F n ≤ ((m:ℝ)-n) * rise F m := by
  induction m, l using Nat.le_induction with
  | base => simp
  | succ m v ih =>
    have p := incline e i v
    have b := e m (i.trans v)
    have g := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr (show (n:ℝ) ≤ m by exact_mod_cast v))
    have t : F (m+1) - F m = rise F m := rfl
    rw [Nat.cast_succ]
    constructor
    · linarith only [p,ih.1,t]
    linarith only [g,b,ih.2,t]

lemma sandwich (e : Rising F) (i : 2 ≤ n) (v : n < m) (u : 0 < a) :
    rise F n / a ≤ (F m - F n) / (a*m-a*n) ∧
      (F m - F n) / (a*m-a*n) ≤ rise F m / a := by
  have z : (n:ℝ) < m := by exact_mod_cast v
  rw [← mul_sub,div_le_div_iff₀ u (mul_pos u (sub_pos.mpr z)),
    div_le_div_iff₀ (mul_pos u (sub_pos.mpr z)) u]
  constructor
  · simpa only [mul_assoc,mul_comm,mul_left_comm] using
      mul_le_mul_of_nonneg_left (chord e i v.le).1 u.le
  simpa only [mul_assoc,mul_comm,mul_left_comm] using
    mul_le_mul_of_nonneg_left (chord e i v.le).2 u.le

theorem lower_step (a : Tendsto A l (𝓝 0)) (b : ∀ i, 0 < A i)
    (e : ∀ᶠ i in l, Rising (B i)) (w : movingLimit A l B f)
    (d : ∀ t, 0 < t → DifferentiableAt ℝ f t) :
    movingLimit A l (delta A B) (negD f) := by
  intro t p N h
  have v : Tendsto (fun i => A i * N i) l (𝓝 t) := h
  have g := w t p N h
  have k : Tendsto (fun i => rise (B i) (N i)/A i) l (𝓝 (deriv f t)) := by
    apply from_secants p (d t p).hasDerivAt
    · intro u q j
      have r := ticks_limit b a q
      refine ⟨_,(g.sub (w _ q _ r)).div (v.sub r) (sub_ne_zero.mpr j.ne'),?_⟩
      filter_upwards [ordered b r h j,many a r q 2,e] with i y i₀ z
      exact (sandwich z i₀ y (b i)).2
    intro u j
    have q := p.trans j
    have r := ticks_limit b a q
    have r' : Tendsto (fun i => A i * ticks A u i) l (𝓝 u) := r
    refine ⟨_,((w _ q _ r).sub g).div (r'.sub v) (sub_ne_zero.mpr j.ne'),?_⟩
    filter_upwards [ordered b h r j,many a h p 2,e] with i y i₀ z
    exact (sandwich z i₀ y (b i)).1
  exact k.neg.congr fun i => by rw [delta,down,rise,← neg_div,neg_sub]

#print axioms incline
#print axioms chord
#print axioms sandwich
#print axioms lower_step

end YMCS.Marked.Stress.Time
