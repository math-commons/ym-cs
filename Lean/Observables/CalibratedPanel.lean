import CalibratedForm

/-!
# A summable family of finite quadratic estimates is necessary and sufficient
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}

open scoped InnerProductSpace ComplexConjugate
open Strip.Cutoff
variable {α₀ w₀ : ℕ → ℝ} {m : ℕ} {H : Strip.Cutoff.Panel}

def charge (α₀ w₀ : ℕ → ℝ) (L : ℝ) (i : ℕ) :=
  Strip.Cutoff.price (ticksAt α₀ L 1 i) (ticksAt α₀ L 1 i) (w₀ i)

def PanelTest (α₀ w₀ : ℕ → ℝ) (g : ℝ) (k : ℤ) (L ε : ℝ) :=
  ∃ T : Tower α₀ w₀ g k L 1 1, ∃ᶠ i in atTop, ∃ m : ℕ, 0 < m ∧
    FormBound (T.panel i) m (exp (m*(charge α₀ w₀ L i+α₀ i/L*ε)))

def OperatorSeries (α₀ w₀ : ℕ → ℝ) (g : ℝ) (k : ℤ) (R : ℝ) :=
  ∃ e : ℕ → ℝ, Summable e ∧ ∀ n, PanelTest α₀ w₀ g k (length R n) (e n)

theorem PanelTest.upper (p : 0 < g) (a : Candidate g k P) (b : Profile α₀ w₀ g k P)
    (j : ∀ i, 0 < α₀ i) (t : Tendsto α₀ atTop (𝓝[>] 0)) (u : 0 < L)
    (V : Spectrum (Stress.rect P)) (h : PanelTest α₀ w₀ g k L ε) :
    L * log (V.L L L 0) ≤ ε := by
  obtain ⟨T,f⟩ := h
  apply exp_le_exp.mp
  refine le_of_tendsto_of_frequently (unit_top b j t u V (unpriced p a u) T) (f.mono ?_)
  rintro i ⟨m,q,d⟩
  exact (form_cap q (div_pos (j i) u)).mp d

theorem panel_of_strict (p : 0 < g) (a : Candidate g k P) (b : Profile α₀ w₀ g k P)
    (j : ∀ i, 0 < α₀ i) (t : Tendsto α₀ atTop (𝓝[>] 0)) (u : 0 < L)
    (V : Spectrum (Stress.rect P)) (h : L * log (V.L L L 0) < ε) :
    PanelTest α₀ w₀ g k L ε := by
  obtain ⟨T⟩ := towers j p w₀ k L 1 1
  have z := unit_top b j t u V (unpriced p a u) T
  refine ⟨T, ((z.eventually (gt_mem_nhds (exp_lt_exp.mpr h))).mono ?_).frequently⟩
  exact fun i w => ⟨1,one_pos,(form_cap one_pos (div_pos (j i) u)).mpr (le_of_lt w)⟩

theorem operator_series_iff (p : 0 < g) (a : Candidate g k P) (b : Profile α₀ w₀ g k P)
    (j : ∀ i, 0 < α₀ i) (t : Tendsto α₀ atTop (𝓝[>] 0)) (u : 0 < R) :
    OperatorSeries α₀ w₀ g k R ↔ StableRank P := by
  obtain ⟨V⟩ := spectra (Band.raw_trace p a)
  rw [← calibrated_iff p a u V]
  constructor
  · rintro ⟨e,s,h⟩
    exact Summable.of_nonneg_of_le
      (fun n => mul_nonneg (long u n).le (top_nonnegative a V (long u n)))
      (fun n => (h n).upper p a b j t (long u n) V) s
  intro s
  exact ⟨_,s.add (inv_ratio_sum 1),fun n =>
    panel_of_strict p a b j t (long u n) V
      (lt_add_of_pos_right _ (one_div_pos.mpr (ratio_pos n)))⟩

#print axioms PanelTest.upper
#print axioms panel_of_strict
#print axioms operator_series_iff

end YMCS.Five.Exterior.Slab.AlongTime
