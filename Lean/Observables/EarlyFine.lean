import AdjacentCriterion

/-!
# Thermal margins on a square with any fixed time ratio
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Gibbs.Early
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N u B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

open Slab.AlongTime.Pressure
open LimitRank (dens)
variable {A D K a c : ℝ} {G : ι → Box} {v v' : ι → ℝ}

variable {w₀ : ι → ℝ}

variable {μ : ℝ} {V₀ : Spectrum (Stress.rect P)}

open Strip.Cutoff Slab.Integrated
open scoped InnerProductSpace ComplexConjugate
variable {α prices : ℕ → ℝ} {H : Strip.Cutoff.Panel}
  {T₀ : Tower α prices g₂ k R x y} {q : ℝ}
  {E : Type} [AddCommGroup E] [Module ℂ E] {π₀ : Slab.V H →ₗ[ℂ] E}


open Matrix
open scoped ComplexOrder MatrixOrder
variable {P₀ Q₁ W₁ : Matrix H.J H.J ℂ}
  {τ : ℕ → ℝ}

open scoped Matrix.Norms.Frobenius
variable {I : Type} [Fintype I] {Y Z U₀ V₁ : Matrix I I ℂ}
  {κ : Type} [Fintype κ] {η γ : ℝ}

variable {F₀ : Type} [NormedAddCommGroup F₀] [InnerProductSpace ℂ F₀]
  {z₀ Y₀ G₀ : F₀} {β ξ : ℝ}


open Average Adjacent
open Slab.AlongTime.Window (maximum)
variable {T₁ : Tower α prices g₂ k R 2 2} {J : ℕ → ℕ}

lemma ticks_late (j : ∀ i, 0 < α i) (v : Tendsto α atTop (𝓝[>] 0)) (p : 0 < R)
    (b : 0 < t) (C : ℝ) : ∀ᶠ i in atTop, C ≤ (Adjacent.span α R t i:ℝ) := by
  have s := (((tendsto_nhdsWithin_iff.mp v).1.div_const R).mul_const C)
  rw [zero_div,zero_mul] at s
  filter_upwards [s.eventually_lt (span_limit j v p b) b] with i y
  exact le_of_mul_le_mul_left y.le (div_pos (j i) p)

theorem fine (j : ∀ i, 0 < α i) (e : Tendsto α atTop (𝓝[>] 0)) (p : 0 < R)
    (d : Data f T₁.list) (h : HeatList f X) (a : 0 ≤ ε) (u : 0 < t)
    (b : (X r)^(t/2) * exp (f (t/2)) < ε * exp (f (t/2+t/2))) :
    ∀ᶠ i in atTop, Check (T₁.panel i) r (Adjacent.span α R t i) (ε^2) := by
  have q := div_pos u two_pos
  filter_upwards [late_warm j p d h,enough d h q (Strip.Cutoff.reading_limit j e p q) b]
    with i v k
  rw [Tower.list,Strip.Cutoff.reading] at k
  exact ((cancel _ (div_pos (j i) p) (positive_ticks α R (t/2) i) _).mpr k).previous
    v (positive_ticks ..) a

theorem margins_at (f : Profile α prices g₂ k P) (j : ∀ i, 0 < α i)
    (v : Tendsto α atTop (𝓝[>] 0)) (a : Candidate g₂ k P) (q : 0 < g₂)
    (b : Stable (Stress.rect P) r) (i : 0 < t) (w : 0 ≤ B) :
    ∀ᶠ R in atTop, ∀ U : Tower α prices g₂ k R 2 2, ∀ᶠ l in atTop,
      Margin (U.panel l) r (Adjacent.span α R t l) B := by
  obtain ⟨V⟩ := Rectangle.available q a
  obtain ⟨μ,p,g⟩ := Rectangle.gap V b
  obtain ⟨z,d,_,_,h⟩ := b
  have g₀ := g 2 one_le_two
  have y := div_pos i two_pos
  have u := Rectangle.entropy_limit h y (by linarith : t/2 < 2*(t/2)) two_pos two_pos
  have m : Tendsto (fun R => μ*R) atTop atTop := tendsto_id.const_mul_atTop p
  have l := m.atTop_mul_const y
  filter_upwards [eventually_gt_atTop 0,g₀,u.eventually (gt_mem_nhds (lt_add_one _)),
    l.eventually (eventually_gt_atTop (log d+1+B))] with R s c z₀ e
  intro T
  have z := Rectangle.line V s two_pos two_pos
  have r₀ := earlier z y (c 2 ⟨one_le_two,le_rfl⟩ 2 ⟨one_le_two,le_rfl⟩)
    (ε:=exp (-B)) (by rw [exp_lt_exp];linarith only [z₀,e])
  have k := fine j v s (T.data f j v s two_pos two_pos) z (exp_pos _).le i r₀
  rw [sq,← exp_add,show -B + -B = -(2*B) by ring] at k
  filter_upwards [k,ticks_late j v s i (2*B)] with n x u
  exact Check.margin x (span_pos ..) w u

#print axioms ticks_late
#print axioms fine
#print axioms margins_at

end YMCS.Five.Exterior.OneSquare.Gibbs.Early
