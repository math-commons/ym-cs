import EarlyCeiling

/-!
# A fixed time factor amplifies any positive one-matrix margin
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

def Later (α prices : ℕ → ℝ) (g : ℝ) (k : ℤ) (r : ℕ) (t B L : ℝ) :=
  ∃ R, 0 < R ∧ ∃ T : Tower α prices g k R 2 2,
    ∃ᶠ i in atTop, Delayed (T.panel i) r (Adjacent.span α R t i)
      (Adjacent.span α R (L*t) i) B

def Strong (α prices : ℕ → ℝ) (g : ℝ) (k : ℤ) (r : ℕ) (t B : ℝ) :=
  ∃ R, 0 < R ∧ ∃ T : Tower α prices g k R 2 2,
    ∃ᶠ i in atTop, Margin (T.panel i) r (Adjacent.span α R t i) B

lemma strong_later (h : Strong α prices g₂ k r t B) (L : ℝ) :
    Later α prices g₂ k r t B L := by
  obtain ⟨R,i,T,y⟩ := h
  exact ⟨R,i,T,y.mono fun _ z => delay (span_pos ..) z _⟩

theorem stretch (j : ∀ i, 0 < α i) (v : Tendsto α atTop (𝓝[>] 0))
    (i : 0 < t) (o : 1 < L) (s : D < B*L) (w : Later α prices g₂ k r t B L) :
    Hit α prices g₂ k r (L*t) D := by
  obtain ⟨R,y,T,e⟩ := w
  have c := span_limit j v y i
  have d := span_limit j v y (mul_pos (one_pos.trans o) i)
  have x : t < L*t := lt_mul_of_one_lt_left i o
  have z : D*t < B*(L*t) := by rw [← mul_assoc];exact mul_lt_mul_of_pos_right s i
  refine ⟨R,y,T,(e.and_eventually ((c.eventually_lt d x).and
    ((c.const_mul D).eventually_lt (d.const_mul B) z))).mono fun l a => ?_⟩
  have g := div_pos (j l) y
  have u := (mul_lt_mul_iff_right₀ g).mp a.2.1
  have h := a.2.2
  rw [mul_left_comm D,mul_left_comm B] at h
  exact a.1.budget (span_pos ..) (by exact_mod_cast u.le) (le_of_mul_le_mul_left h.le g)

lemma scale_thin (u : 0 < L) : Tendsto (fun t => L*t) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [mul_zero,id_eq] using ((tendsto_id.const_mul L :
      Tendsto (fun t : ℝ => L*t) (𝓝 0) (𝓝 (L*0))).mono_left
        (nhdsWithin_le_nhds (s:=Set.Ioi 0)))
  filter_upwards [self_mem_nhdsWithin] with t e
  exact mul_pos u (show 0 < t from e)

#print axioms strong_later
#print axioms stretch
#print axioms scale_thin

end YMCS.Five.Exterior.OneSquare.Gibbs.Early
