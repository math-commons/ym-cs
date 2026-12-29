import GibbsMargin

/-!
# Arbitrarily large scaled deficits characterize finite thermal rank
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Gibbs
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

variable {W : ℕ → ℕ → ℝ} {t₀ : ℕ → ℝ}

def Success (α prices : ℕ → ℝ) (g₂ : ℝ) (k : ℤ) (r : ℕ) (A D B : ℝ) :=
  ∃ R x y, 0 < R ∧ Rectangle.Fits A D x y ∧
    ∃ U : Tower α prices g₂ k R x y, ∃ᶠ i in atTop, Margin (U.panel i) r (half α R i) B

lemma Success.single (h : Success α prices g₂ k r A D B) :
    Single α prices g₂ k r A D (exp (-B)) := by
  obtain ⟨R,x,y,i,u,T,w⟩ := h
  exact ⟨R,x,y,i,u,T,w.mono fun _ z => z.check (half_pos ..)⟩

lemma ticks_grow (j : ∀ i, 0 < α i) (v : Tendsto α atTop (𝓝[>] 0)) (p : 0 < R) (C : ℝ) :
    ∀ᶠ i in atTop, C ≤ (half α R i:ℝ) := by
  have s := (((tendsto_nhdsWithin_iff.mp v).1.div_const R).mul_const C)
  rw [zero_div,zero_mul] at s
  filter_upwards [s.eventually_lt (half_limit j v p) (by norm_num)] with i b
  exact le_of_mul_le_mul_left b.le (div_pos (j i) p)

theorem margins (f : Profile α prices g₂ k P) (j : ∀ i, 0 < α i)
    (v : Tendsto α atTop (𝓝[>] 0)) (a : Candidate g₂ k P) (q : 0 < g₂)
    (b : Stable (Stress.rect P) r) (i : 1 ≤ x) (k₀ : 1 ≤ y) (e : 0 ≤ B) :
    ∀ᶠ R in atTop, ∀ U : Tower α prices g₂ k R x y, ∀ᶠ l in atTop,
      Margin (U.panel l) r (half α R l) B := by
  filter_upwards [late f j v a q b i k₀ (exp_pos (-(2*B))),eventually_gt_atTop 0]
    with R h p
  intro U
  filter_upwards [h U,ticks_grow j v p (2*B)] with l d o
  exact Check.margin d (half_pos ..) e o

theorem scaled (f : Profile α prices g₂ k P) (j : ∀ i, 0 < α i)
    (v : Tendsto α atTop (𝓝[>] 0)) (a : Candidate g₂ k P) (q : 0 < g₂)
    (o : 1 < A) (u : A ≤ D) (h : 0 < r) :
    (∀ B ≥ 0, Success α prices g₂ k r A D B) ↔ Stable (Stress.rect P) r := by
  constructor
  · intro b
    obtain ⟨ε,e,i⟩ := Rectangle.positive h o u
    let B := max 0 (-log ε)
    have m : exp (-B) ≤ ε := (le_log_iff_exp_le e).mp (by
      linarith only [show -log ε ≤ B from le_max_right ..])
    exact rank f j v a q o (exp_pos _) (fun z g k w l d => i z g k w l (d.trans m))
      (b _ (le_max_left ..)).single
  intro w B p
  obtain ⟨R,i,y⟩ := ((eventually_gt_atTop 0).and
    (margins f j v a q w o.le (o.le.trans u) p)).exists
  obtain ⟨T⟩ := towers j q prices k R A D
  exact ⟨R,A,D,i,⟨⟨le_rfl,u⟩,u,le_rfl⟩,T,(y T).frequently⟩

#print axioms Success.single
#print axioms ticks_grow
#print axioms margins
#print axioms scaled

end YMCS.Five.Exterior.OneSquare.Gibbs
