import GibbsFine

/-!
# The relative form holds eventually on every calibrated rectangle at finite rank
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

theorem late (f : Profile α prices g₂ k P) (j : ∀ i, 0 < α i)
    (v : Tendsto α atTop (𝓝[>] 0)) (a : Candidate g₂ k P) (q : 0 < g₂)
    (b : Stable (Stress.rect P) r) (i : 1 ≤ x) (k₀ : 1 ≤ y) (e : 0 < ε) :
    ∀ᶠ R in atTop, ∀ U : Tower α prices g₂ k R x y, ∀ᶠ l in atTop, PanelTest U r ε l := by
  obtain ⟨V⟩ := Rectangle.available q a
  obtain ⟨μ,p,g⟩ := Rectangle.gap V b
  obtain ⟨z,d,_,_,h⟩ := b
  have g₀ := g (max x y) (i.trans (le_max_left ..))
  have ox := zero_lt_one.trans_le i
  have oy := zero_lt_one.trans_le k₀
  have l : (0:ℝ) < 1/4 := by norm_num
  have t := Rectangle.entropy_limit h l (by norm_num : (1:ℝ)/4 < 2*(1/4)) ox oy
  have m : Tendsto (fun R => μ*R) atTop atTop := tendsto_id.const_mul_atTop p
  filter_upwards [eventually_gt_atTop 0,g₀,t.eventually (gt_mem_nhds (lt_add_one _)),
    m.eventually (eventually_gt_atTop (4*(log d+1-log (√ε))))] with R u w c b₀
  intro T
  have z := Rectangle.line V u ox oy
  have s := earlier z l (w x ⟨i,le_max_left ..⟩ y ⟨k₀,le_max_right ..⟩)
    (ε:=√ε) (by rw [← lt_log_iff_exp_lt (Real.sqrt_pos.2 e)];linarith only [c,b₀])
  have k := panel_fine j v u (T.data f j v u ox oy) z (sqrt_nonneg _) s
  rwa [Real.sq_sqrt e.le] at k

#print axioms late

end YMCS.Five.Exterior.OneSquare.Gibbs
