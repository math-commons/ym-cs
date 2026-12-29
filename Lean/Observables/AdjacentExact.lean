import AdjacentPanel

/-!
# An exact ceiling from adjacent counts or any prescribed positive increment
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Gibbs.Adjacent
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


variable {T₁ : Tower α prices g₂ k R 2 2}
open Slab.AlongTime.Window (maximum)

theorem rank_of_pass (f : Profile α prices g₂ k P) (j : ∀ i, 0 < α i)
    (v : Tendsto α atTop (𝓝[>] 0)) (a : Candidate g₂ k P) (q : 0 < g₂)
    (p : 0 ≤ C) (b : Thin.TopEnough r t C) (h : 0 < R)
    (w : ∃ᶠ i in atTop, ∃ J, 0 < J ∧ Pass (T₁.panel i) (span α R t i) J C) :
    Stable (Stress.rect P) r := by
  obtain ⟨X,u⟩ := (unpriced q a h).lists two_pos two_pos
  apply b.2.2 a q h u
  apply share_at j v h (T₁.data f j v h two_pos two_pos) u b.1 p
  exact w.mono fun _ ⟨_,z,o⟩ => o.share (span_pos ..) z p

theorem every_late (f : Profile α prices g₂ k P) (j : ∀ i, 0 < α i)
    (v : Tendsto α atTop (𝓝[>] 0)) (a : Candidate g₂ k P) (q : 0 < g₂)
    (p : (r:ℝ) < C) (b : 0 < t) (e : t ≤ 1) (w : Stable (Stress.rect P) r) :
    ∀ᶠ R in atTop, ∀ U : Tower α prices g₂ k R 2 2, ∀ᶠ i in atTop,
      ∀ J, Pass (U.panel i) (span α R t i) J C := by
  obtain ⟨_,d,o,t₀,y⟩ := w
  filter_upwards [(Thin.reading_limit y o (div_pos b two_pos) (by linarith)).eventually
    (gt_mem_nhds (lt_of_le_of_lt (Nat.cast_le.mpr t₀) p)),eventually_gt_atTop 0] with R u i T
  obtain ⟨X,h⟩ := (unpriced q a i).lists two_pos two_pos
  exact every j v i (T.data f j v i two_pos two_pos) h b ((Nat.cast_nonneg _).trans p.le) u

theorem test_iff (f : Profile α prices g₂ k P) (j : ∀ i, 0 < α i)
    (v : Tendsto α atTop (𝓝[>] 0)) (a : Candidate g₂ k P) (q : 0 < g₂)
    (p : (r:ℝ) < C) (b : Thin.TopEnough r t C) (J : ℕ → ℕ) (s : ∀ i, 0 < J i) :
    Test α prices g₂ k t C J ↔ Stable (Stress.rect P) r := by
  constructor
  · rintro ⟨R,i,T,w⟩
    exact rank_of_pass (T₁ := T) f j v a q ((Nat.cast_nonneg _).trans p.le) b i
      (w.mono fun l y => ⟨_,s l,y⟩)
  intro w
  obtain ⟨R,i,y⟩ := ((eventually_gt_atTop 0).and
    (every_late f j v a q p b.1 (b.2.1.trans (by norm_num)) w)).exists
  obtain ⟨T⟩ := towers j q prices k R 2 2
  exact ⟨R,i,T,((y T).mono fun l z => z (J l)).frequently⟩

theorem physical (o : 0 < r) (p : (r:ℝ) < C) (u : C < (r:ℝ)+1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ l : ℕ, ∃ α : ℕ → ℝ, (∀ i, 0 < α i) ∧
      Tendsto α atTop (𝓝[>] 0) ∧ (∀ R, Nonempty (Tower α (truePrice α 1 l) 1 l R 2 2)) ∧
      ∀ J : ℕ → ℕ, (∀ i, 0 < J i) →
      (Test α (truePrice α 1 l) 1 l t C J ↔ ThermalBound.Scalar l r) := by
  filter_upwards [Thin.top_enough o u] with t b
  intro l
  obtain ⟨P,α,a,_,j,v,f,y,_⟩ := calibrated_gap.{0} (l:ℤ) one_pos
  exact ⟨α,j,v,fun R => y R 2 2,fun J s => (test_iff f j v a one_pos p b J s).trans
    (AlongTime.Window.standard_iff a)⟩

#print axioms rank_of_pass
#print axioms every_late
#print axioms test_iff
#print axioms physical

end YMCS.Five.Exterior.OneSquare.Gibbs.Adjacent
