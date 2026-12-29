import EarlyStretch

/-!
# Exact physical rank at any fixed positive operator or delayed matrix margin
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

theorem comparison (f : Profile α prices g₂ k P) (j : ∀ i, 0 < α i)
    (v : Tendsto α atTop (𝓝[>] 0)) (a : Candidate g₂ k P) (q : 0 < g₂)
    (o : 0 < r) (p : 0 < B) (u : 1 < L) (y : log (r+1:ℝ) < B*L) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      (Strong α prices g₂ k r t B ↔ Stable (Stress.rect P) r) ∧
      (Later α prices g₂ k r t B L ↔ Stable (Stress.rect P) r) := by
  obtain ⟨D,z,s⟩ := exists_between y
  have x := (log_nonneg (by simp : (1:ℝ) ≤ r+1)).trans_lt z
  have e := one_pos.trans u
  filter_upwards [(scale_thin e).eventually (twice o (enough_cap x z)),
    self_mem_nhdsWithin] with t b i
  have h : 0 < t := i
  have enough (w : Later α prices g₂ k r t B L) : Stable (Stress.rect P) r :=
    rank_cap f j v a q (mul_pos e h) x b (stretch j v h u s w)
  have both (w : Stable (Stress.rect P) r) : Strong α prices g₂ k r t B := by
    obtain ⟨R,g,m⟩ := ((eventually_gt_atTop 0).and (margins_at f j v a q w h p.le)).exists
    obtain ⟨T⟩ := towers j q prices k R 2 2
    exact ⟨R,g,T,(m T).frequently⟩
  exact ⟨⟨fun w => enough (strong_later w L),both⟩,
    ⟨enough,fun w => strong_later (both w) L⟩⟩

theorem physical (l : ℕ) :
    ∃ α : ℕ → ℝ, (∀ i, 0 < α i) ∧ Tendsto α atTop (𝓝[>] 0) ∧
      (∀ R, Nonempty (Tower α (truePrice α 1 l) 1 l R 2 2)) ∧
      ∀ r : ℕ, 0 < r → ∀ B : ℝ, 0 < B →
        (∀ᶠ t : ℝ in 𝓝[>] 0, Strong α (truePrice α 1 l) 1 l r t B ↔ ThermalBound.Scalar l r) ∧
        (∀ L : ℝ, 1 < L → log (r+1:ℝ) < B*L → ∀ᶠ t : ℝ in 𝓝[>] 0,
          Later α (truePrice α 1 l) 1 l r t B L ↔ ThermalBound.Scalar l r) := by
  obtain ⟨P,α,a,_,j,v,f,y,_⟩ := calibrated_gap.{0} (l:ℤ) one_pos
  refine ⟨α,j,v,fun R => y R 2 2,?_⟩
  intro r o B p
  have h (L : ℝ) := comparison (L:=L) f j v a one_pos o p
  have e := AlongTime.Window.standard_iff (r:=r) a
  obtain ⟨K,a₀,b₀⟩ := ((eventually_gt_atTop (1:ℝ)).and
    (eventually_gt_atTop (log (r+1:ℝ)/B))).exists
  exact ⟨(h K a₀ (by rw [mul_comm];exact (div_lt_iff₀ p).mp b₀)).mono
    fun _ z => z.1.trans e,fun _ u w => (h _ u w).mono fun _ z => z.2.trans e⟩

#print axioms comparison
#print axioms physical

end YMCS.Five.Exterior.OneSquare.Gibbs.Early
