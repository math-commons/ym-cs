import EarlyThermal

/-!
# A single fixed integrated threshold for a physical rank ceiling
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

lemma twice (o : 0 < d) (u : cap r B < (d:ℝ)+1) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Thin.TopEnough d (t+t) (cap r B) := by
  have y : Tendsto (fun t : ℝ => t+t) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using ((tendsto_id.add tendsto_id :
        Tendsto (fun t : ℝ => t+t) (𝓝 0) (𝓝 (0+0))).mono_left
          (nhdsWithin_le_nhds (s:=Set.Ioi 0))), by
      filter_upwards [self_mem_nhdsWithin] with t e
      exact add_pos (show 0 < t from e) (show 0 < t from e)⟩
  exact y.eventually (Thin.top_enough o u)

theorem integrated (l : ℕ) :
    ∃ α : ℕ → ℝ, (∀ i, 0 < α i) ∧ Tendsto α atTop (𝓝[>] 0) ∧
      (∀ R, Nonempty (Tower α (truePrice α 1 l) 1 l R 2 2)) ∧
      ∀ r : ℕ, 0 < r → ∀ B : ℝ, 0 < B →
        (∀ t : ℝ, 0 < t → ThermalBound.Scalar l r → Hit α (truePrice α 1 l) 1 l r t B) ∧
        (∀ d : ℕ, 0 < d → cap r B < (d:ℝ)+1 → ∀ᶠ t : ℝ in 𝓝[>] 0,
          Hit α (truePrice α 1 l) 1 l r t B → ThermalBound.Scalar l d) ∧
        (log (r+1:ℝ) < B → ∀ᶠ t : ℝ in 𝓝[>] 0,
          Hit α (truePrice α 1 l) 1 l r t B ↔ ThermalBound.Scalar l r) := by
  obtain ⟨P,α,a,_,j,v,f,y,_⟩ := calibrated_gap.{0} (l:ℤ) one_pos
  refine ⟨α,j,v,fun R => y R 2 2,?_⟩
  intro r o B p
  have h (t : ℝ) (u : 0 < t) (w : ThermalBound.Scalar l r) :=
    hit f j v a one_pos u p.le ((AlongTime.Window.standard_iff a).mpr w)
  have e (d : ℕ) (i : 0 < d) (g : cap r B < (d:ℝ)+1) :
      ∀ᶠ t : ℝ in 𝓝[>] 0, Hit α (truePrice α 1 l) 1 l r t B → ThermalBound.Scalar l d := by
    filter_upwards [twice i g,self_mem_nhdsWithin] with t z u b
    exact (AlongTime.Window.standard_iff a).mp (rank_cap f j v a one_pos u p z b)
  refine ⟨h,e,fun s => ?_⟩
  filter_upwards [e _ o (enough_cap p s),self_mem_nhdsWithin] with t u g
  exact ⟨u,h _ g⟩

#print axioms twice
#print axioms integrated

end YMCS.Five.Exterior.OneSquare.Gibbs.Early
