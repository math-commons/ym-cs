import ChoiceOmit

/-!
# Agreement on m minus one fixed words decides every plane reading
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Choice
open Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
open LimitRank (Fast pref Uniform)
variable {sp : Spectrum (Stress.rect Z₀)} {κ η δ ε γ M ρ σ : ℝ} {i : ℕ}
variable {ι : Type*} {J : Filter ι} {B₀ : ι → Base} {times : ι → ℝ} {N₀ : ι → ℕ}


open scoped NNReal InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ψ : StateWord → E} {F : CommonTime.Flow E}
open CommonTime (invariant)
open ThermalBound (Scalar)
open FourStrip (contract total contract_limit linear)
variable {R : Fin m → StateWord} {c₀ : Fin m → ℂ}

open Space (vacuumPart)
open Multiples (Sectors Represents cardPair profile)
variable {S : Cylinder.Base} {ρ₀ : Option ℝ} {τ : ι → Option ℝ}
variable {χ : StateWord → ℂ} {R₀ : E →L[ℂ] E →L[ℂ] E}

variable [CompleteSpace E]
open FourStrip (centered_front centered projected inner_linear)
open Quantized (rows)

variable {D₀ : E →ₗ[ℂ] ℂ} {S₀ : Sectors F ψ R₀ n} {j : Fin n}

lemma upward (h : Function.Injective P.pos) : ∃ v, Upper (shift P v) := by
  have b : ∀ᶠ t : ℝ in atTop, ∀ i, -P.pos i 2 < t :=
    eventually_all.mpr fun _ => eventually_gt_atTop _
  obtain ⟨t,y⟩ := b.exists
  exact ⟨clock t,fun _ _ e => h (add_right_cancel e),fun i => by
    simp only [shift,clock,if_true];linarith [y i]⟩

def AllWords (l : ℕ) (J : Filter ι) (B : ι → Cylinder.Base) (τ : ι → Option ℝ) :=
  ∀ {k : ℕ} (P : Plan k), Function.Injective P.pos →
    Tendsto (fun j => atTime l (B j) P (τ j)) J (𝓝 (plane l P))

lemma Schedule.restore (h : Schedule J B₀ N₀ τ)
    (g : Converges J (observations l B₀ τ) (mean l)) : AllWords l J B₀ τ := by
  intro k P w
  obtain ⟨u,b⟩ := upward w
  rw [plane_translate l w u]
  exact (g ⟨_,_,b⟩).congr' ((h.translate l w u).mono fun _ z => z.symm)

lemma plane_functional (t : InfiniteBox.Theory l F ψ) :
    ∃ D : E →ₗ[ℂ] ℂ, RepresentsLaw F ψ D (mean l) := by
  exact ⟨(innerSL ℂ (ψ empty)).toLinearMap,fun x => (mean_inner t x).symm⟩

lemma mean_unit (t : InfiniteBox.Theory l F ψ) : mean l empty = 1 := by
  rw [mean_inner t,(Space.vac_proj _ _).mpr t.vacuum.2,inner_self_eq_norm_sq_to_K]
  simp [t.vacuum.1]

theorem Tests.equivalent {i : Fin m} (b : Tests F ψ R i) (s : Scalar l r)
    (t : InfiniteBox.Theory l F ψ) (h : Schedule J B₀ N₀ τ) :
    AllWords l J B₀ τ ↔ ∀ j, j ≠ i →
      Tendsto (fun k => observations l B₀ τ k (R j)) J (𝓝 (mean l (R j))) := by
  refine ⟨fun a j _ => a _ (R j).upper.1,fun y => h.restore ?_⟩
  intro x
  rw [tendsto_iff_ultrafilter]
  intro U a
  obtain ⟨χ,g⟩ := h.extract s U a
  have u : Converges (↑U) (observations l B₀ τ) χ := g
  obtain ⟨D,w,_⟩ := u.functional (h.refine a) s t
  obtain ⟨D₁,v⟩ := plane_functional t
  have k := b.detect t w v ((u.unit (h.refine a)).trans (mean_unit t).symm)
    fun j z => tendsto_nhds_unique (u _) ((y j z).mono_left a)
  rw [← k]
  exact u x

#print axioms upward
#print axioms Schedule.restore
#print axioms plane_functional
#print axioms mean_unit
#print axioms Tests.equivalent

end YMCS.Marked.InfiniteBox.Choice
