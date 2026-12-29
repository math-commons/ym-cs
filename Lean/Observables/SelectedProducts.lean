import SelectedImage

/-!
# A dense reflected realization of every probability vector
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Selected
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
open Choice (Probability character mixture reflection)
open CommonTime (Gap excited Active)

variable {D₀ : E →ₗ[ℂ] ℂ} {S₀ : Sectors F ψ R₀ n} {j : Fin n}

variable {q : Fin n → ℝ} {u₀ v₀ : Fin n → ℂ} {x₀ y₀ : E} {t₀ : ℝ≥0}

variable (h : Model l r n F ψ R₀)

lemma Model.pair (a : Probability q) (x y : E) :
    ⟪h.prepare q x,h.prepare q y⟫_ℂ = ⟪x,Choice.density h.S (Choice.integrate h.S q) y⟫_ℂ := by
  change ⟪h.diagonal (h.coef q) x,(h.prepare q y:E)⟫_ℂ = _
  rw [Model.diagonal,_root_.sum_apply,sum_inner,Choice.density_inner]
  apply sum_congr rfl
  intro i _
  rw [_root_.smul_apply,inner_smul_left,h.S.symmetric h.scalar h.theory h.rep,
    h.project,inner_smul_right,← mul_assoc,h.factor a,
    Choice.integral_vec h.scalar h.theory h.rep]
  ring

def Model.words (q : Fin n → ℝ) (x : StateWord) := h.prepare q (ψ x)

lemma Model.inner (a : Probability q) (x y : StateWord) :
    ⟪h.words q x,h.words q y⟫_ℂ = reflection (mixture h.S q) y x :=
  (h.pair a _ _).trans
    ((Choice.law_of_integral h.S q).density h.scalar h.theory h.rep h.S y x).symm

lemma Model.dense (a : Probability q) :
    Dense (Submodule.span ℂ (Set.range (h.words q)) : Set (h.keep q)) := by
  let V := Submodule.span ℂ (Set.range (h.words q))
  have b : Submodule.span ℂ (Set.range ψ) ≤ V.comap (h.prepare q).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact Submodule.subset_span (Set.mem_range_self x)
  intro y
  obtain ⟨x,rfl⟩ := h.onto a y
  apply closure_mono (s := h.prepare q '' (Submodule.span ℂ (Set.range ψ) : Set E))
  · rintro _ ⟨z,hz,rfl⟩
    exact b hz
  exact image_closure_subset_closure_image (h.prepare q).continuous
    ⟨x,h.theory.products.dense x,rfl⟩

#print axioms Model.pair
#print axioms Model.inner
#print axioms Model.dense

end YMCS.Marked.InfiniteBox.Selected
