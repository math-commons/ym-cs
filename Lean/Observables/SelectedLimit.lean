import SelectedPure

/-!
# Stationary part of a selected reflected correlation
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

open SpectralPair (deviation Essential)
variable {α : ℝ}

def Model.limit (q : Fin n → ℝ) (x y : StateWord) :=
  ∑ i, (q i:ℂ) * (conj (character h.S i y) * character h.S i x)

lemma Model.fixedPart (q : Fin n → ℝ) (x : E) :
    vacuumPart (h.flow q) (h.prepare q x) = h.prepare q (vacuumPart F x) := by
  have b : CommonTime.excited (h.flow q) (h.prepare q (x - vacuumPart F x)) := by
    intro y a
    change ⟪y.val,h.diagonal (h.coef q) (x-vacuumPart F x)⟫_ℂ = 0
    rw [Model.diagonal,_root_.sum_apply,inner_sum]
    apply sum_eq_zero
    intro i _
    rw [_root_.smul_apply,inner_smul_right,← h.S.symmetric h.scalar h.theory h.rep,
      Space.vac_rest F x _ (h.stationary ((h.fixed y).mp a) i),mul_zero]
  have k : invariant (h.flow q) (h.prepare q (vacuumPart F x)) := by
    intro t
    rw [h.intertwine,Space.vac_fixed F x t]
  have w := Space.vac_null b
  rwa [map_sub,map_sub,(Space.vac_proj _ _).mpr k,sub_eq_zero] at w

lemma Model.coord_inner (x : StateWord) (i : Fin n) :
    ⟪h.S.vec i,ψ x⟫_ℂ = character h.S i x * (h.S.weight i:ℂ) := by
  have c := Space.vac_rest F (ψ x) _ (h.S.joint i).1
  rw [_root_.inner_sub_right,sub_eq_zero] at c
  rw [c,character,Choice.valueIn,div_mul_cancel₀ _ (Choice.weight_ne h.S i)]

lemma Model.fixed_inner (a : Probability q) (x y : StateWord) :
    ⟪h.words q y,vacuumPart (h.flow q) (h.words q x)⟫_ℂ = h.limit q x y := by
  rw [Model.words,Model.words,h.fixedPart,h.pair a,Choice.density_inner,Model.limit]
  apply sum_congr rfl
  intro i _
  rw [Choice.integral_vec h.scalar h.theory h.rep,
    Choice.coord_proj h.scalar h.theory h.rep h.S i (Space.vac_fixed _ _),
    inner_smul_right,← inner_conj_symm (ψ y) (h.S.vec i),h.coord_inner,
    map_mul,Complex.conj_ofReal]
  change (q i:ℂ) * (character h.S i x * _ / _) = _
  rw [← mul_assoc,mul_div_cancel_right₀ _ (Choice.weight_ne h.S i),mul_comm (character h.S i x)]

#print axioms Model.fixedPart
#print axioms Model.coord_inner
#print axioms Model.fixed_inner

end YMCS.Marked.InfiniteBox.Selected
