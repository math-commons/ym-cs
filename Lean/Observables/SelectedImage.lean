import SelectedSpace

/-!
# The square root of the relative sector weights is onto the retained sum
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

def Model.coef (q : Fin n → ℝ) (i : Fin n) : ℂ := Real.sqrt (q i / h.S.weight i)

lemma Model.nonzero (a : Probability q) (b : q j ≠ 0) : h.coef q j ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    (div_pos (lt_of_le_of_ne (a.1 _) (Ne.symm b)) (h.S.weight_pos j))).ne'

lemma Model.factor (a : Probability q) (i : Fin n) :
    conj (h.coef q i) * h.coef q i = (q i : ℂ) / h.S.weight i := by
  rw [Model.coef,Complex.conj_ofReal,← Complex.ofReal_mul,
    Real.mul_self_sqrt (div_nonneg (a.1 i) (h.S.weight_pos i).le),Complex.ofReal_div]

def Model.prepare (q : Fin n → ℝ) : E →L[ℂ] h.keep q :=
  (h.diagonal (h.coef q)).codRestrict (h.keep q) (by
    intro x i b
    rw [h.coord,Model.coef,b,zero_div,Real.sqrt_zero,Complex.ofReal_zero,zero_smul])

lemma Model.project (q : Fin n → ℝ) (x : E) (i : Fin n) :
    h.S.proj i (h.prepare q x) = h.coef q i • h.S.proj i x := h.coord _ x i

def Model.undo (q : Fin n → ℝ) :=
  h.diagonal (fun i => (h.coef q i)⁻¹)

lemma Model.recover (a : Probability q) (x : h.keep q) :
    h.prepare q (h.undo q x) = x := by
  apply Subtype.ext
  apply h.eq
  intro i
  rw [h.project,Model.undo,h.coord,smul_smul]
  by_cases b : q i = 0
  · rw [x.property i b,smul_zero]
  rw [mul_inv_cancel₀ (h.nonzero a b),one_smul]

lemma Model.onto (a : Probability q) : Function.Surjective (h.prepare q) :=
  fun x => ⟨h.undo q x,h.recover a x⟩

#print axioms Model.nonzero
#print axioms Model.factor
#print axioms Model.project
#print axioms Model.recover
#print axioms Model.onto

end YMCS.Marked.InfiniteBox.Selected
