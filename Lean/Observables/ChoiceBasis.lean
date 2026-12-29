import ChoiceNull

/-!
# A common test list spanning the entire stationary space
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

def Complete (F : CommonTime.Flow E) (ψ : StateWord → E) (R : Fin m → StateWord) :=
  LinearIndependent ℂ (rows F ψ R) ∧
  ∀ x : E, invariant F x → ∃ c, FourStrip.linear c (rows F ψ R) = x

theorem tests (p : Scalar l r) (g : InfiniteBox.Theory l F ψ) :
    ∃ R : Fin (Module.finrank ℂ (fixedSpace F)) → StateWord, Complete F ψ R := by
  obtain ⟨d,_,_⟩ := FourStrip.dimension p g
  haveI := d
  let m := Module.finrank ℂ (fixedSpace F)
  obtain ⟨W,w⟩ := Inertia.selection g (show m ≤ Module.finrank ℂ (fixedSpace F) from le_rfl)
  let V (i) := vacuumPart F (ψ (W i))
  have s : Submodule.span ℂ (Set.range V) ≤ fixedSpace F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (fixed_iff _).mpr (Space.vac_fixed _ _)
  have j := Submodule.eq_of_le_of_finrank_eq s ((finrank_span_eq_card w).trans (Fintype.card_fin m))
  refine ⟨W,w,fun x h => ?_⟩
  have a : x ∈ Submodule.span ℂ (Set.range V) := j.symm ▸ (fixed_iff _).mpr h
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp a

lemma Complete.extend (u : Complete F ψ R) (χ : StateWord → ℂ) :
    ∃ L : E →ₗ[ℂ] ℂ, ∀ i, L (vacuumPart F (ψ (R i))) = χ (R i) := by
  let b := Module.Basis.span u.1
  let v (i) := χ (R i)
  obtain ⟨L,h⟩ := LinearMap.exists_extend (b.constr ℂ v)
  refine ⟨L,fun i => ?_⟩
  have y := LinearMap.congr_fun h (b i)
  rw [Module.Basis.constr_basis] at y
  simpa only [LinearMap.comp_apply,b,Module.Basis.span_apply,Submodule.subtype_apply,Quantized.rows,v] using y

lemma Converges.linear [J.NeBot] (h : Schedule J B₀ N₀ τ)
    (g : Converges J (observations l B₀ τ) χ) (s : Scalar l r)
    (t : InfiniteBox.Theory l F ψ) {x : StateWord}
    (b : FourStrip.linear c₀ (rows F ψ R) = vacuumPart F (ψ x)) :
    sumAt c₀ R χ = χ x := by
  let W : Fin (m+1) → StateWord := Fin.cons x R
  let c : Fin (m+1) → ℂ := Fin.cons (-1) c₀
  have a : FourStrip.linear c (rows F ψ W) = 0 := by
    simp only [FourStrip.linear,Fin.sum_univ_succ,c,W,Quantized.rows,Fin.cons_zero,Fin.cons_succ,
      neg_smul,one_smul]
    exact neg_add_eq_zero.mpr b.symm
  have y := g.null h s t a
  simp only [sumAt,Fin.sum_univ_succ,c,W,Fin.cons_zero,Fin.cons_succ,neg_mul,one_mul] at y
  exact neg_add_eq_zero.mp y |>.symm

#print axioms tests
#print axioms Complete.extend
#print axioms Converges.linear

end YMCS.Marked.InfiniteBox.Choice
