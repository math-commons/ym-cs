import SelectedSpectrum

/-!
# A stationary basis indexed exactly by the support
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

abbrev Visible (q : Fin n → ℝ) := { i // q i ≠ 0 }

def Model.basis (q : Fin n → ℝ) (i : Visible q) : fixedSpace (h.flow q) :=
  ⟨⟨h.S.vec i,h.retained i.property (h.S.own h.scalar h.theory h.rep i)⟩,
    (fixed_iff _).mpr ((h.fixed _).mpr (h.S.joint i).1)⟩

lemma Model.coordinates (f : Visible q → ℂ) (i : Visible q) :
    h.S.proj i ((∑ k, f k • h.basis q k : fixedSpace (h.flow q)).val.val) =
      f i • h.S.vec i := by
  rw [Submodule.coe_sum]
  simp only [Submodule.coe_smul,Submodule.coe_sum]
  rw [map_sum,sum_eq_single i]
  · exact (map_smul _ _ _).trans (congrArg (f i • ·) (h.S.own h.scalar h.theory h.rep i))
  · intro j _ b
    rw [map_smul]
    change f j • h.S.proj i (h.S.vec j) = 0
    rw [show h.S.proj i (h.S.vec j) = 0 from
      h.S.cross h.scalar h.theory h.rep (fun c => b (Subtype.ext c.symm)),smul_zero]
  exact fun b => (b (mem_univ _)).elim

lemma Model.independent (q : Fin n → ℝ) :
    LinearIndependent ℂ (h.basis q) := by
  refine Fintype.linearIndependent_iff.mpr fun f v i => ?_
  have k := h.coordinates f i
  rw [v,Submodule.coe_zero,Submodule.coe_zero,map_zero] at k
  exact (smul_eq_zero.mp k.symm).resolve_right (h.S.live i)

lemma Model.spans (q : Fin n → ℝ) :
    ⊤ ≤ Submodule.span ℂ (Set.range (h.basis q)) := by
  intro x _
  have g := (h.fixed _).mp ((fixed_iff _).mp x.property)
  choose c u using fun i : Visible q => h.S.single h.scalar h.theory h.rep i g
  have d : ∑ i, c i • h.basis q i = x := by
    apply Subtype.ext
    apply Subtype.ext
    apply h.eq
    intro i
    by_cases b : q i = 0
    · rw [x.val.property i b]
      exact (∑ j, c j • h.basis q j : fixedSpace (h.flow q)).val.property i b
    exact (h.coordinates c ⟨i,b⟩).trans (u ⟨i,b⟩).symm
  rw [← d]
  exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self _))

theorem Model.count (q : Fin n → ℝ) :
    Module.finrank ℂ (fixedSpace (h.flow q)) = Fintype.card (Visible q) :=
  Module.finrank_eq_card_basis (Module.Basis.mk (h.independent q) (h.spans q))

#print axioms Model.coordinates
#print axioms Model.independent
#print axioms Model.spans
#print axioms Model.count

end YMCS.Marked.InfiniteBox.Selected
