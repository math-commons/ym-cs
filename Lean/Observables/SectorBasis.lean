import SectorProjection

/-!
# Counting sectors by the dimension of the stationary space
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Multiples
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {sites : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

open Space
open scoped NNReal InnerProductSpace
open CommonTime (excited invariant Active Gap)
open Five.Exterior.LimitRank (Fast pref)
variable {F₀ : Period → ℝ} {z : ℝ}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : StateWord → E} {A : CommonTime.Flow E}

variable {ι : Type} [Fintype ι] {x y : StateWord}

open CrossTrace (Grid Tests Probe Cross earlyPart latePart duo prob)
variable {u v w₀ : ℕ} {β : ℝ}
variable {W Z : Fin m → StateWord} {M : Grid m}

open FourStrip
open SpectralPair (Approx Essential)
variable {x' y' z' q : StateWord} {t₀ : ℝ≥0}
variable [CompleteSpace E]
variable {X₁ X₂ Y₁ Y₂ : Packet}
variable {R₀ : E →L[ℂ] E →L[ℂ] E} {b₀ a₀ v₀ : E}
open SpectralPair (deviation)
variable {α β₀ δ ε : ℝ} {f₁ f₂ : ℕ → Packet}

open ContinuousLinearMap (adjoint_inner_left adjoint_inner_right adjoint_adjoint)

variable {χ ψ : Packet → ℂ} {S : Sectors A φ R₀ m} {i j : Fin m}
variable {V₀ : Fin m → E}

lemma Sectors.stationary (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (S : Sectors A φ R₀ m) (i : Fin m) (b : E) : S.proj i (vacuumPart A b) = R₀ b (S.vec i) := by
  rw [← e.apply_unit g,Sectors.proj,e.commute p g,e.unit g (S.joint i).1]

lemma Sectors.single (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (S : Sectors A φ R₀ m) (i : Fin m) (h : invariant A b₀) :
    ∃ c : ℂ, S.proj i b₀ = c • S.vec i := by
  rw [← (vac_proj _ _).mpr h,S.stationary p g e]
  exact ((S.joint i).stable p g e _).line p g e (S.joint i) (S.live i)

def Sectors.basisVector (S : Sectors A φ R₀ m) (i : Fin m) : fixedSpace A :=
  ⟨S.vec i,(fixed_iff _).mpr (S.joint i).1⟩

lemma Sectors.independent (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (S : Sectors A φ R₀ m) : LinearIndependent ℂ S.basisVector := by
  refine Fintype.linearIndependent_iff.mpr fun f h i => ?_
  have a : ∑ j, f j • S.vec j = 0 := by
    have k := congrArg Subtype.val h
    rw [Submodule.coe_sum] at k
    exact k
  have b := congrArg (S.proj i) a
  rw [map_sum,map_zero,sum_eq_single i,map_smul,S.own p g e] at b
  · exact (smul_eq_zero.mp b).resolve_right (S.live i)
  · intro j _ d
    rw [map_smul,show S.proj i (S.vec j) = 0 from S.cross p g e (Ne.symm d),smul_zero]
  exact fun t => (t (mem_univ _)).elim

lemma Sectors.spans (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (S : Sectors A φ R₀ m) :
    ⊤ ≤ Submodule.span ℂ (Set.range S.basisVector) := by
  intro x _
  choose c w using fun i => S.single p g e i ((fixed_iff _).mp x.property)
  have z : ∑ i, c i • S.basisVector i = x := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    have y := S.resolve e g (x:E)
    simp_rw [w] at y
    exact y
  rw [← z]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self _))

theorem Sectors.count (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (S : Sectors A φ R₀ m) : Module.finrank ℂ (fixedSpace A) = m :=
  (Module.finrank_eq_card_basis
    (Module.Basis.mk (S.independent p g e) (S.spans p g e))).trans (Fintype.card_fin m)

#print axioms Sectors.stationary
#print axioms Sectors.single
#print axioms Sectors.independent
#print axioms Sectors.spans
#print axioms Sectors.count

end YMCS.Marked.InfiniteBox.Multiples
