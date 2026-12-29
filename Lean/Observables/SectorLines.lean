import SectorJoint

/-!
# A joint eigenspace has at most one stationary dimension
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

lemma Joint.scale (h : Joint A φ R₀ χ a₀) (c : ℂ) : Joint A φ R₀ χ (c • a₀) := by
  refine ⟨fun t => by rw [map_smul,h.1 t],fun u => ?_⟩
  rw [map_smul,h.2]
  exact smul_comm _ _ _

lemma Joint.sub (h : Joint A φ R₀ χ a₀) (v : Joint A φ R₀ χ b₀) :
    Joint A φ R₀ χ (a₀-b₀) :=
  ⟨fun t => by rw [map_sub,h.1 t,v.1 t],fun u => by rw [map_sub,h.2,v.2,smul_sub]⟩

lemma Joint.annihilate (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (h : Joint A φ R₀ χ a₀) (v : ⟪φ empty,a₀⟫_ℂ = 0) : a₀ = 0 := by
  refine faithful g ((fixed_iff _).mpr h.1) (fun u => ?_) (by
    rw [← inner_conj_symm,v,map_zero])
  have q : Cone A φ (state A φ u) := fun y => positive p g y u
  have f := e.unit g ((fixed_iff _).mp (form_fixed A φ u u))
  change R₀ (state A φ u) (φ empty) = state A φ u at f
  have w : ⟪a₀,state A φ u⟫_ℂ = 0 := by
    rw [← f,← show ⟪R₀ (state A φ u) a₀,φ empty⟫_ℂ = ⟪a₀,R₀ (state A φ u) (φ empty)⟫_ℂ from
      e.symm g q _ _,h.2,inner_smul_left,← inner_conj_symm,v,map_zero,mul_zero]
  exact w.ge

lemma Joint.line (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (h : Joint A φ R₀ χ a₀) (v : Joint A φ R₀ χ b₀) (o : b₀ ≠ 0) :
    ∃ c : ℂ, a₀ = c • b₀ := by
  have i : ⟪φ empty,b₀⟫_ℂ ≠ 0 := fun k => o (v.annihilate p g e k)
  refine ⟨⟪φ empty,a₀⟫_ℂ/⟪φ empty,b₀⟫_ℂ,sub_eq_zero.mp
    ((h.sub (v.scale _)).annihilate p g e ?_)⟩
  rw [_root_.inner_sub_right,inner_smul_right,div_mul_cancel₀ _ i,sub_self]

lemma Joint.stable (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (h : Joint A φ R₀ χ a₀) (b : E) : Joint A φ R₀ χ (R₀ b a₀) := by
  refine ⟨e.fixed g b h.1,fun x => ?_⟩
  rw [e.commute p g,h.2,map_smul]

lemma Joint.vanish (h : Joint A φ R₀ χ a₀) (v : Joint A φ R₀ ψ a₀)
    (d : χ ≠ ψ) : a₀ = 0 := by
  obtain ⟨x,i⟩ := Function.ne_iff.mp d
  have q : (χ x-ψ x) • a₀ = 0 := by rw [sub_smul,← h.2,← v.2,sub_self]
  exact (smul_eq_zero.mp q).resolve_left (sub_ne_zero.mpr i)

lemma Sectors.cross (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (S : Sectors A φ R₀ m) (d : i ≠ j) : R₀ (S.vec i) (S.vec j) = 0 := by
  have a := (S.joint i).stable p g e (S.vec j)
  have h := e.commute p g (S.vec i) (S.vec j) (φ empty)
  rw [e.unit g (S.joint i).1,e.unit g (S.joint j).1] at h
  rw [h] at a
  exact a.vanish ((S.joint j).stable p g e _) (S.inj.ne d)

#print axioms Joint.scale
#print axioms Joint.sub
#print axioms Joint.annihilate
#print axioms Joint.line
#print axioms Joint.stable
#print axioms Joint.vanish
#print axioms Sectors.cross

end YMCS.Marked.InfiniteBox.Multiples
