import SectorExtract

/-!
# A nonzero limiting sector component detects an approximate value in that sector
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

lemma Sectors.normalize (S : Sectors A φ R₀ m)
    (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀) (x : E)
    (h : ‖deviation A t₀ α x‖ < ε*‖S.proj i x‖) :
    ∃ y : E, ‖y‖ = 1 ∧ S.proj i y = y ∧ ‖deviation A t₀ α y‖ < ε := by
  let z := S.proj i x
  have j : 0 < ‖z‖ := pos_of_mul_pos_right ((norm_nonneg _).trans_lt h)
    (le_of_not_ge fun n => (not_lt_of_ge
      (mul_nonpos_of_nonpos_of_nonneg n (norm_nonneg _))) ((norm_nonneg _).trans_lt h))
  refine ⟨(‖z‖:ℂ)⁻¹ • z,?_,?_,?_⟩
  · rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos j,inv_mul_cancel₀ j.ne']
  · rw [map_smul,show S.proj i z = z from S.sq p g e i x]
  have t : deviation A t₀ α ((‖z‖:ℂ)⁻¹ • z) =
      (‖z‖:ℂ)⁻¹ • S.proj i (deviation A t₀ α x) := by
    unfold SpectralPair.deviation z
    rw [map_smul,S.comm_time g e,map_sub,map_smul,smul_sub,smul_comm (α:ℂ)]
  rw [t,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos j,inv_mul_lt_iff₀ j,
    mul_comm]
  exact (S.contraction p g e i _).trans_lt h

lemma Sectors.occurs (S : Sectors A φ R₀ m) (p : Scalar l r) (g : Theory l A φ)
    (e : Represents A φ R₀) (h : Reaches A φ t₀ α b₀) (v : S.proj i b₀ ≠ 0) :
    S.Occurs i t₀ α := by
  have y := (S.detects p g e i h.fixed).mp v
  obtain ⟨f,a⟩ := h
  have d := ((tendsto_const_nhds (x:=S.vec i)).inner a.limit (𝕜:=ℂ)).norm.sqrt
  have u : Tendsto (fun n => ‖S.proj i (run φ (f n))‖) atTop (𝓝 (√‖⟪S.vec i,b₀⟫_ℂ‖)) := by
    apply d.congr
    intro n
    rw [S.state p g e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
      sqrt_sq (norm_nonneg _)]
  intro ε j
  obtain ⟨n,z⟩ := (a.small.eventually_lt (u.const_mul ε)
    (mul_pos j (sqrt_pos.mpr (norm_pos_iff.mpr y)))).exists
  exact S.normalize p g e _ z

theorem Sectors.spectral_union (S : Sectors A φ R₀ m) (p : Scalar l r) (g : Theory l A φ)
    (e : Represents A φ R₀) :
    SpectralPair.Approx A t₀ α ↔ ∃ i, S.Occurs i t₀ α := by
  constructor
  · intro h
    obtain ⟨b,a,v⟩ := Multiples.extract p g h
    have j : b ≠ 0 := fun u => by rw [u,inner_zero_right] at v; exact zero_ne_one v
    obtain ⟨i,k⟩ := S.present e g j
    exact ⟨i,S.occurs p g e a k⟩
  rintro ⟨i,y⟩
  exact Sectors.forget y

#print axioms Sectors.normalize
#print axioms Sectors.occurs
#print axioms Sectors.spectral_union

end YMCS.Marked.InfiniteBox.Multiples
