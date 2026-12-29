import SectorBasis

/-!
# Sector probabilities and the coordinates of the stationary pair vector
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

def Sectors.weight (S : Sectors A φ R₀ m) (i : Fin m) := ‖S.vec i‖^2

lemma Sectors.weight_pos (S : Sectors A φ R₀ m) (i : Fin m) :
    0 < S.weight i := sq_pos_of_pos (norm_pos_iff.mpr (S.live i))

lemma Sectors.compress (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (S : Sectors A φ R₀ m) (i : Fin m) (x y : E) :
    ⟪S.proj i x,S.proj i y⟫_ℂ = ⟪x,S.proj i y⟫_ℂ := by
  rw [S.symmetric p g e,S.sq p g e]

lemma Sectors.square (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (S : Sectors A φ R₀ m) (i : Fin m) (x : E) :
    ⟪x,S.proj i x⟫_ℂ = (‖S.proj i x‖^2:ℝ) := by
  rw [← S.compress p g e,inner_self_eq_norm_sq_to_K];simp

lemma Sectors.parseval (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (S : Sectors A φ R₀ m) (x : E) : ∑ i, ‖S.proj i x‖^2 = ‖x‖^2 := by
  have a := congrArg (fun y => ⟪x,y⟫_ℂ) (S.resolve e g x)
  rw [inner_sum] at a
  simp_rw [S.square p g e] at a
  simpa only [Complex.re_sum,Complex.ofReal_re,Crossing.self_real] using congrArg Complex.re a

theorem Sectors.total_weight (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (S : Sectors A φ R₀ m) : ∑ i, S.weight i = 1 := by
  simpa only [Sectors.weight,S.proj_empty e g,g.vacuum.1,one_pow] using S.parseval p g e (φ empty)

theorem Sectors.coordinate (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (S : Sectors A φ R₀ m) (i : Fin m) (u v : Packet) :
    ⟪S.vec i,form A φ u v⟫_ℂ = ⟪S.proj i (run φ v),S.proj i (run φ u)⟫_ℂ := by
  rw [← inner_conj_symm,← e,S.compress p g e]
  change conj ⟪run φ u,S.proj i (run φ v)⟫_ℂ = _
  rw [inner_conj_symm,S.symmetric p g e]

lemma Sectors.state (p : Scalar l r) (g : Theory l A φ) (e : Represents A φ R₀)
    (S : Sectors A φ R₀ m) (i : Fin m) (u : Packet) :
    ⟪S.vec i,Multiples.state A φ u⟫_ℂ = (‖S.proj i (run φ u)‖^2:ℝ) := by
  rw [Multiples.state,S.coordinate p g e,inner_self_eq_norm_sq_to_K];simp

#print axioms Sectors.weight_pos
#print axioms Sectors.compress
#print axioms Sectors.square
#print axioms Sectors.parseval
#print axioms Sectors.total_weight
#print axioms Sectors.coordinate
#print axioms Sectors.state

end YMCS.Marked.InfiniteBox.Multiples
