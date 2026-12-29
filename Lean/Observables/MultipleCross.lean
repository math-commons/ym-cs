import MultipleMargin

/-!
# Sharp control of the mixed stationary vector by two diagonal ones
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

theorem cross (p : Scalar l r) (g : Theory l A φ) (u v : Packet) :
    ‖form A φ u v‖^2 ≤ (⟪state A φ v,state A φ u⟫_ℂ).re := by
  have h := (Complex.continuous_re.tendsto _).comp (distant p g u v v u)
  have t := (norm_limit p g u v).add (norm_limit p g v u)
  have k : (⟪state A φ u,state A φ v⟫_ℂ).re = (⟪state A φ v,state A φ u⟫_ℂ).re := by
    rw [← inner_conj_symm];rfl
  rw [k] at t
  have j := h.const_mul 2
  rw [Crossing.self_real] at j
  rw [← mul_le_mul_iff_right₀ (show (0:ℝ)<2 by norm_num),two_mul (⟪_,_⟫_ℂ).re]
  refine le_of_tendsto_of_tendsto j t (Eventually.of_forall fun L => ?_)
  let X := run φ (far L v u)
  let Y := run φ (far L u v)
  have x := (Complex.re_le_norm ⟪X,Y⟫_ℂ).trans (norm_inner_le_norm _ _)
  change 2*(⟪X,Y⟫_ℂ).re ≤ ‖Y‖^2+‖X‖^2
  nlinarith [sq_nonneg (‖Y‖-‖X‖)]

lemma upper (h : Bounded A φ K) (u v : Packet) :
    (⟪state A φ v,state A φ u⟫_ℂ).re ≤ (K*‖run φ u‖*‖run φ v‖)^2 := by
  have o := h.1
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    ((mul_le_mul (h.2 v) (h.2 u) (norm_nonneg _) (by positivity)).trans_eq ?_))
  ring

theorem mixed (p : Scalar l r) (g : Theory l A φ) (h : Bounded A φ K) (u v : Packet) :
    ‖form A φ u v‖ ≤ K*‖run φ u‖*‖run φ v‖ := by
  have o := h.1
  exact le_of_sq_le_sq ((cross p g u v).trans (upper h u v)) (by positivity)

#print axioms cross
#print axioms upper
#print axioms mixed

end YMCS.Marked.InfiniteBox.Multiples
