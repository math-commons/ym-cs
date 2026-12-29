import BoxTimeRegular

/-!
# An exact test on reflected products for a common positive gap and a surviving excitation
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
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
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}
variable {ι : Type} [Fintype ι] {s : ι → ℕ}
open scoped InnerProductSpace
open UniformSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
open scoped NNReal
variable {φ : StateWord → E}
variable {T : ℝ≥0 → E →L[ℂ] E}
variable (A : CommonTime.Flow E)
open CommonTime (Gap Active delta sharp energy)

def response (l : ℕ) (x : StateWord) (j : ℕ) :=
  (kernel l (advance x j) x).re

def curvature (l : ℕ) (x : StateWord) (j : ℕ) :=
  response l x (j+j) - 2 * response l x (j+j+1) + response l x (j+j+1+1)

def Decay (l : ℕ) (μ : ℝ) :=
  ∀ (x : StateWord) (j : ℕ), curvature l x j ≤ exp (-(j:ℝ)*μ)^2 * curvature l x 0

def Survives (l : ℕ) := ∃ x, 0 < curvature l x 0

lemma read_energy (h : Realizes l φ) (t : Acts φ A.T) (x : StateWord) (j : ℕ) :
    curvature l x j = ‖A.T j (delta A (φ x))‖^2 := by
  have e (i : ℕ) : (⟪φ x,A.T i (φ x)⟫_ℂ).re = response l x i := by
    rw [t.2,h.inner];rfl
  rw [← CommonTime.energy_square,CommonTime.energy_step,
    CommonTime.gradient,CommonTime.gradient,e,e,e,curvature]
  ring

lemma at_zero (h : Realizes l φ) (t : Acts φ A.T) (x : StateWord) :
    curvature l x 0 = ‖delta A (φ x)‖^2 := by rw [read_energy A h t,Nat.cast_zero,A.start]

theorem excitation (h : Realizes l φ) (t : Acts φ A.T) :
    Active A ↔ Survives l := by
  constructor
  · intro g
    by_contra e
    apply CommonTime.trivial_of_constant A (generates A h) _ g
    intro x
    by_contra q
    exact e ⟨x,by rw [at_zero A h t];exact sq_pos_of_pos (norm_pos_iff.mpr q)⟩
  rintro ⟨x,q⟩
  refine ⟨_,CommonTime.delta_excited A (φ x),fun e => ?_⟩
  rw [at_zero A h t,e,norm_zero] at q
  norm_num at q

theorem gap_iff [CompleteSpace E] (h : Realizes l φ) (t : Acts φ A.T) (p : 0 < μ) :
    Gap A μ ↔ Decay l μ := by
  constructor
  · intro g x j
    rw [at_zero A h t,read_energy A h t,← mul_pow]
    have y := g _ (CommonTime.delta_excited A (φ x)) j
    rw [NNReal.coe_natCast] at y
    exact pow_le_pow_left₀ (norm_nonneg _) y 2
  intro g
  refine CommonTime.transfer A (generates A h) fun x => ?_
  let y := delta A (φ x)
  change sharp A μ y
  apply (CommonTime.sharpen A).mp
  refine ⟨exp μ * ‖y‖,fun s => (CommonTime.floor_bound A p s y).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  generalize ⌊(s:ℝ)⌋₊ = j
  have f := g x j
  rw [at_zero A h t,read_energy A h t,← mul_pow] at f
  rw [CommonTime.weight,NNReal.coe_natCast,← le_inv_mul_iff₀ (exp_pos _),← exp_neg,← neg_mul]
  exact le_of_sq_le_sq f (by positivity)

#print axioms read_energy
#print axioms at_zero
#print axioms excitation
#print axioms gap_iff

end YMCS.Marked.InfiniteBox
