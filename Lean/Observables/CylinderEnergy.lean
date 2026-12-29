import CylinderRegular

/-!
# Response energy and the spectral criterion on the cylinder
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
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
variable {ι : Type} [Fintype ι] {s₀ : ι → ℕ} {R q : ℝ}
variable {S : Base} {t₀ t₁ b₀ R₀ : ℝ}
open scoped InnerProductSpace NNReal
open UniformSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : Word S → E}

variable (F : CommonTime.Flow E)
open CommonTime (Gap Active delta sharp energy)

def response (l : ℕ) (x : Word S) (j : ℕ) :=
  (kernel l (advance x j) x).re

def curvature (l : ℕ) (x : Word S) (j : ℕ) :=
  response l x (j+j) - 2 * response l x (j+j+1) + response l x (j+j+1+1)

def Decay (S : Base) (l : ℕ) (μ : ℝ) :=
  ∀ (x : Word S) (j : ℕ), curvature l x j ≤ exp (-(j:ℝ)*μ)^2 * curvature l x 0

def Survives (S : Base) (l : ℕ) := ∃ x : Word S, 0 < curvature l x 0

lemma read_energy (h : Realizes l φ) (t : Acts φ F.T) (x : Word S) (j : ℕ) :
    curvature l x j = ‖F.T j (delta F (φ x))‖^2 := by
  have e (i : ℕ) : (⟪φ x,F.T i (φ x)⟫_ℂ).re = response l x i := by
    rw [t.2,h.inner];rfl
  rw [← CommonTime.energy_square,CommonTime.energy_step,
    CommonTime.gradient,CommonTime.gradient,e,e,e,curvature]
  ring

lemma at_zero (h : Realizes l φ) (t : Acts φ F.T) (x : Word S) :
    curvature l x 0 = ‖delta F (φ x)‖^2 := by rw [read_energy F h t,Nat.cast_zero,F.start]

theorem excitation (h : Realizes l φ) (t : Acts φ F.T) :
    Active F ↔ Survives S l := by
  constructor
  · intro g
    by_contra e
    apply CommonTime.trivial_of_constant F (generates F h) _ g
    intro x
    by_contra q
    exact e ⟨x,by rw [at_zero F h t];exact sq_pos_of_pos (norm_pos_iff.mpr q)⟩
  rintro ⟨x,q⟩
  refine ⟨_,CommonTime.delta_excited F (φ x),fun e => ?_⟩
  rw [at_zero F h t,e,norm_zero] at q
  norm_num at q

theorem gap_iff [CompleteSpace E] (h : Realizes l φ) (t : Acts φ F.T) (p : 0 < μ) :
    Gap F μ ↔ Decay S l μ := by
  constructor
  · intro g x j
    rw [at_zero F h t,read_energy F h t,← mul_pow]
    have y := g _ (CommonTime.delta_excited F (φ x)) j
    rw [NNReal.coe_natCast] at y
    exact pow_le_pow_left₀ (norm_nonneg _) y 2
  intro g
  refine CommonTime.transfer F (generates F h) fun x => ?_
  let y := delta F (φ x)
  change sharp F μ y
  apply (CommonTime.sharpen F).mp
  refine ⟨exp μ * ‖y‖,fun s => (CommonTime.floor_bound F p s y).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  generalize ⌊(s:ℝ)⌋₊ = j
  have f := g x j
  rw [at_zero F h t,read_energy F h t,← mul_pow] at f
  rw [CommonTime.weight,NNReal.coe_natCast,← le_inv_mul_iff₀ (exp_pos _),← exp_neg,← neg_mul]
  exact le_of_sq_le_sq f (by positivity)

#print axioms read_energy
#print axioms at_zero
#print axioms excitation
#print axioms gap_iff

end YMCS.Marked.InfiniteBox.Cylinder
