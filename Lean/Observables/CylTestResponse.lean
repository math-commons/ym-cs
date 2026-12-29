import CylTestSpace
import ReadSignal

/-!
# A one-step difference detects cylinder activity at any multiplicity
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
open LimitRank (Fast pref Uniform)
variable {sp : Spectrum (Stress.rect Z₀)} {κ η δ ε γ M ρ σ : ℝ} {i : ℕ}
variable {ι : Type*} {J : Filter ι} {B₀ : ι → Base} {times : ι → ℝ} {N₀ : ι → ℕ}
open scoped NNReal InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ψ : StateWord → E} {F : CommonTime.Flow E}
open CommonTime (Gap excited)
variable {S : Base} {R θ τ α : ℝ}
open Stress (effective heatMass)

def positioned (x y : Word S) := FiniteRead.placedPair x.forget y.forget

lemma in_front (x y : Word S) : Forward S.x S.y (positioned x y) :=
  ⟨(x.upper.pair y.upper).translate _,fun i => (FiniteRead.validPair x.forget y.forget).2 i 2⟩

lemma kernel_placed (l : ℕ) (x y : Word S) :
    kernel l x y = InfiniteBox.sign y.data * limit l S.x S.y (positioned x y) :=
  congrArg (InfiniteBox.sign y.data * ·)
    (invariant l S.px S.py (x.upper.pair y.upper) _)

lemma signal_read (l : ℕ) (x : Word S) :
    curvature l x 0 = (kernel l x x).re - (kernel l (advance x 1) x).re -
      ((kernel l x (advance x 1)).re - (kernel l (advance x 1) (advance x 1)).re) := by
  obtain ⟨V,n,i,c,B,ψ,t⟩ := construct S l
  rw [at_zero B t.products t.shifts,CommonTime.delta,t.shifts.2]
  have u := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (ψ x - ψ (advance x 1))
  have h := congrArg Complex.re u
  simp only [_root_.inner_sub_left,_root_.inner_sub_right,t.products.inner,Complex.sub_re,
    RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.ofReal_re] at h
  linarith only [h]

theorem tests (S : Base) (l : ℕ) :
    Survives S l ↔ ∃ x : Word S, limit l S.x S.y (positioned x x) ≠ limit l S.x S.y (positioned (advance x 1) x) := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨x,fun e => ?_⟩
    have y : kernel l x x = kernel l (advance x 1) x := by rw [kernel_placed,e,← kernel_placed]
    have b : (kernel l (advance x 1) (advance x 1)).re ≤ (kernel l x x).re :=
      diagonal_le l x.upper (show (0:ℝ) ≤ (↑(1:ℝ≥0):ℝ) from by positivity)
    rw [signal_read l,adjoint l (advance x 1) x,Complex.conj_re,← y] at h
    linarith only [h,b]
  rintro ⟨x,h⟩
  obtain ⟨V,n,i,c,B,ψ,t⟩ := construct S l
  refine ⟨x,?_⟩
  rw [at_zero B t.products t.shifts,CommonTime.delta,t.shifts.2]
  apply sq_pos_of_ne_zero
  intro v
  have y : ψ x = ψ (advance x 1) := sub_eq_zero.mp (norm_eq_zero.mp v)
  have b : kernel l x x = kernel l (advance x 1) x := by
    rw [← t.products.inner,← t.products.inner,y]
  have z : InfiniteBox.sign x.data ≠ 0 := norm_pos_iff.mp ((FiniteRead.parity_unit x.forget).symm ▸ one_pos)
  rw [kernel_placed,kernel_placed l (advance x 1)] at b
  exact h (mul_left_cancel₀ z b)

#print axioms in_front
#print axioms kernel_placed
#print axioms signal_read
#print axioms tests

end YMCS.Marked.InfiniteBox.Cylinder
