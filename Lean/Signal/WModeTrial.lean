import WModeSquare
/-! Finite input for a visible mode, using the full signed two-square comparisons. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open scoped InnerProductSpace
variable {N : Shape} {k : ℕ}

open Time.Separation
variable {β δ A B : ℝ} {a : ℕ} {f : Bump}

abbrev Placement (N : Shape) (δ : ℝ) :=
  Fin (length (N 2).val δ) × Plane.Base N

def sampleLaw (f : Bump) (N : Shape) (δ : ℝ) : Placement N δ → ℝ :=
  joint (Time.Separation.weight f N) _

structure Trial (N : Shape) (β : ℝ) (k a : ℕ) (f : Bump) (δ A B : ℝ)
    (Q : Placement N δ → Placement N δ → ℝ) : Prop where
  energy : A ≤ avg2 (sampleLaw f N δ) Q
  near : ∀ i j, (delay i j:ℝ) < δ^2*(N 2).val →
    ∀ x y, f.price N x ≠ 0 → f.price N y ≠ 0 →
      Q (i,x) (j,y) ≤ B*(1+Real.log (zoom (N 2).val (delay i j)))
  good : ∀ i j, δ^2*(N 2).val ≤ (delay i j:ℝ) →
    ∀ x y, f.price N x ≠ 0 → f.price N y ≠ 0 →
      Match N β k a (i.val-j.val) A (Q (i,x) (j,y)) x y

theorem Trial.witness {Q : Placement N δ → Placement N δ → ℝ}
    (t : Trial N β k a f δ A B Q) (e : EvenBox N) (d : 0 < δ) (v : 1 ≤ δ^2*(N 2).val)
    (b : 0 ≤ B) (small : 128*B < A) (m : 0 < f.total N) :
    ∃ u : ℤ, (u:ℝ)/(N 2).val ∈ Set.Icc (δ^2) δ ∧
      A^2 * (f.total N)^2 / 2 ≤ jump N β k a u (localTest f) := by
  let p := Time.Separation.weight f N
  have price (x : Plane.Base N) (u : p x ≠ 0) : f.price N x ≠ 0 :=
    fun g => u (by simp [p,Time.Separation.weight,g])
  have h : ∑ x, p x = 1 := by
    simp only [p,Time.Separation.weight,← sum_div]
    exact div_self m.ne'
  have y (x) : 0 ≤ p x := div_nonneg (f.price_nonneg _ _) m.le
  obtain ⟨i,j,g,k₀⟩ := select_dates (N 2).pos d v b small y h Q t.energy
    (fun i j l x y z w => t.near i j l x y (price x z) (price y w))
  have u := avg2_tangent y h (H:=benefit N β k a (i.val-j.val)) (A:=A)
    (by linarith) k₀ (fun x y z w => (t.good i j g x y (price x z) (price y w)).bound)
  have n : 0 < ((N 2).val:ℝ) := by exact_mod_cast (N 2).pos
  refine ⟨delay i j,?_,?_⟩
  · rw [Int.cast_natCast]
    exact ⟨(le_div_iff₀ n).mpr g,(div_le_iff₀ n).mpr (delay_upper d i j)⟩
  rw [← unsigned e f,as_mean e f m]
  unfold p at u
  linarith only [mul_le_mul_of_nonneg_left u (sq_nonneg (f.total N))]

#print axioms Trial.witness

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
