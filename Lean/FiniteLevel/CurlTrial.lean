import CurlIntegral
/-!
# Using the real Gaussian link measure in the existing shell comparison
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open FiveBox
open FiveBox.Momentum (angle)
variable {N n i j m k : ℕ} {s : ℝ}

open Torus Five.Exterior Five.Exterior.Slab InfiniteBox FiveBox
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong
open InfiniteBox.FiniteRead.Fusion.Strong.Eight
open XJ.Match.Compatible.Separated Shell
variable {α : Type} {U : Filter α} {D : α → ℝ} {P Q : α → ℂ}
variable {l r : ℕ} {c : Free.Span}

def IntegralTests (U : Filter α) (D : α → ℝ) (P Q : α → ℂ) :=
  ∃ l A B θ R δ K : ℝ, 2 ≤ l ∧ 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ θ ∧ θ < 1 ∧ 0 < δ ∧ 1 ≤ K ∧
    ∃ᶠ F : ℝ in atTop, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ x in U, ∃ (L : ℕ+) (m n : ℕ), L.val = 8*m*n ∧ 0 < m ∧ 2 ≤ n ∧
        Trial (D x) l F A B θ R δ K ε (P x) (Q x) (reading L n)

theorem integral_iff : IntegralTests U D P Q ↔ FiniteTests U D P Q := by
  constructor
  · rintro ⟨l,A,B,θ,R,δ,K,e,a,b,v,r,h,k,t⟩
    refine ⟨l,A,B,θ,R,δ,K,e,a,b,v,r,h,k,t.mono fun F f ε u => ?_⟩
    filter_upwards [f ε u] with x y
    obtain ⟨L,m,n,q,w,z,g⟩ := y
    refine ⟨L,m,n,q,w,z,?_⟩
    rw [reading_eq] at g
    rw [← pair_cast z (show n+2 ≤ L.val by rw [q]; nlinarith)]
    exact g
  rintro ⟨l,A,B,θ,R,δ,K,e,a,b,v,r,h,k,t⟩
  refine ⟨l,A,B,θ,R,δ,K,e,a,b,v,r,h,k,t.mono fun F f ε u => ?_⟩
  filter_upwards [f ε u] with x y
  obtain ⟨N,m,n,q,w,z,g⟩ := y
  refine ⟨⟨N,by rw [q]; positivity⟩,m,n,q,w,z,?_⟩
  rw [reading_eq]
  rw [← pair_cast z (show n+2 ≤ N by rw [q]; nlinarith)] at g
  exact g

theorem IntegralTests.gap [U.NeBot]
    (f : IntegralTests U D (fun x => (D x:ℂ)^6 * two l c (D x))
      (fun x => (D x:ℂ)^48 * sixteen l c (D x)))
    (o : 0 < r) (h : ThinDisk.test l r ∨ ThinDisk.wallTest l r)
    (d : Tendsto D U (𝓝 0)) (p : ∀ᶠ x in U, 0 < D x) : GapAt l r :=
  AxialTests.gap (c:=c) (integral_iff.mp f) o h d p

#print axioms integral_iff
#print axioms IntegralTests.gap

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
