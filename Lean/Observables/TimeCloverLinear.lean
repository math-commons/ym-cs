import TimeCloverSquare

/-!
# Real and imaginary components of the exterior response
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder.Response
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

variable {ι : Type} [Fintype ι]

open Stress.Time (anchored Units Reflected kernel)
variable {ρ : ℂ → ℝ} {j : ℕ} {D₁ : Mesh 1 → ℕ}
variable {π₀ : ℂ →L[ℝ] ℝ}

lemma project (π₀ : ℂ →L[ℝ] ℝ) (c d : ι → ℝ) (Y : ι → ℂ) :
    π₀ (∑ i, (c i : ℂ) * d i * Y i) = ∑ i, c i * (d i * π₀ (Y i)) := by
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc,← Complex.real_smul,← Complex.real_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

lemma real_kernel (x : ι → ℝ) (s : ι → ℕ) (f : ℕ → ℝ) (t : ℕ) :
    (∑ i, ∑ j, conj (x i:ℂ) * (x j:ℂ) * f (t+s i+s j)).re =
      Stress.Time.kernel f t x s := by
  simp only [Complex.conj_ofReal,← Complex.ofReal_mul,← Complex.ofReal_sum,
    Complex.ofReal_re,Stress.Time.kernel]

theorem reflected (h : Fits P n) (q : 0 < n) (A B : Beam) (l : ℕ)
    (p : ∀ z, |π₀ z| ≤ ‖z‖) :
    ∀ᶠ w in BoxControl.fine, Reflected (powerAt l A B n w)
      (fun j => powerAt l A B n w (countAt n w+j) * π₀ (record l A B P n w j))
      (countAt n w) (rawNorm (rectangle (arm q) A B) l P w) := by
  filter_upwards [joint h q A B l] with w y I o x s
  have b := y I o (fun i => (x i:ℂ)) s
  rw [real_kernel] at b
  rw [← project π₀ x (fun i => powerAt l A B n w (countAt n w+s i))
    (fun i => record l A B P n w (s i))]
  exact le_trans (sq_le_sq.mpr ((p _).trans (le_abs_self _))) b

#print axioms project
#print axioms real_kernel
#print axioms reflected

end YMCS.Marked.InfiniteBox.Cylinder.Response
