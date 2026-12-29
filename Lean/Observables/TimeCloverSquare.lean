import TimeCloverPrice

/-!
# Joint reflected bound on every set of exterior time counts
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

theorem joint (h : Fits P n) (q : 0 < n) (A B : Beam) (l : ℕ) :
    ∀ᶠ w in BoxControl.fine,
    ∀ (I : Type) (_ : Fintype I) (x : I → ℂ) (s : I → ℕ),
    ‖∑ i, x i * powerAt l A B n w (countAt n w+s i) * record l A B P n w (s i)‖^2 ≤
      rawNorm (rectangle (arm q) A B) l P w *
      (∑ i, ∑ j, conj (x i)*x j *
        powerAt l A B n w (countAt n w+s i+s j)).re := by
  filter_upwards [h.margin q A B,alignment h q A B] with w a b I o x s
  let J := lattice (box A B (arm q) w) (round P) w
  let F := piece w l P.labels J {base}
  have c : Continuous F := (cont ..).comp fill_cont
  have t := scaled_exterior (held w) l (A.len w) (B.len w) (cut w n)
    (fun i => cut w n+s i) F c x (adjust w l (A.len w) (B.len w) (rate l A B n w))
  have e (i) : LengthChange.avg (LengthChange.count (A.len w) (B.len w) (cut w n)
      (cut w n+s i)) (beta 1 w.a) l F = record l A B P n w (s i) := by
    unfold F J
    rw [same_base (b (s i)) a,base_eq,record]
    rw [show countAt n w+s i = LengthChange.side (cut w n) (cut w n+s i) by
      unfold countAt LengthChange.side;omega]
    rfl
  have j := early_pack (LengthChange.count (A.len w) (B.len w) (cut w n) (cut w n))
    a base_front w l P.labels
  simp_rw [e,kernel_power,same_power] at t
  unfold F J at t
  rw [square_identify _ _ _ _ _ j.2,panel_power,show LengthChange.side (cut w n) (cut w n) =
    countAt n w from rfl,base_one,mul_one] at t
  exact t

#print axioms joint

end YMCS.Marked.InfiniteBox.Cylinder.Response
