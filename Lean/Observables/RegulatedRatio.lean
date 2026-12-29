import RegulatedCylinder

/-!
# A two-trace retention check with an integer ratio of time counts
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
open Five.Exterior.Slab.AlongTime (residual residual_anti residual_nn)
variable {β ε δ z : ℝ} {sp : Spectrum (Stress.rect Z₀)}
variable {N₀ : Mesh 1 → ℕ} {Y₀ : ℕ → ℝ}
variable {J : Coordinates m}

def readAt (l : ℕ) (A B : Beam) (w : Mesh 1) (n : ℕ) :=
  Stress.leafLog (beta 1 w.a) l (BoxControl.full w n) (A.len w) (B.len w)

def accepts (l : ℕ) (A B : Beam) (d : ℕ) (w : Mesh 1) (n : ℕ) :=
  0 < n ∧ (n-1:ℝ)*log d - 1 ≤ (n:ℝ)*readAt l A B w n - readAt l A B w (n*n)

def atCount (l : ℕ) (A B : Beam) (w : Mesh 1) (n : ℕ) :=
  countAt l A B w (BoxControl.full w n)

lemma atCount_pos (l : ℕ) (A B : Beam) (w : Mesh 1) (n : ℕ) :
    0 < atCount l A B w n := pop_pos ..

lemma multiple (w : Mesh 1) (q : 0 < n) :
    BoxControl.full w (n*n) = n * BoxControl.full w n := by
  rw [BoxControl.full_eq w (Nat.mul_pos q q),BoxControl.full_eq w q]
  ring

lemma multiple_cancel (l : ℕ) (A B : Beam) (w : Mesh 1) (q : 0 < n) :
    (n:ℝ)*readAt l A B w n - readAt l A B w (n*n) =
      (n:ℝ)*log (atCount l A B w n) - log (atCount l A B w (n*n)) := by
  simp only [atCount,countAt,pop,log_exp,Slab.AlongTime.residual,readAt,multiple w q]
  push_cast
  ring

lemma logs_decrease (l : ℕ) (A B : Beam) (w : Mesh 1) (q : 0 < n) :
    log (atCount l A B w (n*n)) ≤ log (atCount l A B w n) := by
  refine log_le_log (atCount_pos ..) (pop_anti (held w) l _ _ (BoxControl.full_big w n) ?_)
  rw [multiple w q]
  exact Nat.le_mul_of_pos_left _ q

lemma accept_lower (h : accepts l A B d w n) :
    exp (log d - (log d+1)/n) ≤ atCount l A B w n := by
  have v : 0 ≤ log (atCount l A B w (n*n)) :=
    log_nonneg (pop_one (held w) l _ _ (BoxControl.full_big w (n*n)))
  obtain ⟨q,u⟩ := h
  rw [multiple_cancel l A B w q] at u
  rw [← log_le_log_iff (exp_pos _) (atCount_pos ..),log_exp]
  have i : (0:ℝ) < n := by exact_mod_cast q
  field_simp
  linarith only [u,v]

#print axioms atCount_pos
#print axioms multiple
#print axioms multiple_cancel
#print axioms logs_decrease
#print axioms accept_lower

end YMCS.Marked.InfiniteBox.Cylinder
