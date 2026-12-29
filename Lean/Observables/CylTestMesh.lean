import CylTestNecessary

/-!
# The cutoff test uses two unmarked traces and four marked readings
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

def logPanel (S : Base) (l n : ℕ) (w : Mesh 1) :=
  Stress.panel w (l:ℤ) (full w (3*n)) ((spatial S.px).len w) ((spatial S.py).len w)

def meshRank (S : Base) (l n : ℕ) (w : Mesh 1) :=
  exp (2 * logPanel S l n w - logPanel S l (2*n) w)

def meshReading (S : Base) (l : ℕ) (P : Plan m) (n : ℕ) (w : Mesh 1) :=
  Torus.moment w.a (beta 1 w.a) (l:ℤ) w.ref P.labels
    (lattice (strip S w (3*n)) (round P) w)

def meshNoise (S : Base) (l : ℕ) (P : Plan m) (n : ℕ) (w : Mesh 1) :=
  normSq w l P (lattice (strip S w (3*n)) (round P) w) - ‖meshReading S l P n w‖^2

def meshPoints (l d : ℕ) (θ : ℝ) (x : Word S) (n : ℕ) (w : Mesh 1) :=
  let A := positioned x x
  let B := positioned (advance x 1) x
  score d θ (meshRank S l n w) (meshReading S l A n w) (meshReading S l B n w)
    (meshNoise S l A n w) (meshNoise S l B n w)

lemma meshRank_limit (S : Base) (f : Replicas.Profile l Z₀) (q : 0 < n) :
    Tendsto (meshRank S l n) BoxControl.fine (𝓝 (rankAt Z₀ S n)) := by
  let A := spatial S.px
  let B := spatial S.py
  have h := Stress.panel_limit (Q:=id) (M:=A.len) (J:=B.len)
    f BoxControl.shrinks A.pos B.pos A.reaches B.reaches
  have u (t : ℕ) (v : 0 < t) : Tendsto (logPanel S l t) BoxControl.fine
      (𝓝 (Stress.rect Z₀ (2*t) S.x S.y)) := by
    rw [← anchor]
    exact h _ (BoxControl.positive (by omega : 0 < 3*t)) _ (BoxControl.count_limit (by omega : 0 < 3*t))
  have j := u (2*n) (by omega)
  push_cast at j
  exact (((u n q).const_mul 2).sub j).rexp

lemma meshReading_limit (l : ℕ) (h : Room S P n) :
    Tendsto (meshReading S l P n) BoxControl.fine (𝓝 (reading S l P n)) := by
  have v : 0 < 3*n := Nat.mul_pos (by decide) h.1
  have b := h.2.2.2.1
  unfold Base.period at b
  rw [← anchor] at b
  rw [reading,← anchor]
  exact raw_limit (spatial S.px) (spatial S.py) (arm v) l P b

lemma meshNoise_limit (l : ℕ) (h : Room S P n) :
    Tendsto (meshNoise S l P n) BoxControl.fine (𝓝 (noise S l P n)) := by
  have v : 0 < 3*n := Nat.mul_pos (by decide) h.1
  have b := h.2.2.2.2
  unfold Base.period at b
  rw [← anchor] at b
  have j := norm_limit (spatial S.px) (spatial S.py) (arm v) l P b
  change Tendsto _ _ (𝓝 (rp l S.x S.y P (length (3*n)))) at j
  rw [anchor] at j
  exact j.sub ((meshReading_limit l h).norm.pow 2)

lemma meshPoints_limit {x : Word S} (f : Replicas.Profile l Z₀) (d : ℕ) (r : Prepared x n θ) :
    Tendsto (meshPoints l d θ x n) BoxControl.fine (𝓝 (points Z₀ l d θ x n)) :=
  score_tends d θ (meshRank_limit S f r.left.1)
    (meshReading_limit l r.left) (meshReading_limit l r.right) (meshNoise_limit l r.left)
    (meshNoise_limit l r.right)

#print axioms meshRank_limit
#print axioms meshReading_limit
#print axioms meshNoise_limit
#print axioms meshPoints_limit

end YMCS.Marked.InfiniteBox.Cylinder
