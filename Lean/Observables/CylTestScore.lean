import CylTestResponse

/-!
# A finite-period certificate for a gap and an active cylinder theory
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

def reading (S : Base) (l : ℕ) (P : Plan m) (n : ℕ) := torus l S.x S.y P (2*n)

def noise (S : Base) (l : ℕ) (P : Plan m) (n : ℕ) :=
  connected l S.x S.y P (2*n)

def score (d : ℕ) (θ R : ℝ) (u v : ℂ) (b c : ℝ) :=
  min (threshold d θ - R) (dist u v - (chargeAt d θ b + chargeAt d θ c))

def rankAt (Z₀ : Period → ℝ) (S : Base) (n : ℕ) :=
  effective (fun t => Stress.rect Z₀ t S.x S.y) (2*n)

def points (Z₀ : Period → ℝ) (l d : ℕ) (θ : ℝ) (x : Word S) (n : ℕ) :=
  let A := positioned x x
  let B := positioned (advance x 1) x
  score d θ (rankAt Z₀ S n) (reading S l A n) (reading S l B n) (noise S l A n) (noise S l B n)

structure Prepared (x : Word S) (n : ℕ) (θ : ℝ) : Prop where
  pos : 0 < θ
  lt : θ < 1
  left : Room S (positioned x x) n
  right : Room S (positioned (advance x 1) x) n

theorem success {x : Word S} (f : Replicas.Profile l Z₀)
    (h : HeatList (fun t => Stress.rect Z₀ t S.x S.y) W)
    (a : Flat W d) (p : 0 < d) (r : Prepared x n θ)
    (b : 0 < points Z₀ l d θ x n) :
    Stress.Edge W d ∧ Survives S l ∧
    0 < testRate θ (2*n) ∧ Gapped S l (testRate θ (2*n)) := by
  have g := r.left.1
  have v : 0 < 2*(n:ℝ) := by positivity
  obtain ⟨i,j⟩ := lt_min_iff.mp b
  obtain ⟨m,t,k⟩ := block_test h a p v r.pos r.lt (sub_pos.mp i)
  have y := testRate_pos r.pos r.lt v
  refine ⟨m,(tests S l).mpr ⟨x,?_⟩,y,(from_spectrum (S:=S) f h y k).2.2⟩
  intro e
  have left := reading_bound f h m r.left t.le
  have right := reading_bound f h m r.right t.le
  rw [e] at left
  exact (sub_pos.mp j).not_ge ((dist_triangle_right _ _ _).trans (add_le_add left right))

#print axioms success

end YMCS.Marked.InfiniteBox.Cylinder
