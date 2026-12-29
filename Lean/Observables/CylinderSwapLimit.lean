import CylinderSwapCost

/-!
# A time difference of cylinder products bounded by the scalar charge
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

variable {U₁ U₂ : Coordinates m}

lemma jump_limit (l : ℕ) (a : Within S (move P u) H) (d : Within S (move P (u+1)) H)
    (b : Tendsto G BoxControl.fine (approach thermalNode (S.period H)))
    (q : ∀ w, (G w).a = w.a) (e : ∀ w, (G w).ref = w.ref)
    (t : Tracks (move P u) U₁) (y : Tracks (move P (u+1)) U₂) :
    Tendsto (fun w => jump w l P (lattice (G w).sides U₁ w) (lattice (G w).sides U₂ w))
      BoxControl.fine (𝓝 (oscillation (corr l P (S.period H)) u u)) :=
  ((pairing_limit l (a.clear a) b q e t t).sub (pairing_limit l (d.clear a) b q e y t)).sub
    ((pairing_limit l (a.clear d) b q e t y).sub (pairing_limit l (d.clear d) b q e y y))

lemma short_limit (S : Base) (l : ℕ) (q : 0 < c)
    (h : Clear (pair P P) (cell (length c) S.x S.y)) :
    Tendsto (fun w => pairing w l P (lattice (strip S w c) (round P) w)
      (lattice (strip S w c) (round P) w)) BoxControl.fine
      (𝓝 (corr l P (cell (length c) S.x S.y) 0 0)) := by
  have z : Tracks (move P 0) (round P) := by rw [move_zero];exact round_tracks P
  have v : Clear (pair (move P 0) (move P 0)) (cell (length c) S.x S.y) := by rwa [move_zero]
  exact pairing_limit l v (G:=rectangle (arm q) (spatial S.px) (spatial S.py))
    (rect_limit _ _ _ BoxControl.shrinks) (fun _ => rfl) (fun _ => rfl) z z

theorem swap_bound (f : Replicas.Profile l Z₀) (q : 0 < c) (v : d = c+3) (e : a = c+c+d)
    (p : Within S P ((c:ℝ)/3)) :
    oscillation (corr l P (S.period ((a:ℝ)/3))) ((c:ℝ)/3) ((c:ℝ)/3) ≤
      charge S Z₀ a c d * |corr l P (cell (length c) S.x S.y) 0 0| := by
  haveI := BoxControl.fine_live
  have A : 0 < a := by omega
  have D : 0 < d := by omega
  have r (n : ℕ) : S.period (n/3) = cell (length n) S.x S.y := by
    rw [Base.period,BoxControl.length,← mul_div_assoc]
  have g : Tendsto (rectangle (arm A) (spatial S.px) (spatial S.py))
      BoxControl.fine (approach thermalNode (S.period ((a:ℝ)/3))) := by
    rw [r]
    exact rect_limit _ _ _ BoxControl.shrinks
  have m : (a:ℝ) = c+c+(c+3:ℝ) := by rw [e,v];push_cast;rfl
  have u := shifted_tracks P D
  rw [show (d:ℝ)/3 = c/3+1 by rw [v];push_cast;ring] at u
  have j := jump_limit l (p.later (by positivity : (0:ℝ) ≤ c/3)
      (by linarith : (c:ℝ)/3+c/3 ≤ a/3))
    (p.later (by positivity) (by linarith)) g (fun _ => rfl) (fun _ => rfl)
    (shifted_tracks P q) u
  have h := p.clear p
  rw [r] at h
  exact le_of_tendsto_of_tendsto j ((fee_limit S f q D e).mul (short_limit S l q h).abs)
    (jump_mesh S l q D e ⟨p.2.1.1.inj,p.2.1.2⟩ p.2.2)

#print axioms jump_limit
#print axioms short_limit
#print axioms swap_bound

end YMCS.Marked.InfiniteBox.Cylinder
