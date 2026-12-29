import SlabSwapMesh

/-!
# Continuum swap estimate on a fixed cube and shorter torus
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}

variable {F₀ : Period → ℝ}

def chargeCost (F₀ : Period → ℝ) (a c d : ℕ) :=
  4 * bill F₀ a a c (c+c) * bill F₀ a a d a *
    |LengthChange.factor F₀ (length a) (length a) (length c) (length d)|

lemma fee_limit (f : Replicas.Profile l F₀) (q : 0 < c) (v : 0 < d) (e : a = c+c+d) :
    Tendsto (fee l a c d) BoxControl.fine (𝓝 (chargeCost F₀ a c d)) := by
  have p : 0 < a := by omega
  have u := toll_limit f p p q (by omega : c < c+c)
  have z := toll_limit f p p v (by omega : d < a)
  have j := LengthChange.factor_limit (D:=id) (R:=fun w => cut w c) (V:=fun w => cut w d)
    f BoxControl.shrinks (BoxControl.positive p) (BoxControl.positive p)
    (BoxControl.positive q) (BoxControl.positive v)
    (BoxControl.count_limit p) (BoxControl.count_limit p)
    (BoxControl.count_limit q) (BoxControl.count_limit v)
  exact (((u.const_mul 4).mul z).mul j.abs)

lemma short_limit (l : ℕ) (p : 0 < a) (q : 0 < c)
    (h : Clear (pair P P) (periods a a c)) :
    Tendsto (fun w => pairing w l P (lattice (sheet w a c) (round P) w)
      (lattice (sheet w a c) (round P) w)) BoxControl.fine
      (𝓝 (corr l P (periods a a c) 0 0)) := by
  have z : Tracks (move P 0) (round P) := by rw [move_zero];exact round_tracks P
  have v : Clear (pair (move P 0) (move P 0)) (periods a a c) := by rwa [move_zero]
  exact pairing_limit l v (G:=rectangle (arm q) (arm p) (arm p))
    (rect_limit _ _ _ BoxControl.shrinks) (fun _ => rfl) (fun _ => rfl) z z

lemma cube_periods (a : ℕ) : periods a a a = sides ((a:ℝ)/3) := by
  funext i
  fin_cases i <;> change (2:ℝ)*a/3 = 2*(a/3) <;> ring

theorem swap_bound (f : Replicas.Profile l F₀) (q : 0 < c) (v : d = c+3) (e : a = c+c+d)
    (p : Fits P ((c:ℝ)/3)) (h : Clear (pair P P) (periods a a c)) :
    oscillation (corr l P (sides ((a:ℝ)/3))) ((c:ℝ)/3) ((c:ℝ)/3) ≤
      chargeCost F₀ a c d * |corr l P (periods a a c) 0 0| := by
  haveI := BoxControl.fine_live
  have A : 0 < a := by omega
  have D : 0 < d := by omega
  have g : Tendsto (grid A) BoxControl.fine (approach thermalNode (sides ((a:ℝ)/3))) := by
    rw [← cube_periods]
    exact rect_limit _ _ _ BoxControl.shrinks
  have m : (a:ℝ) = c+c+(c+3:ℝ) := by rw [e,v];push_cast;rfl
  have u := shifted_tracks P D
  rw [show (d:ℝ)/3 = c/3+1 by rw [v];push_cast;ring] at u
  have j := jump_limit l (p.later (by positivity : (0:ℝ) ≤ c/3)
      (by linarith : (c:ℝ)/3+c/3 ≤ a/3))
    (p.later (by positivity) (by linarith)) g (fun _ => rfl) (fun _ => rfl)
    (shifted_tracks P q) u
  exact le_of_tendsto_of_tendsto j ((fee_limit f q D e).mul (short_limit l A q h).abs)
    (jump_mesh l q D e p.2.1 (fun i => (abs_lt.mp (p.2.2 i 2)).2))

#print axioms fee_limit
#print axioms short_limit
#print axioms cube_periods
#print axioms swap_bound

end YMCS.Marked.InfiniteBox
