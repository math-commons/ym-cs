import LateRaw

/-!
# Time extension at a fixed continuum base with mean subtraction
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

lemma Fits.connected_price (h : Fits P n) (q : 0 < n) (p : 0 < u) (A B : Beam) (l : ℕ) :
    ∀ᶠ w in BoxControl.fine, dist (value (rectangle (longer q p) A B) l P w)
      (value (rectangle (arm q) A B) l P w)^2 ≤
      (rawNorm (rectangle (arm q) A B) l P w - ‖value (rectangle (arm q) A B) l P w‖^2) *
        InfiniteBox.price l A B n u w := by
  filter_upwards [h.margin q A B,h.align q A B u] with w a b
  rw [dist_eq_norm]
  change ‖Torus.moment w.a (beta 1 w.a) l w.ref P.labels
    (lattice (dim (slots (tag n u) w) (A.len w) (B.len w)) (round P) w) - _‖^2 ≤ _
  rw [outer_eq]
  exact time_connected b a w l P

theorem time_centered (f : Replicas.Profile l Z₀) (A B : Beam) (h : Fits P n) (q : 0 < n)
    (p : 0 < u) (i : Clear (pair P P) (cell (length n) A.size B.size))
    (j : Clear P (cell (length n) A.size B.size))
    (k : Clear P (cell (length n+u) A.size B.size)) :
    dist (torus l A.size B.size P (length n+u)) (torus l A.size B.size P (length n))^2 ≤
      (rp l A.size B.size P (length n) - ‖torus l A.size B.size P (length n)‖^2) *
      LengthChange.factor Z₀ A.size B.size (length n) (length n+u+u) := by
  haveI := BoxControl.fine_live
  exact le_of_tendsto_of_tendsto
    (((raw_limit A B (longer q p) l P k).dist (raw_limit A B (arm q) l P j)).pow 2)
    ((norm_limit A B (arm q) l P i).sub
      ((raw_limit A B (arm q) l P j).norm.pow 2) |>.mul (limit_price f A B q p)) (h.connected_price q p A B l)

theorem short_centered (f : Replicas.Profile l Z₀) (g : Fits P (3*n)) (q : 0 < n)
    (x : 0 < X) (y : 0 < Y) (p : 2*(n:ℝ) ≤ T)
    (i : Clear (pair P P) (cell (2*n) X Y))
    (j : Clear P (cell (2*n) X Y)) (k : Clear P (cell T X Y)) :
    dist (torus l X Y P T) (torus l X Y P (2*n))^2 ≤
      (rp l X Y P (2*n) - ‖torus l X Y P (2*n)‖^2) * LengthChange.factor Z₀ X Y (2*n) (T+(T-2*n)) := by
  have h : 0 < 3*n := by omega
  have b := fun {u : ℝ} => time_centered f (spatial x) (spatial y) g h (u:=u)
  rw [anchor] at b
  rcases p.eq_or_lt with e|e
  · subst T
    rw [dist_self,zero_pow (by decide),sub_self,add_zero,
      BoxControl.ratio_identity _ _ _ _ _ 0,add_self_div_two,← sq,
      div_self (by unfold LimitRank.Z;positivity),sub_self,mul_zero]
  have z := b (sub_pos.mpr e) i j
  rw [add_sub_cancel] at z
  exact z k

#print axioms Fits.connected_price
#print axioms time_centered
#print axioms short_centered

end YMCS.Marked.InfiniteBox.Cylinder
