import RegulatedRetain

/-!
# The reflected comparison tends to zero after increasing its anchor time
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

def errAt (l : ℕ) (A B : Beam) (P : Plan m) (sp : Spectrum (Stress.rect Z₀)) (d n : ℕ) :=
  |rp l A.size B.size P (length n)| *
    (Stress.heatMass (Stress.slice Z₀ A.size B.size) (sp.L A.size B.size) (length n) / d - 1)

lemma err_vanishes (l : ℕ) (sp : Spectrum (Stress.rect Z₀))
    (h : Stress.Edge (sp.L A.size B.size) d) (p : Forward A.size B.size P) :
    Tendsto (errAt l A B P sp d) atTop (𝓝 0) := by
  have t := (Complex.continuous_re.tendsto _).comp
    (((tends l A.pos B.pos (p.pair p)).comp length_top).const_mul (sign P))
  have w := t.abs.mul (((count_large sp h).div_const (d:ℝ)).sub_const 1)
  rw [div_self (by exact_mod_cast h.1.ne' : (d:ℝ) ≠ 0),sub_self,mul_zero] at w
  exact w

lemma compare_late (f : Replicas.Profile l Z₀) (sp : Spectrum (Stress.rect Z₀))
    (h : Stress.Edge (sp.L A.size B.size) d) (y : LongTime N₀) (b : Retains l A B N₀ d)
    (p : Fits P n) (k : Tracks P J) (q : 0 < n) (i : Clear (pair P P) (cell (length n) A.size B.size))
    (c : errAt l A B P sp d n < ε^2) (e : 0 < ε) :
    ∀ᶠ w in BoxControl.fine, dist (rawAt l A B P J w (N₀ w))
      (placed (rectangle (arm q) A B) l P J w) < ε := by
  have j := (retains_iff f sp h y).mp b
  have u := (count_limit f sp A B (arm q)).div j (by exact_mod_cast h.1.ne' : (d:ℝ) ≠ 0)
  have v := (tracked_limit A B (arm q) l k i).abs.mul (u.sub_const 1)
  filter_upwards [v.eventually (gt_mem_nhds c),p.arbitrary k q A B l,y.past q] with w a t m
  exact lt_of_pow_lt_pow_left₀ 2 e.le ((t _ m).trans_lt a)

#print axioms err_vanishes
#print axioms compare_late

end YMCS.Marked.InfiniteBox.Cylinder
