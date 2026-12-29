import LateAnchor
import LateBound

/-!
# A limiting bound on dependence on the order of limits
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

def InsideRadius (S : Base) (l : ℕ) (P : Plan m) (R ε : ℝ) :=
  ∀ T, R ≤ T → dist (torus l S.x S.y P T) (plane l P) ≤ ε

lemma InsideRadius.cylinder {S : Base} {R : ℝ} (h : InsideRadius S l P R ε)
    (q : ∀ T, R ≤ T → Clear P (cell T S.x S.y)) :
    Tendsto (torus l S.x S.y P) atTop (𝓝 (limit l S.x S.y P)) ∧
      dist (limit l S.x S.y P) (plane l P) ≤ ε := by
  have p := (separated_iff S.px S.py).mpr ((eventually_ge_atTop R).mono q)
  have a := tends l S.px S.py p
  exact ⟨a,le_of_tendsto (a.dist tendsto_const_nhds) ((eventually_ge_atTop R).mono h)⟩

lemma Grows.displacement (g : Grows J B₀ N₀) (s : ThermalBound.Scalar l r) (w : Upper P)
    (b : √(|fluctuation l P| * ((r:ℝ)-1)) < ε) :
    ∀ᶠ i in J, InsideRadius (B₀ i) l P (anchorTime N₀ i) ε := by
  obtain ⟨Z₀,z,d,μ,f,p,k,v,a⟩ := s
  have u : ThermalBound.Scalar l d := ⟨_,_,_,_,f,p,le_rfl,v,a⟩
  have t := ((exp_fades v (pref d)).comp (grow_two.comp g.1)).const_mul 7
  have c := (g.variance u w).abs.mul ((t.const_add (d:ℝ)).sub_const 1)
  have h := c.sqrt.add ((g.anchor u w.1).dist (tendsto_const_nhds (x:=plane l P)))
  rw [mul_zero,add_zero,dist_self,add_zero] at h
  have j : √(|fluctuation l P| * ((d:ℝ)-1)) < ε :=
    lt_of_le_of_lt (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (sub_le_sub (by exact_mod_cast k : (d:ℝ) ≤ r) le_rfl) (abs_nonneg _))) b
  obtain ⟨y,M,q⟩ := g
  filter_upwards [q,h.eventually (gt_mem_nhds j),
    y.eventually (variance_bound f a p (LimitRank.pref_pos d) v w M)] with i x e t
  intro T a
  refine (dist_triangle _ (torus l (B₀ i).x (B₀ i).y P (anchorTime N₀ i)) _).trans
    (le_trans (add_le_add ?_ le_rfl) e.le)
  exact Real.le_sqrt_of_sq_le (t _ _ x _ a)

#print axioms InsideRadius.cylinder
#print axioms Grows.displacement

end YMCS.Marked.InfiniteBox.Cylinder
