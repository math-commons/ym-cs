import BoxWordBound

/-!
# Continuum bounds on changes in a single period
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
open BoxControl (priceAt price_limit small cheap)
variable {Z₀ : Period → ℝ} {z : ℝ}

lemma Valid.spin_valid (h : Valid P) : Valid (spin P) := by
  refine ⟨fun i j e => h.1 (funext fun k => ?_),fun j i => h.2 j (cyc i)⟩
  obtain ⟨u,rfl⟩ := cyc.surjective k
  exact congrFun e u

lemma view_cycle (l : ℕ) (h : Valid P) (A : Room P a) (B : Room P b) (D : Room P c) :
    view l (spin P) b c a = view l P a b c := by
  haveI := BoxControl.fine_live
  have j := view_limit l (inside h.spin_valid B.spin_room D.spin_room A.spin_room) B.1 D.1 A.1
  exact tendsto_nhds_unique (j.congr fun w => rotate_base l P a b c w)
    (view_limit l (inside h A B D) A.1 B.1 D.1)

theorem comparison (f : Replicas.Profile l Z₀) (h : Valid P)
    (A : Room P a) (B : Room P b) (D : Room P c) (v : c ≤ d)
    (p : Envelope l P a b c H) :
    dist (view l P a b d) (view l P a b c)^2 ≤ H * |priceAt Z₀ a b c d| := by
  haveI := BoxControl.fine_live
  have u := D.mono v
  have x := view_limit l (inside h A B u) A.1 B.1 u.1
  have y := view_limit l (inside h A B D) A.1 B.1 D.1
  rw [dist_eq_norm]
  refine le_of_tendsto_of_tendsto ((x.sub y).norm.pow 2)
    ((price_limit f A.1 B.1 D.1 v).abs.const_mul H) ?_
  filter_upwards [p,D.safe,u.safe] with w q g j
  exact change_side q D.1 v g j

def Edges (l : ℕ) (P : Plan m) (n : ℕ) (H : ℝ) :=
  ∀ a b c d, band n a → band n b → band n c → band n d → c ≤ d →
    dist (view l P a b d) (view l P a b c) ≤ H

def Rates (l : ℕ) (μ : ℝ) :=
  ∀ {m : ℕ} (P : Plan m), Valid P → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
    Edges l P n (C * exp (-μ)^n)

lemma cost (C μ : ℝ) (r n : ℕ) :
    (C * exp (μ/4*n)) * (16 * small r μ n) =
      (C*16*LimitRank.pref r) * (exp (-(μ/8))^n)^2 := by
  rw [BoxControl.small,← exp_nat_mul,sq,← exp_add]
  convert_to (C*16*LimitRank.pref r) * (exp (μ/4*n) * exp (-μ*((n:ℝ)/2))) = _ using 1
  · ring
  rw [← exp_add];congr 2;ring


theorem rates (s : Scalar l r) : ∃ μ : ℝ, 0 < μ ∧ Rates l μ := by
  have t := s
  obtain ⟨Z₀,z,d,μ,f,p,_,v,g⟩ := s
  refine ⟨μ/8,by positivity,?_⟩
  intro m P h
  obtain ⟨C,j,e,b⟩ := growth t h
  have u : 0 < LimitRank.pref d := LimitRank.pref_pos d
  refine ⟨√(C*16*LimitRank.pref d),Real.sqrt_nonneg _,?_⟩
  filter_upwards [b,polynomial_cost (show 0 < μ/4 by positivity) j,
    cheap g v p,h.rooms] with n y q a₀ w
  intro a b c k A B D E z
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),← cost]
  have Y := (y a b c A B D).mono (mul_le_mul_of_nonneg_left q e)
  exact (comparison f h (w.mono A.1) (w.mono B.1) (w.mono D.1) z Y).trans
    (mul_le_mul_of_nonneg_left (a₀ a b c k A B D E z) (by positivity))

#print axioms Valid.spin_valid
#print axioms view_cycle
#print axioms comparison
#print axioms cost
#print axioms rates

end YMCS.Marked.InfiniteBox
