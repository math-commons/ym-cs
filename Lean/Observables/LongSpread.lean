import LongPrice

/-!
# A band persists to exponentially longer times unless the individual splittings are resolved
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

def Flat (W : ℕ → ℝ) (d : ℕ) := ∀ i < d, W i = W 0

lemma Flat.one (W : ℕ → ℝ) : Flat W 1 := by
  intro i e
  rw [show i = 0 by omega]

lemma Flat.retained (w : Flat W d) (h : HeatList f W) (U : ℝ) (c : 0 ≤ η) :
    Retained W d U η := by
  intro i e
  rw [w _ e]
  exact ⟨h.top,by simpa [Stress.jump,ShortTrace.energy,w _ e] using c⟩

lemma spread (h : LimitRank.Split W d T z (C*exp (-μ*T)) μ)
    (p : 0 < d) (c : 0 < C) {i : ℕ} (q : i < d) :
    0 < W i ∧ Stress.jump W i*T ≤ 2*√(108*C)*exp (-(μ/2)*T) := by
  have a (j) (u : j < d) :
      |T*(energy W j+z)| ≤ √(108*C)*exp (-(μ/2)*T) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow (√(108*C)), Real.sq_sqrt (by positivity),sq (exp _),← exp_add,
      show -(μ/2)*T+ -(μ/2)*T= -μ*T by ring,mul_assoc]
    exact (h.1 j u).2
  refine ⟨(h.1 _ q).1,?_⟩
  unfold Stress.jump
  linarith only [(abs_le.mp (a i q)).2,(abs_le.mp (a 0 p)).1]

def allowance (C : ℝ) := C + 2*√(108*C)

lemma window (h : LimitRank.Split W d T z (C*exp (-μ*T)) μ)
    (p : 0 < d) (c : 0 < C) (b : 0 < T) (u : 0 < U) (v : U ≤ T*exp (γ*T)) :
    Retained W d U (allowance C * exp (-(μ/2-γ)*T)) := by
  intro i q
  obtain ⟨a,j⟩ := spread h p c q
  refine ⟨a,le_of_mul_le_mul_right ?_ b⟩
  rw [mul_right_comm]
  have g := mul_le_mul j v u.le (by positivity)
  refine g.trans ?_
  rw [mul_comm T (exp _),← mul_assoc _ (exp (γ*T)) T, mul_assoc (2*√(108*C)),
    ← exp_add,show -(μ/2)*T+γ*T = -(μ/2-γ)*T by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left c.le) (exp_pos _).le) b.le

#print axioms Flat.one
#print axioms Flat.retained
#print axioms spread
#print axioms window

end YMCS.Marked.InfiniteBox.Cylinder
