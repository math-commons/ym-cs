import CylinderEndpoint

/-!
# The clover energy differences retain the full thermal exponent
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

lemma long_time : Tendsto (fun n => 2 * halfLength n) atTop atTop := by
  have u : Tendsto halfLength atTop atTop :=
    tendsto_atTop_mono (fun n => show (n:ℝ) ≤ halfLength n by unfold halfLength;linarith)
      tendsto_natCast_atTop_atTop
  exact u.const_mul_atTop two_pos

lemma response_limit (l : ℕ) (x : Word S) (i j : ℕ) :
    Tendsto (fun n => corr l x.data (S.period (halfLength n)) i j) atTop
      (𝓝 (response l x (i+j))) := by
  have p := (x.upper.later (by positivity : (0:ℝ) ≤ i)).pair (x.upper.later (by positivity : (0:ℝ) ≤ j))
  have h := invariant l S.px S.py p (clock j)
  rw [balance,sub_self,move_zero] at h
  have y := (((tends l S.px S.py p).comp long_time).const_mul (sign x.data))
  rw [h] at y
  have e : response l x (i+j) =
      (sign x.data * limit l S.x S.y (pair (move x.data ((i:ℝ)+j)) x.data)).re := by
    unfold response kernel gram advance
    simp
  rw [e]
  exact (Complex.continuous_re.tendsto _).comp y

lemma weighted_limit (l : ℕ) (x : Word S) (μ : ℝ) (j : ℕ) :
    Tendsto (fun n => weighted S l x.data μ n j) atTop
      (𝓝 (timeWeight μ j * curvature l x j)) := by
  have a := response_limit l x j j
  have b := response_limit l x (j+1) j
  have c := response_limit l x j (j+1)
  have d := response_limit l x (j+1) (j+1)
  have y := ((a.sub b).sub (c.sub d)).const_mul (timeWeight μ j)
  simp only [Nat.cast_add,Nat.cast_one,show j+1+j=j+j+1 by omega,
    show j+(j+1)=j+j+1 by omega,show j+1+(j+1)=j+j+1+1 by omega] at y
  have h : curvature l x j = response l x (j+j) - response l x (j+j+1) -
      (response l x (j+j+1) - response l x (j+j+1+1)) := by unfold curvature;ring
  rw [h]
  exact y

theorem Cooling.decay (h : Cooling Z₀ S.x S.y z d μ C) (f : Replicas.Profile l Z₀)
    (b : 0 < d) (v : 0 < μ) (p : 0 < C) : Decay S l μ := by
  intro x j
  have y := interpolate (weighted_limit l x μ) (weighted_midpoints (S:=S) l μ x.upper)
    (Cooling.one_late (S:=S) h f b v p x.upper) j
  simp only [timeWeight,Nat.cast_zero,mul_zero,zero_mul,exp_zero,one_mul] at y
  rw [← exp_nat_mul]
  push_cast
  rw [show 2*(-(j:ℝ)*μ) = -(2*j*μ) by ring,exp_neg,inv_mul_eq_div,le_div_iff₀
    (exp_pos _),mul_comm]
  exact y

#print axioms long_time
#print axioms response_limit
#print axioms weighted_limit
#print axioms Cooling.decay

end YMCS.Marked.InfiniteBox.Cylinder
