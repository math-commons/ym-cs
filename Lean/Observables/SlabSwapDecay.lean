import SlabSwapChord

/-!
# The same scalar trace exponent works for every reflected word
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

open Five.Exterior.LimitRank (pref Fast)
variable {F₀ : Period → ℝ} {z : ℝ}

lemma long_boxes : Comparable atTop (fun n => sides (halfLength n)) := by
  have u : Tendsto halfLength atTop atTop :=
    tendsto_atTop_mono (fun n => show (n:ℝ) ≤ halfLength n by unfold halfLength;linarith)
      tendsto_natCast_atTop_atTop
  exact ⟨fun n => 2 * halfLength n,1,one_pos,u.const_mul_atTop two_pos,Eventually.of_forall
    fun n i => ⟨le_rfl,by rw [one_mul];exact le_rfl⟩⟩

lemma response_limit (s : Scalar l r) (x : StateWord) (i j : ℕ) :
    Tendsto (fun n => corr l x.data (sides (halfLength n)) i j) atTop
      (𝓝 (response l x (i+j))) := by
  have p := pair_inj (x.upper.move_upper i (by positivity)) (x.upper.move_upper j (by positivity))
  have h := plane_translate l p (clock j)
  rw [balance,sub_self,move_zero] at h
  have y := ((limit s p long_boxes).const_mul (sign x.data))
  rw [h] at y
  have e : response l x (i+j) =
      (sign x.data * plane l (pair (move x.data ((i:ℝ)+j)) x.data)).re := by
    unfold response kernel gram advance
    simp
  rw [e]
  exact (Complex.continuous_re.tendsto _).comp y

lemma weighted_limit (s : Scalar l r) (x : StateWord) (μ : ℝ) (j : ℕ) :
    Tendsto (fun n => weightedJump l x.data μ n j) atTop
      (𝓝 (timeWeight μ j * curvature l x j)) := by
  have a := response_limit s x j j
  have b := response_limit s x (j+1) j
  have c := response_limit s x j (j+1)
  have d := response_limit s x (j+1) (j+1)
  have y := ((a.sub b).sub (c.sub d)).const_mul (timeWeight μ j)
  simp only [Nat.cast_add,Nat.cast_one,show j+1+j=j+j+1 by omega,
    show j+(j+1)=j+j+1 by omega,show j+1+(j+1)=j+j+1+1 by omega] at y
  have h : curvature l x j = response l x (j+j) - response l x (j+j+1) -
      (response l x (j+j+1) - response l x (j+j+1+1)) := by unfold curvature;ring
  rw [h]
  exact y

theorem trace_decay (f : Replicas.Profile l F₀)
    (a : Fast (Stress.rect F₀) z d (pref d) μ) (b : 0 < d) (v : 0 < μ) :
    Decay l μ := by
  have s : Scalar l d := ⟨_,_,_,_,f,b,le_rfl,v,a⟩
  intro x j
  have y := interpolate (weighted_limit s x μ) (weighted_midpoints l μ x.upper)
    (one_late s f a b v x.upper) j
  simp only [timeWeight,Nat.cast_zero,mul_zero,zero_mul,exp_zero,one_mul] at y
  rw [← exp_nat_mul]
  push_cast
  rw [show 2*(-(j:ℝ)*μ) = -(2*j*μ) by ring,exp_neg,inv_mul_eq_div,le_div_iff₀
    (exp_pos _),mul_comm]
  exact y

theorem scalar_decay (s : Scalar l r) : ∃ μ, 0 < μ ∧ Decay l μ := by
  obtain ⟨_,_,_,μ,f,b,_,v,a⟩ := s
  exact ⟨μ,v,trace_decay f a b v⟩

#print axioms long_boxes
#print axioms response_limit
#print axioms weighted_limit
#print axioms trace_decay
#print axioms scalar_decay

end YMCS.Marked.InfiniteBox
