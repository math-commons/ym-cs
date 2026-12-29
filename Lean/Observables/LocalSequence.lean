import LocalAxes

/-!
# Summability and an explicit thermodynamic convergence bound
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart
open LengthChange (rect count Port)
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → WilsonSlice.Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

variable {u v w c i : ℕ} {d e : Axis} {f g : Input → ℂ}
open Sewing (Encodes)



open Real Cyclic
open Torus.Vacuum Torus.Vacuum.Comparison
variable {P : Rigid.Order} {o : Axis} {L K : Axis → ℕ}
variable {R U : Axis → ℕ}

open Five.Exterior.Counts (Thermodynamic)
variable {μ H B : ℝ} {x y z : ℕ}

open Clover (endRow endView end_cont mirrorField twice)
variable {X : Chart.Index}

variable {D : ℝ} {m₀ K₀ : ℕ}

lemma successive {F : ℕ → ℂ} {q : ℝ} (a : q ∈ Set.Ioo (0:ℝ) 1)
    (u : ∀ᶠ t in atTop, dist (F t) (F (t+1)) ≤ D * q ^ t) :
    ∃ z, ∀ᶠ t in atTop, dist (F t) z ≤ D/(1-q) * q ^ t := by
  obtain ⟨N,v⟩ := eventually_atTop.mp u
  let f (t : ℕ) := F (t+N)
  have y (t) : dist (f t) (f (t+1)) ≤ D*q^N*q^t := by
    unfold f
    rw [show t+1+N=t+N+1 by omega,mul_assoc,← pow_add,add_comm N]
    exact v _ (by omega)
  obtain ⟨z,w⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ a.2 y)
  refine ⟨z,?_⟩
  filter_upwards [eventually_ge_atTop N] with t h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  have b := dist_le_of_le_geometric_of_tendsto _ _ a.2 y w j
  unfold f at b
  rw [add_comm j N] at b
  rw [pow_add,div_mul_eq_mul_div,← mul_assoc]
  exact b

def Tends (β : ℝ) (l : ℕ) (f : Input → ℂ) (μ : ℝ) (z : ℂ) :=
  ∀ K : ℕ, 2 ≤ K → ∃ D > (0:ℝ), ∀ᶠ t in atTop,
    ∀ x ∈ Set.Icc (2*t) (K*t), ∀ y ∈ Set.Icc (2*t) (K*t), ∀ s ∈ Set.Icc (2*t) (K*t),
      dist (atBox β l f x y s) z ≤ D * rate μ ^ t

theorem local_limit (g : Thermodynamic β l m μ) (p : ∀ d, Local r d f)
    (w : Continuous f) : ∃ z, Tends β l f μ z := by
  obtain ⟨D,d,y⟩ := compare_cube g p w (by decide : 2 ≤ 4)
  let F (t : ℕ) := cubeRead β l f (2*t)
  have a : ∀ᶠ t in atTop, dist (F t) (F (t+1)) ≤ D * rate μ ^ t := by
    filter_upwards [y,eventually_ge_atTop 1] with t z e
    have u : 2*(t+1) ∈ Set.Icc (2*t) (4*t) := ⟨by omega,by omega⟩
    rw [dist_comm]
    exact z _ u _ u _ u
  have e := rate_range g.rate
  obtain ⟨z,b⟩ := successive e a
  refine ⟨z,fun K h => ?_⟩
  obtain ⟨C,c,u⟩ := compare_cube g p w h
  refine ⟨C+D/(1-rate μ),add_pos c (div_pos d (sub_pos.mpr e.2)),?_⟩
  filter_upwards [u,b] with t i j
  intro _ x _ v _ y
  rw [add_mul]
  exact (dist_triangle _ _ _).trans (add_le_add (i _ x _ v _ y) j)

#print axioms successive
#print axioms local_limit

end YMCS.Marked.Corner
