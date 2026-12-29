import LocalSequence

/-!
# Full thermodynamic limit along every bounded-aspect integer exhaustion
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

variable {ξ : ℂ} {ι : Type*} {φ : Filter ι} {a₀ b₀ t₀ : ι → ℕ}

def Comparable (φ : Filter ι) (a b t : ι → ℕ) :=
  ∃ K : ℕ, 1 ≤ K ∧ ∀ n : ℕ, ∀ᶠ i in φ, ∃ j, n ≤ j ∧
    a i ∈ Set.Icc j (K*j) ∧ b i ∈ Set.Icc j (K*j) ∧ t i ∈ Set.Icc j (K*j)

lemma half_rate (p : 0 < μ) (a : 2 ≤ t) : rate μ ^ (t/2) ≤ rate (μ/3) ^ t := by
  have w : (t:ℝ) ≤ 3*((t/2:ℕ):ℝ) := by exact_mod_cast (by omega : t ≤ 3*(t/2))
  rw [rate,rate,← exp_nat_mul,← exp_nat_mul,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left w p.le]

lemma Tends.ordinary (h : Tends β l f μ ξ) (p : 0 < μ) (a : 1 ≤ K₀) :
    ∃ D > (0:ℝ), ∀ᶠ t in atTop, ∀ x ∈ Set.Icc t (K₀*t), ∀ y ∈ Set.Icc t (K₀*t),
      ∀ s ∈ Set.Icc t (K₀*t), dist (atBox β l f x y s) ξ ≤ D * rate (μ/3) ^ t := by
  obtain ⟨D,d,y⟩ := h (3*K₀) (by omega)
  obtain ⟨N,v⟩ := eventually_atTop.mp y
  refine ⟨D,d,?_⟩
  filter_upwards [eventually_ge_atTop (2*N+2)] with t e
  have b := v (t/2) (by omega)
  have z : Set.Icc t (K₀*t) ⊆ Set.Icc (2*(t/2)) (3*K₀*(t/2)) := by
    rw [mul_comm 3 K₀,mul_assoc]
    exact Set.Icc_subset_Icc (by omega) (Nat.mul_le_mul_left _ (by omega))
  intro _ i _ j _ k
  exact (b _ (z i) _ (z j) _ (z k)).trans (mul_le_mul_of_nonneg_left (half_rate p (by omega)) d.le)

theorem Tends.converges (h : Tends β l f μ ξ) (p : 0 < μ) (a : Comparable φ a₀ b₀ t₀) :
    Tendsto (fun i => atBox β l f (a₀ i) (b₀ i) (t₀ i)) φ (𝓝 ξ) := by
  obtain ⟨K,k,b⟩ := a
  obtain ⟨D,_,y⟩ := h.ordinary p k
  have v := rate_range (by positivity : 0 < μ/3)
  have z := (tendsto_pow_atTop_nhds_zero_of_lt_one v.1.le v.2).const_mul D
  rw [mul_zero] at z
  apply Metric.tendsto_nhds.mpr
  intro ε d
  obtain ⟨N,q⟩ := eventually_atTop.mp (y.and (z.eventually (gt_mem_nhds d)))
  filter_upwards [b N] with i l
  obtain ⟨j,o,r,s,t⟩ := l
  exact ((q j o).1 _ r _ s _ t).trans_lt (q j o).2

lemma cubes : Comparable atTop id id id := by
  refine ⟨1,le_rfl,fun n => ?_⟩
  filter_upwards [eventually_ge_atTop n] with i u
  exact ⟨i,u,by simp⟩

#print axioms half_rate
#print axioms Tends.ordinary
#print axioms Tends.converges
#print axioms cubes

end YMCS.Marked.Corner
