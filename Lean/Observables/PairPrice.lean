import PairFee

/-!
# Summability of the reflected-pair errors at any finite thermal rank
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

variable {u v : ℝ}

open Free
variable {a b c d : ℕ}
open BoxControl (small quoted)
open LimitRank (Fast pref)
variable {z μ : ℝ} {E : ℕ → ℝ}


variable {q o : ℕ}

lemma price_bound (v : 0 < μ) (f : Replicas.Profile l Z₀) (o : 0 < d)
    (a : Fast (Stress.rect Z₀) z d (pref d) μ) (i : 1 ≤ J) (j : Pay l J) :
    ∀ᶠ n in atTop, Budget l n J (excess 1 μ d n) := by
  filter_upwards [j,eventually_gt_atTop 0,BoxControl.cheap a v o] with n u t y
  refine ⟨t,i,excess_nn ..,u,?_⟩
  intro x z a b g k
  have w := y x z (2*n) (4*n) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩
    ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by omega)
  have q := (BoxControl.price_limit f (by omega : 0 < x) (by omega : 0 < z)
    (by omega : 0 < 2*n) (by omega : 2*n ≤ 4*n)).abs
  have r : 0 < small d μ n := mul_pos (LimitRank.pref_pos _) (exp_pos _)
  have p : 16 * small d μ n < (excess 1 μ d n)^2 := by
    rw [excess,one_pow,one_mul,mul_pow,Real.sq_sqrt (by positivity)]
    linarith
  exact q.eventually (ge_mem_nhds (w.trans_lt p))

structure Chain (l : ℕ) (J : ℝ) (E : ℕ → ℝ) (n : ℕ) : Prop where
  stages : ∀ k ≥ n, Budget l k J (E k) ∧ J^6 * E (2*k) ≤ E k/2

lemma Chain.next (a : Chain l J E n) : Chain l J E (2*n) :=
  ⟨fun _ b => a.stages _ (by omega)⟩

theorem chains (s : Scalar l r) :
    ∃ J E, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ n in atTop, Chain l J E n := by
  obtain ⟨J,i,t⟩ := pay s
  obtain ⟨Z,z,d,μ,f,o,_,v,a⟩ := s
  have g := (decay_factor v).const_mul (J^6)
  rw [mul_zero] at g
  obtain ⟨b,h⟩ := eventually_atTop.mp
    ((price_bound v f o a i t).and (g.eventually (gt_mem_nhds
      (by norm_num : (0:ℝ) < 1/2))))
  refine ⟨J,_,shrinks v 1 d,?_⟩
  filter_upwards [eventually_ge_atTop b] with n y
  refine ⟨fun k z => ⟨(h k (y.trans z)).1,?_⟩⟩
  rw [halving,mul_left_comm,show excess 1 μ d k / 2 = excess 1 μ d k * (1/2) by ring]
  exact mul_le_mul_of_nonneg_left (h k (y.trans z)).2.le (excess_nn ..)

#print axioms price_bound
#print axioms Chain.next
#print axioms chains

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
