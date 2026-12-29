import TightDecay

/-!
# The eight-copy bound is uniform in every subsequent doubling
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong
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


structure Stable (l : ℕ) (E : ℕ → ℝ) (n : ℕ) : Prop where
  pos : 0 < n
  stages : ∀ m ≥ n, 0 ≤ E m ∧ E (2*m) ≤ E m/2 ∧ Edge l (2*m) (E m)

lemma Stable.next (h : Stable l E n) : Stable l E (2*n) :=
  ⟨by have := h.pos;omega,fun _ v => h.stages _ (by omega)⟩

lemma Stable.bound (h : Stable l E n) (g : Room P (2*n)) (p : 0 ≤ H)
    (b : Full l P (2*n) (2*n) (2*n) H) (k : ℕ) :
    let d := 2*(2^k*n)
    Full l P d d d (exp (6*E n)*H) := by
  induction k generalizing n H with
  | zero =>
    simp only [pow_zero,one_mul]
    have y := (h.stages n le_rfl).1
    have a : H ≤ exp (6*E n) * H := le_mul_of_one_le_left p (one_le_exp (by positivity))
    exact b.mono fun _ z => z.trans (pow_le_pow_left₀ p a _)
  | succ k ih =>
    obtain ⟨y,e,t⟩ := h.stages n le_rfl
    have w := ih h.next (g.mono (by omega)) (mul_nonneg (pow_nonneg
      (add_nonneg zero_le_one y) 3) p) (edge_step t g b)
    have j : exp (6*E (2*n)) * ((1+E n)^3*H) ≤ exp (6*E n)*H := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ p
      have c : 1+E n ≤ exp (E n) := by rw [add_comm];exact add_one_le_exp _
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) c 3)
        (exp_pos _).le).trans
      rw [← exp_nat_mul,← exp_add]
      apply exp_le_exp.mpr
      norm_num
      linarith
    rw [show 2^(k+1)*n=2^k*(2*n) by ring]
    exact w.mono fun _ z => z.trans (pow_le_pow_left₀ (by positivity) j _)

theorem stable (s : Scalar l r) :
    ∃ E, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ n in atTop, Stable l E n := by
  obtain ⟨J,_,k⟩ := affordable s
  obtain ⟨Z,z,d,μ,f,o,_,v,a⟩ := s
  have b : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n;omega) tendsto_id
  obtain ⟨m,g⟩ := eventually_atTop.mp ((cheap_edge f o v a k).and
    (((decay_factor v).comp b).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))))
  refine ⟨_,(shrinks v J d).comp b,?_⟩
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop m] with n i y
  refine ⟨i,fun j u => ⟨excess_nn ..,?_,(g j (y.trans u)).1⟩⟩
  simp only [Function.comp_apply]
  rw [halving,show excess J μ d (2*j)/2 = excess J μ d (2*j)*(1/2) by ring]
  exact mul_le_mul_of_nonneg_left (g j (y.trans u)).2.le (excess_nn ..)

#print axioms Stable.next
#print axioms Stable.bound
#print axioms stable

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong
