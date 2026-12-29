import LatticeSum

/-!
# All larger comparable boxes, allowing unbounded extension of the last period
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Discrete
open Padding
open Five.Exterior.Slab.AlongTime.Lattice (Ready Charge width height height_step width_height fits allowance allowance_pos budget budget_decay)
open Torus Torus.ShortTrace Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ hiding budget
open XJ.Match.Cross.Gram.Board
open XJ.Match hiding width
open LengthChange (Port rect count side mass)
open XJ.Match.Cross.Gram
open Shell.Unpaired hiding width
open Chart (dim)
open Stress (leafLog bareList bare_valid unitWeight)
variable {β ε α K H L R C η μ S : ℝ} {l : ℕ}
variable {n j m t s a b c u d r i : ℕ}
variable {T : Finset Vertex} {w : Mesh 1} {p : Fin m → Label}
variable {A : Fin m → Site (rect a b r r)} {D : Fin m → Site (rect a b r s)}
variable {ι : Type*} {φ : Filter ι} {G : ι → Mesh 1} {N M J : ι → ℕ}
variable {P : Pattern m} {Q E : Finset Vertex → Prop}

lemma scale_eq (r i : ℕ) : scale r i = 2^i*width r := width_height r i

lemma scale_mono (r : ℕ) : Monotone (scale r) := by
  intro i j h
  rw [scale_eq,scale_eq]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)

lemma scale_pos (r i : ℕ) : 0 < scale r i := by
  rw [scale_eq]
  unfold width LengthChange.side
  positivity

lemma bracket (h : scale r i ≤ n) : ∃ j ≥ i, scale r j ≤ n ∧ n < 2*scale r j := by
  have b : ∃ t, n < scale r t := by
    refine ⟨n,?_⟩
    rw [scale_eq]
    exact Nat.lt_two_pow_self.trans_le
      (Nat.le_mul_of_pos_right _ (by unfold width LengthChange.side;omega))
  have u := Nat.find_spec b
  have p : i < Nat.find b := by
    by_contra! q
    exact u.not_ge ((scale_mono r q).trans h)
  let j := Nat.find b - 1
  have e : j+1 = Nat.find b := by unfold j;omega
  refine ⟨j,by omega,le_of_not_gt (Nat.find_min b (show j < Nat.find b by omega)),?_⟩
  rwa [← scale_double,e]

def Outer (K : ℝ) (d a b c : ℕ) :=
  ∃ n : ℕ, d ≤ n ∧ n ≤ a ∧ n ≤ b ∧ n ≤ c ∧ (a:ℝ) ≤ K*n ∧ (b:ℝ) ≤ K*n

theorem StartBox.outer (h : StartBox w l P r H) (g : Cheap (2*K) i)
    (u : Outer K (scale r i) a b c) :
    dist (valueAt w l P a b c) (onCube w l P r i) ≤ 2*bill H (2*K) i := by
  obtain ⟨n,q,x,y,z,a₀,b₀⟩ := u
  obtain ⟨j,e,o,p⟩ := bracket q
  have v : K*n ≤ 2*K*(scale r j) := by
    rw [mul_comm 2 K,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast p.le) (by linarith [g.1])
  exact h.tail g e ⟨o.trans x,a₀.trans v⟩ ⟨o.trans y,b₀.trans v⟩ (o.trans z)

lemma late_bill (p : 1 ≤ H) (v : 0 < ε) (k : 1 ≤ K) :
    ∀ᶠ i in atTop, Cheap (2*K) i ∧ 2*bill H (2*K) i < ε := by
  have u := (bill_decay (zero_le_one.trans p) (2*K)).const_mul 2
  rw [mul_zero] at u
  exact (cheap_late (by linarith)).and (u.eventually (gt_mem_nhds v))

#print axioms scale_eq
#print axioms scale_mono
#print axioms scale_pos
#print axioms bracket
#print axioms StartBox.outer
#print axioms late_bill

end YMCS.Marked.InfiniteBox.Discrete
