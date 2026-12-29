import TightPlane

/-!
# Passing to the plane uniformly over a shrinking family of marks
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

variable {c₀ : Span} {B : ℝ}

lemma increased (h : FreeSeed U l A c₀ D) (f : Replicas.Profile l Z₀)
    (o : 0 < n) (v : c₀.size < length n) (p : 1 < B) :
    ∀ᶠ i in U, Full l (A i) n n n (B/D i) := by
  have a := octet h f (d:=regular o) v
  have q := eventually_curry_iff.mp (a.eventually (gt_mem_nhds (one_lt_pow₀ p (by decide : 8 ≠ 0))))
  filter_upwards [h.ready,q] with i k g
  filter_upwards [g] with w e
  change free_reading l (A i) (regular o) (regular o) (regular o) (D i) univ w < B^8 at e
  rw [free_reading,card_univ,vertex_count] at e
  rw [div_pow,le_div_iff₀ (pow_pos k.2.2.1 8),mul_comm]
  exact e.le

theorem normalized (h : FreeSeed U l A c₀ D) (s : Scalar l r) (q : 1 < C) :
    ∀ᶠ i in U, (D i)^2 * ‖InfiniteBox.gram l (A i) (A i)‖ ≤ C := by
  obtain ⟨E,t,g⟩ := stable s
  obtain ⟨B,p,j⟩ := exists_between (show 1 < √C from (Real.lt_sqrt zero_le_one).mpr (by simpa using q))
  have k : B^2 < C := (Real.lt_sqrt (show 0 ≤ B by linarith)).mp j
  have u := (((t.const_mul 6).rexp).mul_const B).pow 2
  rw [mul_zero,exp_zero,one_mul] at u
  have b : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n;omega) tendsto_id
  obtain ⟨n,w,a,v⟩ := (g.and ((u.eventually (gt_mem_nhds k)).and
    (b.eventually (eventual_schedule c₀)))).exists
  have h₀ := s
  obtain ⟨_,_,_,_,f,_⟩ := h₀
  have o : 0 < 2*n := by have := w.pos;omega
  filter_upwards [h.ready,increased h f o v p] with i y d
  have e := w.plane s y.1 (y.2.1.scheduled o v.le)
    (div_nonneg (by linarith) y.2.2.1.le) d
  have z := y.2.2.1
  apply (mul_le_mul_of_nonneg_left e (sq_nonneg _)).trans
  apply le_trans _ a.le
  field_simp
  exact le_rfl

#print axioms increased
#print axioms normalized

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong
