import SquareEndpoint

/-!
# Removing a common multiplicity from the heat lists
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l : ℕ} {S : ℝ}
variable {d : ℕ}

/-- Each block of d consecutive weights is constant. Adjacent blocks may coincide. -/
def Repeated (X : ℕ → ℝ) (d : ℕ) :=
  ∀ i j : ℕ, j < d → X (i*d+j) = X (i*d)

def reduced (F : Box) (d : ℕ) : Box := fun t x y => F t x y - log d

def Copies (F : Box) (d : ℕ) :=
  ∀ x y, 0 < x → 0 < y → ∃ X, HeatList (fun t => F t x y) X ∧ Repeated X d

lemma Repeated.sum (h : Repeated X d) (n : ℕ) (t : ℝ) :
    ∑ i ∈ range (n*d), X i ^ t = (d:ℝ) * ∑ i ∈ range n, X (i*d) ^ t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ,mul_add]
    congr 1
    rw [sum_congr (s₂:=range d) (g:=fun _ => X (n*d) ^ t) rfl
      (fun j hj => by rw [h n j (mem_range.mp hj)])]
    simp

theorem Repeated.heat (h : Repeated X d) (p : 0 < d) (q : HeatList f X) :
    HeatList (fun t => f t - log d) (fun i => X (i*d)) := by
  refine ⟨fun _ => q.1 _,fun _ _ u => q.2.1 (Nat.mul_le_mul_right d u),fun t ht => ?_⟩
  have k : Tendsto (fun n => n*d) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n p) tendsto_id
  have v := ((q.2.2 t ht).tendsto_sum_nat.comp k).div_const (d:ℝ)
  have m : 0 < (d:ℝ) := by exact_mod_cast p
  rw [exp_sub,exp_log m]
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun i => rpow_nonneg (q.1 (i*d)) t) _).mpr
  exact v.congr fun n => by simp only [Function.comp_apply,h.sum,mul_div_cancel_left₀ _ m.ne']

theorem Copies.trace (u : Copies F d) (p : 0 < d) (a : Trace F) : Trace (reduced F d) := by
  refine ⟨fun i j k => congrArg (fun b => b-log d) (a.turn i j k),?_⟩
  intro x y i j
  obtain ⟨X,w,h⟩ := u x y i j
  exact ⟨_,h.heat p w⟩

lemma reduced_defect (F : Box) (p : 0 < d) (t : ℝ) :
    defect (reduced F d) t = 1 - d * (1 - defect F t) := by
  unfold defect loss miss reduced
  rw [sub_sub_cancel,show F (2*t) (2*t) (2*t) - log d - 2*(F t (2*t) (2*t)-log d) =
    log d + (F (2*t) (2*t) (2*t) - 2*F t (2*t) (2*t)) by ring,exp_add,
    exp_log (by exact_mod_cast p : 0 < (d:ℝ))]

#print axioms Repeated.sum
#print axioms Repeated.heat
#print axioms Copies.trace
#print axioms reduced_defect

end YMCS.Five.Exterior.Slab
