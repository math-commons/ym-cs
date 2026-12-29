import FlowLow
/-!
# Unbounded cumulative radial response is impossible above a persistent threshold
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}

open ThinDisk

def timescale : ℕ → ℕ
  | 0 => 0
  | m+1 => stretch (timescale m)

lemma scale_time (m : ℕ) : timescale m + 1 = 2^m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [timescale,pow_succ,← ih,stretch]; ring

lemma scale_top : Tendsto timescale atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_id
  intro m
  change m ≤ timescale m
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih => rw [timescale,stretch]; omega

def Diverges (d : ℕ → ℝ) : Prop :=
  ∀ M : ℕ, ∀ A : ℝ, ∃ L : ℕ, A < ∑ i ∈ range L, d (M+i)

lemma constant_diverges (a : 0 < δ) : Diverges (fun _ => δ) := by
  intro M A
  obtain ⟨n,h⟩ := exists_nat_gt (A/δ)
  exact ⟨n,by simpa only [sum_const,card_range,nsmul_eq_mul] using (div_lt_iff₀ a).mp h⟩

lemma loss_sum {d f : ℕ → ℝ} (M : ℕ) (h : ∀ i ≥ M, d i ≤ f i - f (i+1)) (L : ℕ) :
    (∑ i ∈ range L, d (M+i)) ≤ f M - f (M+L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ,← Nat.add_assoc]
    linarith only [ih,h (M+L) (Nat.le_add_right _ _)]

theorem cheap {d f : ℕ → ℝ} (a : Diverges d) (v : ∀ i, C ≤ f i) :
    ∃ᶠ i in atTop, f i - f (i+1) < d i := by
  by_contra h
  obtain ⟨M,b⟩ := eventually_atTop.1 (not_frequently.mp h)
  obtain ⟨L,w⟩ := a M (f M-C)
  exact w.not_ge ((loss_sum M (fun i u => le_of_not_gt (b i u)) L).trans (sub_le_sub_left (v _) _))

theorem endpoint_difference (p : Candidate 1 l P) (n m : ℕ) :
    Tendsto (fun j => endpoint l n m (j+1) - endpoint l n (stretch m) j) atTop
      (𝓝 (target P n m - target P n (stretch m))) :=
  ((endpoint_limit p n m).comp (tendsto_add_atTop_nat 1)).sub (endpoint_limit p n (stretch m))

#print axioms scale_time
#print axioms scale_top
#print axioms constant_diverges
#print axioms cheap
#print axioms endpoint_difference

end YMCS.Marked.FiniteLevel.Flow
