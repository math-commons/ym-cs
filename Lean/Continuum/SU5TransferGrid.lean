import SU5TransferCell
/-! Round an even replication count for widths that can grow with the cutoff. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.Unpaired
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Torus.Vacuum.Slice.Continuation.Combined.Axial
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q : ι → Mesh 1}


def narrow (L : Period) (r : Mesh 1 → ℕ) : Prop :=
  Tendsto (fun o : Mesh 1 => o.a^2 * ((r o:ℝ)+1)^3) (approach thermalNode L) (𝓝 0)

variable {r : Mesh 1 → ℕ} {δ : ℝ}

lemma narrow.length (w : narrow L r) :
    Tendsto (fun o : Mesh 1 => o.a * ((r o:ℝ)+1)) (approach thermalNode L) (𝓝 0) := by
  unfold narrow at w
  have t := w.sqrt
  rw [Real.sqrt_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t ?_ ?_
  · intro o
    have := o.pos
    dsimp only
    positivity
  intro o
  dsimp only
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact pow_le_pow_right₀ (by simp) (by decide)

def copies (δ : ℝ) (r : Mesh 1 → ℕ) (o : Mesh 1) :=
  ⌊δ / (o.a * ((r o:ℝ)+1))⌋₊ + 1

lemma copies_pos (δ : ℝ) (r : Mesh 1 → ℕ) (o : Mesh 1) : 0 < copies δ r o := Nat.succ_pos _

lemma copies_length (w : narrow L r) (p : 0 < δ) :
    Tendsto (fun o : Mesh 1 => o.a * ((r o:ℝ)+1) * (copies δ r o:ℝ))
      (approach thermalNode L) (𝓝 δ) := by
  have h := w.length.const_add δ
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h ?_ ?_
  · intro o
    have g := o.pos
    have e : 0 < o.a * ((r o:ℝ)+1) := by positivity
    dsimp only
    rw [mul_comm,← div_le_iff₀ e,copies,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  intro o
  have g := o.pos
  have e : 0 < o.a * ((r o:ℝ)+1) := by positivity
  dsimp only
  rw [copies,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
  exact add_le_add_left (by
    rw [mul_comm,← le_div_iff₀ e]
    exact Nat.floor_le (div_nonneg p.le e.le)) _

def movingArm (w : narrow L r) (p : 0 < δ) :
    Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L) :=
  ⟨fun o => span (r o) (copies δ r o),fun o => le_trans (by omega : 2 ≤ 2*(r o+1))
    (span_large _ (copies_pos δ r o)),2*δ,by positivity,by
    refine ((copies_length w p).const_mul 2).congr fun o => ?_
    simp only [id_eq,span,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
    ring⟩

lemma moving_reciprocal (w : narrow L r) (p : 0 < δ) :
    Tendsto (fun o : Mesh 1 => 1 / ((2*copies δ r o:ℕ):ℝ)) (approach thermalNode L) (𝓝 0) := by
  have t := w.length.div ((copies_length w p).const_mul 2) (by positivity)
  rw [zero_div] at t
  refine t.congr fun o => ?_
  have g := o.pos
  have h := copies_pos δ r o
  simp only [Pi.div_apply,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

lemma moving_fit (h : L ∈ sizes) (w : narrow L r) (p : 0 < δ) (d : ∀ j, 4*δ < L j) :
    ∀ᶠ o : Mesh 1 in approach thermalNode L, ∀ t : Axis,
      span (r o) (copies δ r o) ≤ (o.sides t).val := by
  refine eventually_all.mpr fun t => ?_
  have u : (movingArm w p).size < (physicalArm h t).size := by
    change 2*δ < L t
    linarith [d t]
  have q := (physicalArm h t).reaches.sub (movingArm w p).reaches
  filter_upwards [q.eventually (lt_mem_nhds (sub_pos.mpr u))] with o e
  have b := le_of_mul_le_mul_left (sub_pos.mp e).le o.pos
  change ((span (r o) (copies δ r o):ℕ):ℝ) ≤ (o.sides t).val at b
  exact_mod_cast b

end YMCS.Marked.Shell.Unpaired
end
