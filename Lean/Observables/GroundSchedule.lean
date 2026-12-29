import GroundJoint

/-!
# Two common-period traces for any diverging physical time schedule
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}

variable {Q : Period → ℝ} {r m j : ℕ} {q : Mesh 1}
variable {U : Spectrum (Stress.rect (relative P 1))} {W : Spectrum (Stress.rect Q)}
open Stencil
open MeasureTheory Torus.Rigid Cyclic
open Stress (leafLog bareList bare_valid)
variable {β : ℝ} {D : ℕ → ℝ} {N : Shape}
variable {ι : Type*} {H : Filter ι} {M : ι → Mesh 1} {time : ι → ℕ}

def Diverges (R : ℝ) (T : Mesh 1 → ℕ) :=
  ∀ n, Tendsto (fun q : Mesh 1 => q.a*T q) (base 1 (length R n)) atTop

def TwoSheets (k : ℤ) (R : ℝ) (T : Mesh 1 → ℕ) :=
  ∃ e : ℕ → ℝ, Summable e ∧ ∀ n,
    ∃ᶠ q in base 1 (length R n), comparison k q (T q) ≤ e n

def squaredTime (q : Mesh 1) := (q.sides 2).val ^ 2

theorem squared_diverges (u : 0 < R) : Diverges R squaredTime := by
  intro n
  let L := length R n
  have p : 0 < L := long u n
  have r : Tendsto (fun q : Mesh 1 => q.a) (base 1 L) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(Stress.mesh_axes (ObservationGrid.cell L L L)).1,
      .of_forall fun q => q.pos⟩
  have w := ((length_at L 2).pow 2).pos_mul_atTop (pow_pos p 2)
    (tendsto_inv_nhdsGT_zero.comp r)
  refine w.congr fun q => ?_
  change (q.a*(q.sides 2).val)^2*q.a⁻¹ = q.a*(↑((q.sides 2).val^2):ℝ)
  have b := q.pos
  push_cast
  field_simp

theorem schedule_iff (k : ℤ) (u : 0 < R) {T : Mesh 1 → ℕ} (t : Diverges R T) :
    TwoSheets k R T ↔ Replication k R := by
  obtain ⟨Q,b,f⟩ := Stress.actual k
  obtain ⟨W⟩ := spectra b.trace
  rw [ground_test f W u]
  have y (n : ℕ) : Tendsto (fun q => comparison k q (T q)) (base 1 (length R n))
      (𝓝 (variation W R n)) :=
    joint_limit f W u n (M:=id) (time:=T) tendsto_id (t n)
  constructor
  · rintro ⟨e,a,h⟩
    exact Summable.of_nonneg_of_le (variation_nn W u)
      (fun n => le_of_tendsto_of_frequently (y n) (h n)) a
  intro v
  refine ⟨_,v.add (inv_ratio_sum 1),fun n => ?_⟩
  haveI := base_live one_pos (long u n)
  have h := (y n).eventually
    (gt_mem_nhds (lt_add_of_pos_right (variation W R n) (one_div_pos.mpr (ratio_pos n))))
  exact (h.mono fun _ b => le_of_lt b).frequently

theorem TwoSheets.clovers {T : Mesh 1 → ℕ} (h : TwoSheets l R T)
    (u : 0 < R) (t : Diverges R T) : ∃ d α, Ranked l d α :=
  ((schedule_iff l u t).mp h).clovers u

#print axioms squared_diverges
#print axioms schedule_iff
#print axioms TwoSheets.clovers

end YMCS.Five.Exterior.Slab.AlongTime
