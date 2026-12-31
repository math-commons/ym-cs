import ParityCarryFamily
/-!
# Propagation of the signed clover pair through all scales
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ} {N M : Shape}

open Cluster

theorem choose_odd_rule (ht : 0 < τ) :
    ∃ (l : ℕ+) (S : LadderScheme l τ 1) (r : Rule S.setup),
      Odd l.val ∧ 32 ≤ l.val ∧ r.c = decay S/6 ∧ r.B * Bare.factor S.setup ≤ r.D ∧
      SourceLadders S.setup S.rate S.bound S.volume S.slope S.rate₀ := by
  obtain ⟨T,h⟩ := YMCS.Signal.actual_fourth ht
  obtain ⟨n,hn⟩ := exists_nat_gt T
  let l : ℕ+ := ⟨2*(n+16)+1,by omega⟩
  have odd : Odd l.val := ⟨n+16,rfl⟩
  have hl : 32 ≤ l.val := by change 32 ≤ 2*(n+16)+1; omega
  have t : T < l.val := hn.trans_le (by exact_mod_cast (show n ≤ 2*(n+16)+1 by omega))
  obtain ⟨S,_,⟨B,a,b,f,u⟩,pp⟩ := h l odd hl t 1 (fun _ _ => True)
    ⟨1,zero_lt_one,fun _ _ _ => ⟨1,zero_lt_one,fun _ _ _ => trivial⟩⟩
  exact ⟨l,S,⟨B,a,decay S/6,B*Bare.factor S.setup,b,f,
    div_pos (decay_pos S hl) (by norm_num),
    mul_pos (zero_lt_one.trans_le b) (Bare.factor_pos _),by omega,u⟩,odd,hl,rfl,le_rfl,pp⟩

theorem choose_rule (ht : 0 < τ) :
    ∃ (l : ℕ+) (S : LadderScheme l τ 1) (r : Rule S.setup),
      32 ≤ l.val ∧ r.c = decay S/6 ∧ r.B * Bare.factor S.setup ≤ r.D ∧
      SourceLadders S.setup S.rate S.bound S.volume S.slope S.rate₀ := by
  obtain ⟨l,S,r,_,h⟩ := choose_odd_rule ht
  exact ⟨l,S,r,h⟩

theorem full_odd_histories (ht : 0 < τ) (hg : 0 < g) :
    ∃ (l : ℕ+) (S : LadderScheme l τ 1) (r : Rule S.setup), Odd l.val ∧ 32 ≤ l.val ∧ ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L,
      ∀ᶠ v : ℕ+ in atTop, ∃ P : Controls, fullFamily S r hL g v P := by
  obtain ⟨l,S,r,o,hl,d,p,q⟩ := choose_odd_rule ht
  refine ⟨l,S,r,o,hl,?_⟩
  have x : Tendsto (fun L : ℝ => L*g/4) (𝓝[>] 0) (𝓝 0) := by
    have u : Tendsto (fun L : ℝ => L) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (u.mul_const g).div_const 4
  have y : Tendsto (fun L : ℝ => (L*g/4)^3) (𝓝[>] 0) (𝓝 0) := by simpa using x.pow 3
  filter_upwards [x.eventually (ge_mem_nhds zero_lt_one),y.eventually
    (ge_mem_nhds S.valid)] with L s b hL
  exact complete S r hL hg hl d p q s b

theorem full_histories (ht : 0 < τ) (hg : 0 < g) :
    ∃ (l : ℕ+) (S : LadderScheme l τ 1) (r : Rule S.setup), 32 ≤ l.val ∧ ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L,
      ∀ᶠ v : ℕ+ in atTop, ∃ P : Controls, fullFamily S r hL g v P := by
  obtain ⟨l,S,r,_,h⟩ := full_odd_histories ht hg
  exact ⟨l,S,r,h⟩

theorem histories (ht : 0 < τ) (hg : 0 < g) :
    ∃ l : ℕ+, 32 ≤ l.val ∧ ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L,
      ∀ᶠ v : ℕ+ in atTop, ∃ P : Controls, family l g hL v P := by
  obtain ⟨l,S,r,b,h⟩ := full_histories ht hg
  refine ⟨l,b,?_⟩
  filter_upwards [h] with L t hL
  filter_upwards [t hL] with v a
  obtain ⟨P,f⟩ := a
  exact ⟨P,fullFamily.forget S r hL f⟩

theorem family.frequent {v : ℕ+} {P : Controls} {hL : 0 < L}
    (f : family l g hL v P) (hl : 2 ≤ l.val) :
    ∃ᶠ m in atTop, ∃ᶠ j in atTop, Nonempty (CloverRun m j hL P g) := by
  refine (short_separation hl v).frequently (Eventually.frequently ?_)
  filter_upwards with u
  refine (fine_mesh hl).frequently (Eventually.frequently ?_)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with w hw
  obtain ⟨h,_⟩ := f u w (by omega)
  exact ⟨h⟩

#print axioms choose_odd_rule
#print axioms choose_rule
#print axioms full_odd_histories
#print axioms full_histories
#print axioms histories
#print axioms family.frequent
end YMCS.Torus.ParityClover.Grid
end
