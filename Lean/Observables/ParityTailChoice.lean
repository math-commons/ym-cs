import ParityCarryTheorem
import ParityTailGrid
/-!
# A common choice of block for the signed comparison and curl decay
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

theorem choose_spatial_rule (ht : 0 < τ) (hg : 0 < g) :
    ∃ (l : ℕ+) (S : LadderScheme l τ 1) (r : Rule S.setup),
      Odd l.val ∧ 32 ≤ l.val ∧
      (∃ A c C : ℝ, 0 < A ∧ 0 < c ∧ 0 < C ∧ CurlBounds S ht g A c C) ∧ r.c = decay S/6 ∧ r.B * Bare.factor S.setup ≤ r.D ∧
      SourceLadders S.setup S.rate S.bound S.volume S.slope S.rate₀ := by
  obtain ⟨T,h⟩ := YMCS.Signal.actual_fourth ht
  obtain ⟨L,price⟩ := Transport.large_block ht
  obtain ⟨n,hn⟩ := exists_nat_gt (max T L)
  let l : ℕ+ := ⟨2*(n+16)+1,by omega⟩
  have odd : Odd l.val := ⟨n+16,rfl⟩
  have hl : 32 ≤ l.val := by change 32 ≤ 2*(n+16)+1; omega
  have big : max T L < l.val := hn.trans_le (by exact_mod_cast (show n ≤ 2*(n+16)+1 by omega))
  have t := (le_max_left T L).trans_lt big
  obtain ⟨q,C,hc,a₀⟩ := price l odd hl ((le_max_right T L).trans_lt big)
  obtain ⟨S,_,⟨B,a,b,f,u⟩,pp⟩ := h l odd hl t 1 (fun _ _ => True)
    ⟨1,zero_lt_one,fun _ _ _ => ⟨1,zero_lt_one,fun _ _ _ => trivial⟩⟩
  obtain ⟨A,c,hA,hc₁,all⟩ := curl_bounds S ht hg hc a₀
  exact ⟨l,S,⟨B,a,decay S/6,B*Bare.factor S.setup,b,f,
    div_pos (decay_pos S hl) (by norm_num),
    mul_pos (zero_lt_one.trans_le b) (Bare.factor_pos _),by omega,u⟩,odd,hl,
    ⟨A,c,C,hA,hc₁,hc,all⟩,rfl,le_rfl,pp⟩

theorem full_spatial_histories (ht : 0 < τ) (hg : 0 < g) :
    ∃ (l : ℕ+) (S : LadderScheme l τ 1) (r : Rule S.setup), Odd l.val ∧ 32 ≤ l.val ∧
      (∃ A c C : ℝ, 0 < A ∧ 0 < c ∧ 0 < C ∧ CurlBounds S ht g A c C) ∧ ∀ᶠ L : ℝ in 𝓝[>] 0, ∀ hL : 0 < L,
      ∀ᶠ v : ℕ+ in atTop, ∃ P : Controls, fullFamily S r hL g v P := by
  obtain ⟨l,S,r,o,hl,bound,d,p,q⟩ := choose_spatial_rule ht hg
  refine ⟨l,S,r,o,hl,bound,?_⟩
  have x : Tendsto (fun L : ℝ => L*g/4) (𝓝[>] 0) (𝓝 0) := by
    have u : Tendsto (fun L : ℝ => L) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (u.mul_const g).div_const 4
  have y : Tendsto (fun L : ℝ => (L*g/4)^3) (𝓝[>] 0) (𝓝 0) := by simpa using x.pow 3
  filter_upwards [x.eventually (ge_mem_nhds zero_lt_one),y.eventually
    (ge_mem_nhds S.valid)] with L s b hL
  exact complete S r hL hg hl d p q s b

#print axioms choose_spatial_rule
#print axioms full_spatial_histories
end YMCS.Torus.ParityClover.Grid
end
