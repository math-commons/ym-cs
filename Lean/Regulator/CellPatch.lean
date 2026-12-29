import CellChain
import CellHaar
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

namespace Strip
open WilsonSlice TimeCycle
variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G]
  [Group G] [MeasurableSpace G] {ν : Measure G} {m n : ℕ}
  (W : Open X G J ν)


variable [Group X]

abbrev Patch (X G : Type) (n : ℕ) := (Fin (n+1) → X) × (Fin n → G)
abbrev Orbit (X G : Type) (n : ℕ) := (Fin (n+1) → X) × (Fin (n+1) → G)

def read {H : Type} [One H] {m : ℕ} (a : Fin m → H) (i : ℕ) :=
  if p : i < m then a ⟨i,p⟩ else 1

lemma read_eq {H : Type} [One H] {m : ℕ} (a : Fin m → H) (i : ℕ) (p : i < m) :
    read a i = a ⟨i,p⟩ := dif_pos p

lemma read_cont {H : Type} [TopologicalSpace H] [One H] (m i : ℕ) :
    Continuous (fun a : Fin m → H => read a i) := by
  unfold read
  split
  · exact continuous_apply _
  exact continuous_const

def crop (n : ℕ) (a : Patch X G m) (s : ℕ) : Patch X G n :=
  (fun i => read a.1 (s+i.val),fun i => read a.2 (s+i.val))

def core (a : Patch X G n) := chain W (read a.1) (read a.2) n
def fst (a : Patch X G n) := a.1 0
def lst (a : Patch X G n) := a.1 (Fin.last n)

lemma crop_core (a : Patch X G m) (s n : ℕ) :
    core W (crop n a s) = chain W (fun i => read a.1 (s+i)) (fun i => read a.2 (s+i)) n := by
  apply eq_chain
  · intro i p
    rw [read_eq _ i (by omega)]
    rfl
  · intro i p
    rw [read_eq _ i p]
    rfl

lemma core_cont : Continuous (core W (n := n)) := by
  suffices ∀ m, Continuous (fun a : Patch X G n => chain W (read a.1) (read a.2) m) from this n
  intro m
  have x (i : ℕ) : Continuous (fun a : Patch X G n => read a.1 i) :=
    (read_cont _ i).comp continuous_fst
  have v (i : ℕ) : Continuous (fun a : Patch X G n => read a.2 i) :=
    (read_cont _ i).comp continuous_snd
  induction m with
  | zero => exact W.m.comp (x 0)
  | succ m ih =>
    simp only [chain]
    exact ((W.m.comp (x _)).matrix_mul
      (W.p.comp ((x _).prodMk ((x _).prodMk (v _))))).matrix_mul ih

end Strip

end Bridge

end
end YMCS.Torus
