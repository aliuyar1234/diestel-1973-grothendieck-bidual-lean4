module

public import Bidual.Variation

@[expose] public section

/-! Localizing a bounded scalar sequence on subsets of its coordinate set. -/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel

namespace Row

open Set
open scoped Classical

def mask (s : Set ℕ) : Row :=
  make (fun k => if k ∈ s then 1 else 0) 1 fun k => by split <;> norm_num

@[simp] lemma mask_val (s : Set ℕ) (k : ℕ) :
    mask s k = if k ∈ s then 1 else 0 := rfl

lemma mask_pos (s : Set ℕ) (k : ℕ) : 0 ≤ mask s k := by
  rw [mask_val]
  split <;> norm_num

@[simp] lemma mask_empty : mask ∅ = 0 := by
  apply lp.ext
  funext k
  simp

lemma mass_pos {μ : D Row} (h : Positive μ) (s : Set ℕ) : 0 ≤ μ (mask s) :=
  h _ (mask_pos s)

lemma mass_union {μ : D Row} (h : Positive μ) (s t : Set ℕ) :
    μ (mask (s ∪ t)) ≤ μ (mask s) + μ (mask t) := by
  rw [← map_add]
  apply h.mono
  intro k
  by_cases hs : k ∈ s <;> by_cases ht : k ∈ t <;> simp [hs,ht]

lemma mass_mono {μ : D Row} (h : Positive μ) {s t : Set ℕ} (hst : s ⊆ t) :
    μ (mask s) ≤ μ (mask t) := by
  apply h.mono
  intro k
  by_cases hk : k ∈ s
  · simp [hk,hst hk]
  · simpa [hk] using mask_pos t k

def cut (s : Set ℕ) (x : Row) : Row := mask s * x

lemma cut_in {s : Set ℕ} {k : ℕ} (hk : k ∈ s) (x : Row) : cut s x k = x k := by
  simp [cut,hk]

lemma cut_out {s : Set ℕ} {k : ℕ} (hk : k ∉ s) (x : Row) : cut s x k = 0 := by
  simp [cut,hk]

lemma norm_cut (s : Set ℕ) (x : Row) : ‖cut s x‖ ≤ ‖x‖ := by
  refine bound fun k => ?_
  by_cases hk : k ∈ s
  · rw [cut_in hk]
    exact coord x k
  · rw [cut_out hk,abs_zero]
    exact norm_nonneg _

lemma limited {f μ : D Row} (h : Dominates f μ) (s : Set ℕ) (x : Row) {M : ℝ}
    (hx : ‖x‖ ≤ M) (ho : ∀ k ∉ s, x k = 0) :
    |f x| ≤ M * μ (mask s) := by
  rw [← smul_eq_mul, ← map_smul]
  apply h
  intro k
  by_cases hk : k ∈ s
  · simpa [hk] using (coord x k).trans hx
  · simp [hk,ho k hk]

lemma cut_estimate {f μ : D Row} (h : Dominates f μ) (s : Set ℕ) (x : Row)
    {M : ℝ} (hx : ‖x‖ ≤ M) :
    |f (cut s x)| ≤ M * μ (mask s) :=
  limited h s _ ((norm_cut _ _).trans hx) fun _ hk => cut_out hk x

lemma split_infinite {s : Set ℕ} (hs : s.Infinite) :
    ∃ a b : Set ℕ, a ⊆ s ∧ b ⊆ s ∧ a.Infinite ∧ b.Infinite ∧ Disjoint a b := by
  let e := hs.natEmbedding s
  let g : ℕ → ℕ := fun i => (e i).val
  have inj : Function.Injective g := fun _ _ h => e.injective (Subtype.ext h)
  refine ⟨range (fun i => g (2*i)), range (fun i => g (2*i+1)), ?_, ?_,
    infinite_range_of_injective ?_, infinite_range_of_injective ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (e _).property
  · rintro _ ⟨i,rfl⟩
    exact (e _).property
  · intro i j h
    have := inj h
    omega
  · intro i j h
    have := inj h
    omega
  · rw [Set.disjoint_left]
    rintro _ ⟨i,rfl⟩ ⟨j,h⟩
    have := inj h
    omega

end Row
end Diestel
