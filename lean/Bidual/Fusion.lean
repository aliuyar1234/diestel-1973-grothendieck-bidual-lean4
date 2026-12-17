module

public import Bidual.Masks

@[expose] public section

/-! A nested choice argument for constructing a single set of coordinates. -/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel

open Set

lemma iterate_steps {α : Type} {p : ℕ → α → Prop} {r : ℕ → α → α → Prop}
    (init : ∃ x, p 0 x) (step : ∀ n x, p n x → ∃ y, p (n+1) y ∧ r n x y) :
    ∃ a : ℕ → α, (∀ n, p n (a n)) ∧ ∀ n, r n (a n) (a (n+1)) := by
  obtain ⟨x,hx⟩ := init
  have aux (n : ℕ) (u : {x // p n x}) : ∃ v : {x // p (n+1) x}, r n u v := by
    obtain ⟨y,hy,hr⟩ := step n _ u.property
    exact ⟨⟨y,hy⟩,hr⟩
  choose nextStep ht using aux
  let a := fun n => Nat.rec (motive := fun m => {x // p m x}) ⟨x,hx⟩ nextStep n
  exact ⟨fun n => (a n).1,fun n => (a n).2,fun n => ht n (a n)⟩

lemma fuse_sets (P : ℕ → Set ℕ → Prop)
    (step : ∀ (n : ℕ) (s t : Set ℕ), t.Infinite → Disjoint s t →
      ∃ s' t' : Set ℕ, t'.Infinite ∧ Disjoint s' t' ∧ s ⊆ s' ∧ s' ∪ t' ⊆ s ∪ t ∧
        ∀ b : Set ℕ, s' ⊆ b → b ⊆ s' ∪ t' → P n b) :
    ∃ b : Set ℕ, ∀ n, P n b := by
  let p (_ : ℕ) (x : Set ℕ × Set ℕ) := x.2.Infinite ∧ Disjoint x.1 x.2
  let r (n : ℕ) (x y : Set ℕ × Set ℕ) := x.1 ⊆ y.1 ∧ y.1 ∪ y.2 ⊆ x.1 ∪ x.2 ∧
    ∀ b : Set ℕ, y.1 ⊆ b → b ⊆ y.1 ∪ y.2 → P n b
  obtain ⟨a,_,ha⟩ := iterate_steps (p := p) (r := r)
    ⟨(∅,univ),Set.infinite_univ,by simp⟩ (by
      intro n x hx
      obtain ⟨s,t,hi,hd,hs,ht,hb⟩ := step n x.1 x.2 hx.1 hx.2
      exact ⟨(s,t),⟨hi,hd⟩,hs,ht,hb⟩)
  have hlo : Monotone (fun n => (a n).1) := monotone_nat_of_le_succ (fun n => (ha n).1)
  have hhi : Antitone (fun n => (a n).1 ∪ (a n).2) :=
    antitone_nat_of_succ_le (fun n => (ha n).2.1)
  refine ⟨⋃ n, (a n).1, fun n => (ha n).2.2 _ (subset_iUnion (fun m => (a m).1) (n+1)) ?_⟩
  refine iUnion_subset fun m => ?_
  rcases le_total m (n+1) with hm | hm
  · exact (hlo hm).trans subset_union_left
  · exact subset_union_left.trans (hhi hm)

namespace Row

def sites (E : ℕ → Set ℕ) (s : Set ℕ) := {k | ∃ i ∈ s, k ∈ E i}

lemma sites_mono {E : ℕ → Set ℕ} {a b : Set ℕ} (h : a ⊆ b) :
    sites E a ⊆ sites E b := by
  rintro k ⟨i,hi,hk⟩
  exact ⟨i,h hi,hk⟩

lemma sites_disjoint {E : ℕ → Set ℕ} (hd : Pairwise (fun i j => Disjoint (E i) (E j)))
    {s t : Set ℕ} (h : Disjoint s t) : Disjoint (sites E s) (sites E t) := by
  rw [Set.disjoint_left]
  rintro k ⟨i,hi,hki⟩ ⟨j,hj,hkj⟩
  by_cases hij : i = j
  · exact Set.disjoint_left.mp h hi (hij.symm ▸ hj)
  · exact Set.disjoint_left.mp (hd hij) hki hkj

lemma small_sites {E : ℕ → Set ℕ} (hd : Pairwise (fun i j => Disjoint (E i) (E j)))
    {μ : D Row} (hμ : Positive μ) {t : Set ℕ} (ht : t.Infinite)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ u ⊆ t, u.Infinite ∧ μ (mask (sites E u)) < δ := by
  let S := {r : ℝ | ∃ u ⊆ t, u.Infinite ∧ r = μ (mask (sites E u))}
  have hs : S.Nonempty := ⟨_,t,Subset.rfl,ht,rfl⟩
  have hb : BddBelow S := by
    refine ⟨0,?_⟩
    rintro _ ⟨_,_,_,rfl⟩
    exact mass_pos hμ _
  obtain ⟨_,⟨u,hu,hi,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt hs (lt_add_of_pos_right _ hδ)
  obtain ⟨a,b,ha,hb',hai,hbi,hab⟩ := split_infinite hi
  have ho : μ (mask (sites E a)) + μ (mask (sites E b)) ≤ μ (mask (sites E u)) := by
    rw [← map_add]
    refine hμ.mono fun k => ?_
    by_cases hka : k ∈ sites E a
    · have hkb := Set.disjoint_left.mp (sites_disjoint hd hab) hka
      simp [hka,hkb,sites_mono ha hka]
    · by_cases hkb : k ∈ sites E b
      · simp [hka,hkb,sites_mono hb' hkb]
      · simpa [hka,hkb] using mask_pos (sites E u) k
  have hl := csInf_le hb (show μ (mask (sites E b)) ∈ S from ⟨b,hb'.trans hu,hbi,rfl⟩)
  exact ⟨a,ha.trans hu,hai,by linarith⟩

end Row
end Diestel
