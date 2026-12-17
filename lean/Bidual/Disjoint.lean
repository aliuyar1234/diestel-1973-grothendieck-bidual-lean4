module

public import Bidual.Fusion

@[expose] public section

/-! A weak-star null sequence on bounded sequences cannot stay large on
a uniformly bounded family of disjointly supported tests. -/
noncomputable section
open Filter Topology
open scoped ENNReal
namespace Diestel

namespace Row

open Set
open scoped Classical

lemma paste {E : ℕ → Set ℕ} (hd : Pairwise (fun i j => Disjoint (E i) (E j)))
    {y : ℕ → Row} {M : ℝ} (hy : ∀ i, ‖y i‖ ≤ M) :
    ∃ x : Row, ‖x‖ ≤ M ∧ ∀ i k, k ∈ E i → x k = y i k := by
  have hh (k : ℕ) : ∃ t : ℝ, |t| ≤ M ∧ ∀ i, k ∈ E i → t = y i k := by
    by_cases h : ∃ i, k ∈ E i
    · obtain ⟨i,hi⟩ := h
      refine ⟨_,(coord (y i) k).trans (hy i),fun j hj => ?_⟩
      by_cases he : i = j
      · rw [he]
      · exact (Set.disjoint_left.mp (hd he) hi hj).elim
    · exact ⟨0, by rw [abs_zero]; exact (norm_nonneg _).trans (hy 0),
        fun i hk => (h ⟨i,hk⟩).elim⟩
  choose v hv he using hh
  exact ⟨make v M hv, bound hv,fun i k => he k i⟩

lemma enlarging {E : ℕ → Set ℕ} (hd : Pairwise (fun i j => Disjoint (E i) (E j)))
    {x y : Row} {s : Set ℕ} {i : ℕ} (hi : i ∉ s)
    (hon : ∀ k ∈ E i, x k = y k) (hoff : ∀ k ∉ E i, y k = 0) :
    cut (sites E (insert i s)) x = cut (sites E s) x + y := by
  apply lp.ext
  funext k
  by_cases hk : k ∈ E i
  · have hn : k ∉ sites E s := by
      rintro ⟨j,hj,hkj⟩
      exact Set.disjoint_left.mp (hd (show i ≠ j from fun he => hi (he.symm ▸ hj))) hk hkj
    rw [add_val,cut_out hn,zero_add,cut_in (show k ∈ sites E (insert i s) from
      ⟨i,mem_insert i s,hk⟩)]
    exact hon k hk
  · have he : k ∈ sites E (insert i s) ↔ k ∈ sites E s := by
      constructor
      · rintro ⟨j,hj,hkj⟩
        rcases mem_insert_iff.mp hj with rfl | hj'
        · exact (hk hkj).elim
        · exact ⟨j,hj',hkj⟩
      · exact fun h => sites_mono (subset_insert i s) h
    simp [cut,he,hoff k hk]

lemma further {E : ℕ → Set ℕ} {s t b : Set ℕ}
    (hs : s ⊆ b) (hb : b ⊆ s ∪ t) (x : Row) (k : ℕ) (hk : k ∉ sites E t) :
    (cut (sites E b) x - cut (sites E s) x) k = 0 := by
  have he : k ∈ sites E b ↔ k ∈ sites E s := by
    constructor
    · rintro ⟨i,hi,hki⟩
      rcases hb hi with his | hit
      · exact ⟨i,his,hki⟩
      · exact (hk ⟨i,hit,hki⟩).elim
    · exact fun h => sites_mono hs h
  simp [cut,he]

theorem disjoint_tests {f : ℕ → D Row} (hf : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 0))
    {E : ℕ → Set ℕ} (hd : Pairwise (fun i j => Disjoint (E i) (E j)))
    {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ)
    {y : ℕ → Row} (hy : ∀ i, ‖y i‖ ≤ M) (ho : ∀ i k, k ∉ E i → y i k = 0)
    {l : ℕ → ℕ} (hl : ∀ i, i ≤ l i) (hbig : ∀ i, δ < |f (l i) (y i)|) : False := by
  obtain ⟨x,hx,hxy⟩ := paste hd hy
  let z (s : Set ℕ) := cut (sites E s) x
  have hz (s : Set ℕ) : ‖z s‖ ≤ M := (norm_cut _ _).trans hx
  let P (n : ℕ) (s : Set ℕ) := ∃ j ≥ n, δ / 2 < |f j (z s)|
  have step (n : ℕ) (s t : Set ℕ) (ht : t.Infinite) (hst : Disjoint s t) :
      ∃ s' t' : Set ℕ, t'.Infinite ∧ Disjoint s' t' ∧ s ⊆ s' ∧ s' ∪ t' ⊆ s ∪ t ∧
        ∀ b : Set ℕ, s' ⊆ b → b ⊆ s' ∪ t' → P n b := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      ((hf (z s)).abs.eventually_lt_const (show |(0:ℝ)| < δ/4 by rw [abs_zero]; positivity))
    obtain ⟨i,hi,hin⟩ := ht.exists_gt (max N n)
    have hne : i ∉ s := Set.disjoint_right.mp hst hi
    have hsmall := hN (l i) ((le_max_left ..).trans (hin.le.trans (hl i)))
    obtain ⟨μ,_,hμ⟩ := majorant (f (l i))
    obtain ⟨u,hu,hui,hcut⟩ := small_sites hd hμ.positive
      (ht.sdiff (finite_singleton i)) (show (0:ℝ) < δ / (8*M) by positivity)
    have hu' : u ⊆ t := fun k hk => (hu hk).1
    have hu'' : i ∉ u := fun h => (hu h).2 (mem_singleton i)
    refine ⟨insert i s,u,hui,?_,subset_insert i s,?_,?_⟩
    · rw [Set.disjoint_left]
      intro k hk hku
      rcases mem_insert_iff.mp hk with rfl | hks
      · exact hu'' hku
      · exact Set.disjoint_left.mp hst hks (hu' hku)
    · exact union_subset (insert_subset (Or.inr hi) subset_union_left) (hu'.trans subset_union_right)
    · intro b hsb hb
      refine ⟨l i,(le_max_right ..).trans (hin.le.trans (hl i)),?_⟩
      have hh := limited hμ (sites E u) (z b - z (insert i s))
        (show ‖z b - z (insert i s)‖ ≤ M+M from
          (norm_sub_le ..).trans (add_le_add (hz _) (hz _))) (further hsb hb x)
      have he : z (insert i s) = z s + y i := enlarging hd hne (hxy i) (ho i)
      rw [he,map_sub,map_add] at hh
      have hl' := (lt_div_iff₀ (by positivity : 0 < 8*M)).mp hcut
      have hm := abs_lt.mp hsmall
      have hb' := lt_abs.mp (hbig i)
      rw [lt_abs]
      rcases hb' with hp | hp
      · left; linarith [abs_le.mp hh]
      · right; linarith [abs_le.mp hh]
  obtain ⟨s,hs⟩ := fuse_sets P step
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((hf (z s)).abs.eventually_lt_const (show |(0:ℝ)| < δ/2 by rw [abs_zero]; positivity))
  obtain ⟨j,hj,h⟩ := hs N
  exact (hN j hj).not_ge h.le

end Row
end Diestel
