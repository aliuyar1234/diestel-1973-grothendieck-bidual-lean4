module

public import Bidual.Negative

@[expose] public section

/-!
The column limits give a contraction onto the usual space of absolutely
summable real sequences. The lifted rows give an isometric right inverse.
-/
noncomputable section
open scoped ENNReal
namespace Diestel
namespace Grid

abbrev SeqOne := lp (fun _ : ℕ => ℝ) 1

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (p : ℕ → D E) (h : ∀ (z : E) (s : Finset ℕ), (∑ i ∈ s, |p i z|) ≤ ‖z‖)

def asSeq (z : E) : SeqOne :=
  ⟨fun i => p i z, by
    apply (memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)).mpr
    simpa only [Real.norm_eq_abs, ENNReal.toReal_one, Real.rpow_one] using
      summable_of_sum_le (fun i => abs_nonneg (p i z)) (h z)⟩

lemma asSeq_le (z : E) : ‖asSeq p h z‖ ≤ ‖z‖ := by
  apply lp.norm_le_of_forall_sum_le (by simp) (norm_nonneg _)
  intro s
  simpa only [asSeq, Real.norm_eq_abs, ENNReal.toReal_one, Real.rpow_one] using h z s

def asSeqMap : E →L[ℝ] SeqOne :=
  LinearMap.mkContinuous
    { toFun := asSeq p h
      map_add' := fun x y => by
        apply lp.ext
        funext i
        exact map_add (p i) x y
      map_smul' := fun c x => by
        apply lp.ext
        funext i
        exact map_smul (p i) c x }
    1 fun x => (one_mul ‖x‖).symm ▸ asSeq_le p h x

end

def readRows : D (D Grid) →L[ℝ] SeqOne := asSeqMap signal signal_bound

lemma toSeq_le (z : D (D Grid)) : ‖readRows z‖ ≤ ‖z‖ := asSeq_le signal signal_bound z

lemma readRows_val (z : D (D Grid)) (i : ℕ) : readRows z i = signal i z := rfl

lemma readRows_le : ‖readRows‖ ≤ 1 := by
  refine readRows.opNorm_le_bound zero_le_one fun z => ?_
  rw [one_mul]
  exact toSeq_le z

lemma seq_summable (x : SeqOne) : Summable (fun i => ‖x i‖) := by
  simpa only [ENNReal.toReal_one, Real.rpow_one] using
    (lp.memℓp x).summable (by simp)

lemma lifted_term_le (x : SeqOne) (i : ℕ) : ‖x i • liftRow i‖ ≤ ‖x i‖ := by
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (lift_le _)

lemma lifted_summable (x : SeqOne) : Summable (fun i => x i • liftRow i) :=
  .of_norm_bounded (seq_summable x) (lifted_term_le x)

def embedSeq : SeqOne →ₗ[ℝ] D (D Grid) where
  toFun x := ∑' i, x i • liftRow i
  map_add' x y := by
    simp only [lp.coeFn_add,Pi.add_apply,add_smul]
    exact (lifted_summable x).tsum_add (lifted_summable y)
  map_smul' c x := by
    simp only [lp.coeFn_smul,Pi.smul_apply,smul_assoc,RingHom.id_apply]
    exact (lifted_summable x).tsum_const_smul c

lemma embedSeq_le (x : SeqOne) : ‖embedSeq x‖ ≤ ‖x‖ := by
  have ht := Summable.of_nonneg_of_le (fun i => norm_nonneg _) (lifted_term_le x) (seq_summable x)
  exact (norm_tsum_le_tsum_norm ht).trans ((ht.tsum_le_tsum (lifted_term_le x)
    (seq_summable x)).trans_eq (by
      rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ℝ≥0∞).toReal) x]
      simp))

lemma read_embed (x : SeqOne) : readRows (embedSeq x) = x := by
  apply lp.ext
  funext j
  rw [readRows_val]
  change signal j (∑' i, x i • liftRow i) = x j
  rw [(signal j).map_tsum (lifted_summable x)]
  simp [signal_lift]

def insertRows : SeqOne →ₗᵢ[ℝ] D (D Grid) where
  toLinearMap := embedSeq
  norm_map' x := le_antisymm (embedSeq_le x) (by
    calc
      ‖x‖ = ‖readRows (embedSeq x)‖ := by rw [read_embed]
      _ ≤ ‖embedSeq x‖ := toSeq_le _)

lemma first_basis_vector : ∃ x : SeqOne, ‖x‖ = 1 := by
  refine ⟨lp.single (E := fun _ : ℕ => ℝ) 1 0 1, ?_⟩
  rw [lp.norm_single zero_lt_one, norm_one]

lemma read_insert (x : SeqOne) : readRows (insertRows x) = x := read_embed x

lemma readRows_norm : ‖readRows‖ = 1 := by
  obtain ⟨x,hx⟩ := first_basis_vector
  have h := readRows.le_opNorm (insertRows x)
  rw [read_insert,insertRows.norm_map,hx,mul_one] at h
  exact le_antisymm readRows_le h

def projOne : D (D Grid) →L[ℝ] D (D Grid) :=
  insertRows.toContinuousLinearMap.comp readRows

lemma projOne_val (z : D (D Grid)) : projOne z = insertRows (readRows z) := rfl

lemma projOne_fix (x : SeqOne) : projOne (insertRows x) = insertRows x := by
  rw [projOne_val,read_insert]

lemma projOne_idem (z : D (D Grid)) : projOne (projOne z) = projOne z :=
  projOne_fix (readRows z)

lemma projOne_norm : ‖projOne‖ = 1 := by
  obtain ⟨x,hx⟩ := first_basis_vector
  have h := projOne.le_opNorm (insertRows x)
  rw [projOne_fix,insertRows.norm_map,hx,mul_one] at h
  refine le_antisymm (projOne.opNorm_le_bound zero_le_one fun z => ?_) h
  rw [projOne_val,insertRows.norm_map,one_mul]
  exact toSeq_le _

theorem l1_retract :
    ∃ (I : SeqOne →ₗᵢ[ℝ] D (D Grid)) (R : D (D Grid) →L[ℝ] SeqOne),
      ‖R‖ = 1 ∧ ∀ x, R (I x) = x :=
  ⟨insertRows, readRows, readRows_norm, read_insert⟩

end Grid
end Diestel
