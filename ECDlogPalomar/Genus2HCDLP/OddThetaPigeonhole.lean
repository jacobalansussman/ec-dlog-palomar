module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Odd Theta Pigeonhole & Genus-2 Ray-Probe Hyperplane Separation

Formalizes the deterministic genus-2 ray-probe hyperplane separation using the 6 odd theta
characteristics:
- **Theorem G2a (`six_odd_theta_pigeonhole`)**: For any odd prime `r ≥ 3` and 6 pairwise-disjoint
  subsets `B : Fin 6 → Finset (ZMod r)ˣ`, there exists `a : Fin 6` with `4 * (B a).card < r - 1`
  (and for `r = 5`, `∃ a : Fin 6, B a = ∅`).
- **Theorem G2b (`genus2_ray_probe_separates_hyperplanes`)**: For any prime `r ≥ 5`, the
  deterministic ray probe across all 6 odd theta characteristics separates `∃ i, m_i ⬝ᵥ z = 0`
  from `∀ i, m_i ⬝ᵥ z ≠ 0` on `(Fin 4 → ZMod r)`.
-/

namespace Genus2HCDLP

/-- Cardinality of `(ZMod r)ˣ` is `r - 1` for prime `r`. -/
lemma card_zmod_units_prime {r : ℕ} [Fact r.Prime] :
    Fintype.card (ZMod r)ˣ = r - 1 := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : r.Prime)]

/-- **Theorem G2a (`six_odd_theta_pigeonhole`)**:
    For any odd prime `r ≥ 3` and 6 pairwise-disjoint subsets `B : Fin 6 → Finset (ZMod r)ˣ`,
    there exists a characteristic `a : Fin 6` with `4 * (B a).card < r - 1` (in fact
    `6 * (B a).card ≤ r - 1`). -/
theorem six_odd_theta_pigeonhole {r : ℕ} [Fact r.Prime] (hr3 : 3 ≤ r)
    (B : Fin 6 → Finset (ZMod r)ˣ) (hdisj : Pairwise (fun a b => Disjoint (B a) (B b))) :
    ∃ a : Fin 6, 4 * (B a).card < r - 1 := by
  have hsum_le : ∑ a : Fin 6, (B a).card ≤ r - 1 := by
    calc ∑ a : Fin 6, (B a).card
        = (Finset.univ.biUnion B).card :=
          (Finset.card_biUnion fun a _ b _ hab => hdisj hab).symm
      _ ≤ Finset.univ.card := Finset.card_le_univ _
      _ = r - 1 := card_zmod_units_prime
  by_contra h
  push Not at h
  have h6 : 6 * (r - 1) ≤ ∑ a : Fin 6, 4 * (B a).card := by
    calc 6 * (r - 1) = ∑ _a : Fin 6, (r - 1) := by simp
      _ ≤ ∑ a : Fin 6, 4 * (B a).card := Finset.sum_le_sum fun a _ => h a
  rw [← Finset.mul_sum] at h6
  omega

/-- Stronger pigeonhole bound: `∃ a : Fin 6, 6 * (B a).card ≤ r - 1`. -/
theorem six_odd_theta_pigeonhole_sixth {r : ℕ} [Fact r.Prime]
    (B : Fin 6 → Finset (ZMod r)ˣ) (hdisj : Pairwise (fun a b => Disjoint (B a) (B b))) :
    ∃ a : Fin 6, 6 * (B a).card ≤ r - 1 := by
  have hsum_le : ∑ a : Fin 6, (B a).card ≤ r - 1 := by
    calc ∑ a : Fin 6, (B a).card
        = (Finset.univ.biUnion B).card :=
          (Finset.card_biUnion fun a _ b _ hab => hdisj hab).symm
      _ ≤ Finset.univ.card := Finset.card_le_univ _
      _ = r - 1 := card_zmod_units_prime
  by_contra h
  push Not at h
  have hlt : ∑ _a : Fin 6, (r - 1) < ∑ a : Fin 6, 6 * (B a).card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ => h a
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Finset.mul_sum] at hlt
  omega

/-- Special case `r = 5` of Theorem G2a: at least one of the 6 odd theta divisor bad sets is empty. -/
theorem six_odd_theta_empty_five (B : Fin 6 → Finset (ZMod 5)ˣ)
    (hdisj : Pairwise (fun a b => Disjoint (B a) (B b))) :
    ∃ a : Fin 6, B a = ∅ := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨a, ha⟩ := six_odd_theta_pigeonhole_sixth B hdisj
  exact ⟨a, Finset.card_eq_zero.mp (by omega)⟩

/-- Nonzero divisor hit-set in `(ZMod r)ˣ` associated to a subset `S a ⊆ ZMod r`. -/
def nonzeroHits {r : ℕ} [NeZero r] (S : Fin 6 → Finset (ZMod r)) (a : Fin 6) : Finset (ZMod r)ˣ :=
  Finset.univ.filter fun u : (ZMod r)ˣ => (u : ZMod r) ∈ S a

/-- Deterministic ray-probe predicate: every probe `s • z` across all 6 odd theta characteristics
    hits the zero locus of at least one of the 4 factors `m_i ⬝ᵥ z`. -/
def rayProbeAllZero {r : ℕ} (m : Fin 4 → Fin 4 → ZMod r) (S : Fin 6 → Finset (ZMod r))
    (z : Fin 4 → ZMod r) : Prop :=
  ∀ a : Fin 6, ∀ s : (ZMod r)ˣ, ∃ i : Fin 4, (s : ZMod r) * (m i ⬝ᵥ z) ∈ S a

private lemma card_unit_mul_preimage {r : ℕ} [NeZero r] (B : Finset (ZMod r)ˣ) (u : (ZMod r)ˣ) :
    (Finset.univ.filter fun s : (ZMod r)ˣ => s * u ∈ B).card = B.card := by
  refine Finset.card_bij (fun s _ => s * u) ?_ ?_ ?_
  · intro s hs; exact (Finset.mem_filter.mp hs).2
  · intro s₁ _ s₂ _ h; exact mul_right_cancel h
  · intro b hb
    refine ⟨b * u⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hb⟩, by simp⟩

/-- **Theorem G2b (`genus2_ray_probe_separates_hyperplanes`)**:
    For any prime `r ≥ 5`, if all 6 odd theta divisor hit-sets `S : Fin 6 → Finset (ZMod r)`
    contain `0` and have pairwise-disjoint nonzero intersections `nonzeroHits S`, then the
    deterministic ray probe over `(ZMod r)ˣ` and `Fin 6` exactly separates the union of the 4
    hyperplanes `∃ i, m_i ⬝ᵥ z = 0` from its complement `∀ i, m_i ⬝ᵥ z ≠ 0`. -/
theorem genus2_ray_probe_separates_hyperplanes {r : ℕ} [Fact r.Prime] (hr5 : 5 ≤ r)
    (m : Fin 4 → Fin 4 → ZMod r) (S : Fin 6 → Finset (ZMod r))
    (hzero : ∀ a : Fin 6, (0 : ZMod r) ∈ S a)
    (hdisj : Pairwise (fun a b => Disjoint (nonzeroHits S a) (nonzeroHits S b)))
    (z : Fin 4 → ZMod r) :
    rayProbeAllZero m S z ↔ ∃ i : Fin 4, m i ⬝ᵥ z = 0 := by
  constructor
  · intro hall
    by_contra hnone
    push Not at hnone
    obtain ⟨a, ha⟩ := six_odd_theta_pigeonhole (by omega) (nonzeroHits S) hdisj
    let bad : Fin 4 → Finset (ZMod r)ˣ := fun i =>
      Finset.univ.filter fun s : (ZMod r)ˣ => (s : ZMod r) * (m i ⬝ᵥ z) ∈ S a
    have hbad_card : ∀ i : Fin 4, (bad i).card = (nonzeroHits S a).card := fun i => by
      let u : (ZMod r)ˣ := Units.mk0 (m i ⬝ᵥ z) (hnone i)
      have heq : bad i = Finset.univ.filter fun s : (ZMod r)ˣ => s * u ∈ nonzeroHits S a := by
        ext s; simp [bad, nonzeroHits, u]
      rw [heq]; exact card_unit_mul_preimage (nonzeroHits S a) u
    have hcover : (Finset.univ : Finset (ZMod r)ˣ) ⊆ Finset.univ.biUnion bad := by
      intro s _
      obtain ⟨i, hi⟩ := hall a s
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hi⟩⟩
    have hle : r - 1 ≤ 4 * (nonzeroHits S a).card := by
      calc r - 1 = (Finset.univ : Finset (ZMod r)ˣ).card := card_zmod_units_prime.symm
        _ ≤ (Finset.univ.biUnion bad).card := Finset.card_le_card hcover
        _ ≤ ∑ i : Fin 4, (bad i).card := Finset.card_biUnion_le
        _ = ∑ _i : Fin 4, (nonzeroHits S a).card := Finset.sum_congr rfl fun i _ => hbad_card i
        _ = 4 * (nonzeroHits S a).card := by simp
    omega
  · rintro ⟨i, hi⟩ a s
    exact ⟨i, by rw [hi, mul_zero]; exact hzero a⟩

/-- Negated separation form: off all 4 hyperplanes, there deterministically exists a
    characteristic `a : Fin 6` and ray scalar `s : (ZMod r)ˣ` with all 4 factors nonzero. -/
theorem genus2_ray_probe_nonvanishing_off_hyperplanes {r : ℕ} [Fact r.Prime] (hr5 : 5 ≤ r)
    (m : Fin 4 → Fin 4 → ZMod r) (S : Fin 6 → Finset (ZMod r))
    (hzero : ∀ a : Fin 6, (0 : ZMod r) ∈ S a)
    (hdisj : Pairwise (fun a b => Disjoint (nonzeroHits S a) (nonzeroHits S b)))
    (z : Fin 4 → ZMod r) :
    (∃ a : Fin 6, ∃ s : (ZMod r)ˣ, ∀ i : Fin 4, (s : ZMod r) * (m i ⬝ᵥ z) ∉ S a) ↔
      ∀ i : Fin 4, m i ⬝ᵥ z ≠ 0 := by
  have h := genus2_ray_probe_separates_hyperplanes hr5 m S hzero hdisj z
  unfold rayProbeAllZero at h
  constructor
  · intro hex i hi
    rcases hex with ⟨a, s, hs⟩
    obtain ⟨j, hj⟩ := h.mpr ⟨i, hi⟩ a s
    exact hs j hj
  · intro hall
    by_contra hnot
    push Not at hnot
    obtain ⟨i, hi⟩ := h.mp hnot
    exact hall i hi

end Genus2HCDLP

end
