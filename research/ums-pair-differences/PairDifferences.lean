import Target

open scoped BigOperators

namespace GenkinPairDifferences

variable {G : Type*} [AddCommGroup G] {n : ℕ}

def UniqueMultisetSums (g : Fin n → G) : Prop :=
  ∀ k : Fin n → ℕ,
    Finset.univ.sum k = n →
    Finset.univ.sum (fun i => k i • g i) = Finset.univ.sum g →
    ∀ i, k i = 1

private def delta (i t : Fin n) : ℤ := if t = i then 1 else 0

private theorem sum_delta (i : Fin n) : ∑ t, delta i t = 1 := by
  simp [delta]

private theorem sum_delta_zsmul (g : Fin n → G) (i : Fin n) :
    (∑ t, delta i t • g t) = g i := by
  simp [delta]

/-- A pair with distinct labels gives a sum with a unique multiset of labels. -/
theorem pair_sum_unique {g : Fin n → G} (unique : UniqueMultisetSums g)
    {a b c d : Fin n} (distinct : c ≠ d) (eq : g a + g b = g c + g d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  let m (t : Fin n) : ℤ := 1 + delta a t + delta b t - delta c t - delta d t
  let k (t : Fin n) : ℕ := (m t).toNat
  have nonnegative (t : Fin n) : 0 ≤ m t := by
    dsimp [m, delta]
    split_ifs <;> omega
  have cast_m (t : Fin n) : (k t : ℤ) = m t := Int.toNat_of_nonneg (nonnegative t)
  have total : ∑ t, k t = n := by
    have totalInt : ∑ t, (k t : ℤ) = n := by
      simp only [cast_m, m, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_delta,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      ring
    exact_mod_cast totalInt
  have weighted : ∑ t, k t • g t = ∑ t, g t := by
    simp only [← natCast_zsmul, cast_m, m, sub_zsmul, add_zsmul, one_zsmul,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, sum_delta_zsmul]
    calc
      _ = (∑ t, g t) + (g a + g b) - (g c + g d) := by abel
      _ = _ := by rw [eq]; abel
  have atC := cast_m c
  have atD := cast_m d
  rw [unique k total weighted c] at atC
  rw [unique k total weighted d] at atD
  simp [m, delta, distinct] at atC
  simp [m, delta, Ne.symm distinct] at atD
  by_cases ac : a = c
  · left
    refine ⟨ac, ?_⟩
    by_contra bd
    have da : d ≠ a := by rw [ac]; exact distinct.symm
    have db : d ≠ b := Ne.symm bd
    simp [da, db] at atD
  · right
    have cb : c = b := by
      by_contra cb
      simp [Ne.symm ac, cb] at atC
    refine ⟨?_, cb.symm⟩
    by_contra ad
    have db : d ≠ b := by rw [← cb]; exact distinct.symm
    simp [Ne.symm ad, db] at atD

theorem labels_injective {g : Fin n → G} (unique : UniqueMultisetSums g) :
    Function.Injective g := by
  intro i j same
  by_contra distinct
  have p := pair_sum_unique unique distinct (a := i) (b := i) (by rw [same])
  rcases p with ⟨a,b⟩ | ⟨a,b⟩ <;> exact distinct (by omega)

theorem equal_pair_differences {g : Fin n → G} (unique : UniqueMultisetSums g)
    {i j k l : Fin n} (ij : i ≠ j) (_kl : k ≠ l)
    (same : g i - g j = g k - g l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k ∧ (g i - g j) + (g i - g j) = 0) := by
  by_cases jk : j = k
  · by_cases il : i = l
    · right
      refine ⟨il, jk, ?_⟩
      rw [← il, ← jk] at same
      nth_rewrite 2 [same]
      abel
    · exfalso
      have eq : g j + g k = g i + g l := by
        apply (sub_eq_sub_iff_add_eq_add).mp at same
        simpa [add_comm] using same.symm
      rcases pair_sum_unique unique il eq with ⟨h, _⟩ | ⟨_, h⟩
      · exact ij h.symm
      · exact ij (h.symm.trans jk.symm)
  · have eq : g i + g l = g k + g j := sub_eq_sub_iff_add_eq_add.mp same
    rcases pair_sum_unique unique (Ne.symm jk) eq with ⟨a, b⟩ | ⟨a, _⟩
    · exact Or.inl ⟨a, b.symm⟩
    · exact (ij a).elim

theorem card_lower_of_unique_involution [Fintype G] {g : Fin n → G}
    (unique : UniqueMultisetSums g)
    (atMostOne : ∀ x y : G, x ≠ 0 → y ≠ 0 → x + x = 0 → y + y = 0 → x = y) :
    n * (n - 1) ≤ Fintype.card G := by
  classical
  let pairs := (Finset.univ : Finset (Fin n)).offDiag
  let diff (p : Fin n × Fin n) := g p.1 - g p.2
  let redirected (p : Fin n × Fin n) := p.2 < p.1 ∧ diff p + diff p = 0
  let encode (p : Fin n × Fin n) := if redirected p then 0 else diff p
  have neZero (p : Fin n × Fin n) (hp : p ∈ pairs) : diff p ≠ 0 := by
    intro zero
    exact (Finset.mem_offDiag.mp hp).2.2
      (labels_injective unique (sub_eq_zero.mp zero))
  have inj : Set.InjOn encode pairs := by
    intro p hp q hq same
    have dP := (Finset.mem_offDiag.mp hp).2.2
    have dQ := (Finset.mem_offDiag.mp hq).2.2
    have recover (eq : diff p = diff q) := equal_pair_differences unique dP dQ eq
    by_cases rp : redirected p <;> by_cases rq : redirected q
    · obtain ⟨ltP, twoP⟩ := rp
      obtain ⟨ltQ, twoQ⟩ := rq
      rcases recover (atMostOne _ _ (neZero p hp) (neZero q hq) twoP twoQ) with same | ⟨x,y,_⟩
      · exact Prod.ext same.1 same.2
      · rw [x,y] at ltP
        exact (lt_asymm ltP ltQ).elim
    · have zero : diff q = 0 := by simpa [encode, rp, rq] using same.symm
      exact (neZero q hq zero).elim
    · have zero : diff p = 0 := by simpa [encode, rp, rq] using same
      exact (neZero p hp zero).elim
    · have orig : diff p = diff q := by simpa [encode, rp, rq] using same
      rcases recover orig with same | ⟨x,y,orderTwo⟩
      · exact Prod.ext same.1 same.2
      · have orderTwo' : diff q + diff q = 0 := by rwa [← orig]
        rcases lt_or_gt_of_ne dP with before | after
        · exact (rq ⟨by simpa [x,y] using before, orderTwo'⟩).elim
        · exact (rp ⟨after, orderTwo⟩).elim
  have bound : pairs.card ≤ Fintype.card G :=
    Finset.card_le_card_of_injOn encode (fun _ _ => Finset.mem_univ _) inj
  have size : pairs.card = n * (n - 1) := by
    simp [pairs, Nat.mul_sub]
  rwa [size] at bound

private theorem involution_in_sylow [Fintype G] (P : Sylow 2 (Multiplicative G))
    {x : Multiplicative G} (hx : x ≠ 1) (pow : x ^ 2 = 1) : x ∈ P := by
  have prime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let H := Subgroup.zpowers x
  have order : orderOf x = 2 := orderOf_eq_prime pow hx
  have hp : IsPGroup 2 H := by
    apply IsPGroup.of_card (n := 1)
    simpa [H, Fintype.card_zpowers] using order
  obtain ⟨Q, leQ⟩ := hp.exists_le_sylow
  let : Unique (Sylow 2 (Multiplicative G)) := Sylow.unique_of_normal P inferInstance
  have same : Q = P := Subsingleton.elim _ _
  rw [← same]
  exact leQ (Subgroup.mem_zpowers x)

theorem unique_nonzero_involution [Fintype G] (P : Sylow 2 (Multiplicative G))
    (cyclic : IsCyclic P.toSubgroup)
    (x y : G) (hx : x ≠ 0) (hy : y ≠ 0) (twoX : x + x = 0) (twoY : y + y = 0) :
    x = y := by
  have prime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let X : Multiplicative G := Multiplicative.ofAdd x
  let Y : Multiplicative G := Multiplicative.ofAdd y
  have Xne : X ≠ 1 := hx
  have Yne : Y ≠ 1 := hy
  have powX : X ^ 2 = 1 := by
    rw [pow_two]
    exact congrArg Multiplicative.ofAdd twoX
  have powY : Y ^ 2 = 1 := by
    rw [pow_two]
    exact congrArg Multiplicative.ofAdd twoY
  let a : P.toSubgroup := ⟨X, involution_in_sylow P Xne powX⟩
  let b : P.toSubgroup := ⟨Y, involution_in_sylow P Yne powY⟩
  have aNe : a ≠ 1 := fun h => Xne (congrArg Subtype.val h)
  have bNe : b ≠ 1 := fun h => Yne (congrArg Subtype.val h)
  have orderA : orderOf a = 2 := orderOf_eq_prime (Subtype.ext powX) aNe
  have orderB : orderOf b = 2 := orderOf_eq_prime (Subtype.ext powY) bNe
  have sameGroup : Subgroup.zpowers a = Subgroup.zpowers b := by
    apply IsCyclic.subgroup_eq_iff_card_eq.mpr
    rw [Nat.card_zpowers, Nat.card_zpowers, orderA, orderB]
  have aMem : a ∈ Subgroup.zpowers b := sameGroup ▸ Subgroup.mem_zpowers a
  obtain ⟨k, hk⟩ := aMem
  have modPower := zpow_mod_orderOf b k
  rw [orderB] at modPower
  have cases : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases cases with even | odd
  · have eqOne : b ^ k = 1 := by
      simpa [even] using modPower.symm
    exact (aNe (hk.symm.trans eqOne)).elim
  · have eqB : b ^ k = b := by
      simpa [odd] using modPower.symm
    exact congrArg Subtype.val (hk.symm.trans eqB)

theorem card_lower_cyclic_sylow_two [Fintype G] (P : Sylow 2 (Multiplicative G))
    (cyclic : IsCyclic P.toSubgroup) {g : Fin n → G} (unique : UniqueMultisetSums g) :
    n * (n - 1) ≤ Fintype.card G :=
  card_lower_of_unique_involution unique (unique_nonzero_involution P cyclic)

theorem genkin_bound_two_through_four [Fintype G] (P : Sylow 2 (Multiplicative G))
    (cyclic : IsCyclic P.toSubgroup) {g : Fin n → G} (unique : UniqueMultisetSums g)
    (lower : 2 ≤ n) (upper : n ≤ 4) :
    2 ^ n - 2 ^ (Nat.log2 n) ≤ Fintype.card G := by
  have bound := card_lower_cyclic_sylow_two P cyclic unique
  interval_cases n <;> exact bound

end GenkinPairDifferences

#print axioms GenkinPairDifferences.pair_sum_unique
#print axioms GenkinPairDifferences.equal_pair_differences
#print axioms GenkinPairDifferences.card_lower_cyclic_sylow_two
#print axioms GenkinPairDifferences.genkin_bound_two_through_four
