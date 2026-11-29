import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H4_R2
import Mathlib.NumberTheory.LucasPrimality

/-!
# A non-binary small repeated prime in the 607 family

Under the hypotheses shown in Fermat607.missing_binary_factor, there is a
repeated odd prime distinct from 65537 below 500000 that does not divide
2^v₂(n)+1. In the same family Fermat607.exponent_coprime excludes the
prime divisors 3, 7, 17, 31 and 73 from the exponent v₂(n).
The last three exclusions follow because their binary divisors 5441,
5953 and 4673 must be repeated. This combines the low-root proofs (#84261,
#82669, #83186), the path comparison from #86713, and the checked pure-
binary contradiction. The local helper declarations are reproduced so
that the kernel verifies this synthesis in one compilation unit.
-/

/-!
# The 5441 step in the 607 family of Erdős 1052

The factor 2^272+1 forces two further repeated odd primes aside from 5441
and 65537. With at least five repeated primes the admissibility estimate
controls their Euler product. With at most four the support is determined.
For the odd part 5441 the first six binary exponents give composite candidate
successors. Using the resulting smaller geometric weight in the 607 path
estimate rules out the entire family.

The path comparison adapts the merged 607-family masterU and node607_thin
proofs. The fiber shift and discounted Euler bound adapt our earlier 1052
singleton calculation. The explicit factors come from the Cunningham base
2+ table at exponent 272; Lean independently checks them and their Lucas
certificates.
-/
namespace Low607
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2
def raw (u : ℕ) : ℚ :=
  if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)

def scaled (u : ℕ) : ℕ :=
  if u=5441 then 64*u else u

def weight (u : ℕ) : ℚ := raw (scaled u)

theorem raw_nonneg {u : ℕ} (h : 3 ≤ u) : 0 ≤ raw u := by
  have b : (3:ℚ) ≤ u := by exact_mod_cast h
  unfold raw
  split_ifs <;> apply div_nonneg (by norm_num) <;> linarith

theorem scaled_big {u : ℕ} (h : 3 ≤ u) : 3 ≤ scaled u := by
  unfold scaled; split_ifs <;> omega

theorem scaled_mod {u : ℕ} (h : u%3 ≠ 0) : scaled u % 3 ≠ 0 := by
  by_cases a : u=5441
  · subst u; decide
  simpa [scaled,a] using h

theorem weight_le (u : ℕ) : weight u ≤ raw u := by
  by_cases a : u=5441
  · subst u; norm_num [weight,scaled,raw]
  simp [weight,scaled,a]

theorem skip {u k q j : ℕ} (h : q+1=2^k*u) (hj : j<k) :
    ∃ t, 1 ≤ t ∧ q+1=2^t*(2^j*u) := by
  refine ⟨k-j,by omega,?_⟩
  rwa [←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel hj.le]

theorem shifted {q u k : ℕ} (hp : q.Prime) (hm : (q+1)%3=2) (hk : 1 ≤ k)
    (h : q+1=2^k*u) : ∃ t, 1 ≤ t ∧ q+1=2^t*scaled u := by
  have qprime : Nat.Prime (2^k*u-1) := by simpa only [←h,Nat.add_sub_cancel] using hp
  have mod3 : (2^k*u)%3=2 := h ▸ hm
  by_cases a : u=5441
  · subst u
    have ge : 6<k := by
      by_contra! lt
      interval_cases k <;> try norm_num at qprime <;> try norm_num at mod3
    rw [show scaled 5441=2^6*5441 by decide]
    exact skip (j:=6) h ge
  simpa [scaled,a] using (show ∃ t, 1 ≤ t ∧ q+1=2^t*u from ⟨k,hk,h⟩)

theorem adjusted_fiber {u : ℕ} (hu : 3 ≤ u) (hm : u%3 ≠ 0) (Q : Finset ℕ)
    (prime : ∀ q ∈ Q, q.Prime)
    (data : ∀ q ∈ Q, (q+1)%3=2 ∧ ∃ k, 1 ≤ k ∧ q+1=2^k*u) :
    ∏ q ∈ Q, (((q:ℚ)+1)/(q-1)) ≤ 1 + weight u := by
  apply fiber3 (scaled_big hu) (scaled_mod hm)
  intro q hq
  obtain ⟨m,k,hk,eq⟩ := data q hq
  exact ⟨m,shifted (prime q hq) m hk eq⟩


lemma euler_bound {S : Finset ℕ} (adm : ∀ z ∈ S, S.card+3 ≤ z)
    (hX : (∏ z ∈ S, ((z:ℚ)+1)/(z-2-(S.card:ℚ))) ≤ 2101/2097) :
    (∏ z ∈ S, (z:ℚ)/(z-1)) - 1 ≤ 4/(2097*((S.card:ℚ)+3)) := by
  let k : ℚ := S.card+3
  let g := fun z : ℕ => k/((z:ℚ)-2-S.card)
  have ck : 1 ≤ k := by dsimp [k]; have := Nat.cast_nonneg (α:=ℚ) S.card; linarith
  have pos (z : ℕ) (hz : z ∈ S) : 0 < (z:ℚ)-2-S.card := by
    have zz : (S.card:ℚ)+3 ≤ z := by exact_mod_cast adm z hz
    linarith
  have idg {z : ℕ} (hz : z ∈ S) : 1+g z = ((z:ℚ)+1)/(z-2-S.card) := by
    dsimp [g,k]; field_simp [(pos z hz).ne']; ring
  have ref := prod_one_add_mul_le S g (1/k) (by positivity) (by rw [div_le_one (by positivity)]; exact ck)
    (fun z hz => div_nonneg (by positivity) (pos z hz).le)
  have upper : ∏ z ∈ S, (z:ℚ)/(z-1) ≤ ∏ z ∈ S, (1+1/k*g z) := by
    apply prod_le_prod
    · intro z hz; exact div_nonneg (by positivity) (by have := pos z hz; have := Nat.cast_nonneg (α:=ℚ) S.card; linarith)
    · intro z hz
      have h := pos z hz
      have h' : (0:ℚ)<z-1 := by have := Nat.cast_nonneg (α:=ℚ) S.card; linarith
      have e : 1/k*g z = 1/((z:ℚ)-2-S.card) := by dsimp [g]; field_simp
      rw [e,show (z:ℚ)/(z-1) = 1+1/(z-1) by field_simp; ring]
      apply add_le_add_right
      apply one_div_le_one_div_of_le h
      have := Nat.cast_nonneg (α:=ℚ) S.card
      linarith
  rw [prod_congr rfl (fun _ h => idg h)] at ref
  have kp : (0:ℚ) ≤ 1/k := by positivity
  have zz := mul_le_mul_of_nonneg_left (sub_le_sub_right hX 1) kp
  change _ ≤ 4/(2097*k)
  have norm : 1/k*((2101:ℚ)/2097-1) = 4/(2097*k) := by ring
  linarith only [upper,ref,zz,norm]

theorem nleaf_adjusted {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (weight u) ≤ D)
    (L : Finset ℕ)
    (prime : ∀ q ∈ L, q.Prime)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 / (1 - D) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨h2, _, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2) :=
    ⟨_, rfl⟩
  rw [← hU]
  have h3 : ∀ u ∈ U, 3 ≤ u ∧ u % 3 ≠ 0 ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    rw [hU] at hu'
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, hk, he⟩ := hu q hq
    obtain ⟨h2, _, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    have hr : ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N := fun r hr hrd =>
      hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
    refine ⟨by omega, fun h30 => ?_, h0, hne1, hr⟩
    have := (hN 3 (hr 3 (by norm_num) (Nat.dvd_of_mod_eq_zero h30))).2
    omega
  have hx0 : ∀ u ∈ U, (0 : ℚ) ≤ (weight u) := fun u hu' => raw_nonneg (scaled_big (h3 u hu').1)
  refine (Finset.prod_le_prod (g := fun u : ℕ => 1 + (weight u))
    (fun u _ => Finset.prod_nonneg fun x hx => ?_) (fun u hu' => ?_)).trans ?_
  · obtain ⟨h2, _, _, _⟩ := hL x (Finset.mem_filter.mp hx).1
    have hx1 : 1 ≤ x := by omega
    have hx1q : (1 : ℚ) ≤ x := by exact_mod_cast hx1
    exact div_nonneg (by linarith) (by linarith)
  · exact adjusted_fiber (h3 u hu').1 (h3 u hu').2.1 _ (fun q hq => prime q (Finset.mem_filter.mp hq).1) (fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0, hodd, hk, he⟩ := hu q hqL
      exact ⟨(hL q hqL).2.1, _, hk, by rw [← hqu]; exact he⟩)
  have hσ := hD U (fun u hu' => (h3 u hu').2.2)
  have hL1 := one_sub_sum_mul_prod_le U (fun u : ℕ => (weight u)) hx0
  have hP0 : (0 : ℚ) ≤ ∏ u ∈ U, (1 + (weight u)) :=
    Finset.prod_nonneg fun u hu' => by linarith [hx0 u hu']
  rw [le_div_iff₀ (by linarith)]
  have hcmp : (1 : ℚ) - D ≤ 1 - ∑ u ∈ U, (weight u) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hcmp hP0]

lemma discounted_sum {S B : Finset ℕ} (pr : ∀ z ∈ S, z.Prime ∧ 2622 ≤ z)
    (incl : B ⊆ S) (U : Finset ℕ)
    (sm : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) :
    let c : ℚ := 4/3*(7866/7862)
    (∑ u ∈ U, weight u) ≤
    c*((∏ z ∈ S, (z:ℚ)/(z-1))-1) - ∑ z ∈ B, (c/z - weight z) := by
  intro c
  let V := U∪B
  let w := fun u : ℕ => weight u
  have vsm (u : ℕ) (h : u ∈ V) : u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S := by
    rcases mem_union.mp h with h | h
    · exact sm u h
    · have p := (pr u (incl h)).1
      exact ⟨p.ne_zero,p.ne_one,fun r hr d => (Nat.prime_dvd_prime_iff_eq hr p).mp d ▸ incl h⟩
  have big {u : ℕ} (h : u ∈ V) : 2622 ≤ u := by
    obtain ⟨hn,ho,all⟩ := vsm u h
    exact ((pr u.minFac (all _ (Nat.minFac_prime ho) (Nat.minFac_dvd u))).2).trans (Nat.minFac_le (Nat.pos_of_ne_zero hn))
  have non {u : ℕ} (h : u ∈ V) : 0 ≤ w u := raw_nonneg (scaled_big (by have := big h; omega))
  have fee {u : ℕ} (h : u ∈ V) : w u ≤ c*(1/u) := by
    have est := xw_le (c:=2622) (by decide) (big h)
    apply (weight_le u).trans
    norm_num [c,raw] at est ⊢
    exact est
  have marked : B ⊆ V := subset_union_right
  have fees : (∑ u ∈ V,w u)+(∑ z ∈ B,(c/z-weight z)) ≤ ∑ u ∈ V,c*(1/u) := by
    let saving := fun u : ℕ => c*(1/u)-w u
    have sub := sum_le_sum_of_subset_of_nonneg (f:=saving) marked (fun i hi _ => sub_nonneg.mpr (fee hi))
    have bes : (∑ u ∈ B,saving u) = ∑ z ∈ B,(c/z-weight z) := by
      apply sum_congr rfl
      intro z hz
      simp [saving,w,div_eq_mul_inv]
    rw [bes,show (∑ u ∈ V,saving u) = (∑ u ∈ V,c*(1/u)) - ∑ u ∈ V,w u from sum_sub_distrib ..] at sub
    linarith
  have one : 1 ∉ V := fun h => (vsm 1 h).2.1 rfl
  have e := smooth_recip S (fun z h => (pr z h).1) (insert 1 V) (fun u h => by
    rcases mem_insert.mp h with rfl | h
    · exact ⟨one_ne_zero,fun r p d => (p.not_dvd_one d).elim⟩
    · exact ⟨(vsm u h).1,(vsm u h).2.2⟩)
  rw [sum_insert one] at e
  norm_num only [Nat.cast_one,div_one] at e
  have e' := mul_le_mul_of_nonneg_left (show (∑ u ∈ V,1/(u:ℚ)) ≤ (∏ z ∈ S,(z:ℚ)/(z-1))-1 by linarith) (show 0 ≤ c by norm_num [c])
  rw [mul_sum] at e'
  have up := sum_le_sum_of_subset_of_nonneg (f:=w) (show U ⊆ V from subset_union_left) (fun i h _ => non h)
  change (∑ u ∈ U,w u) ≤ _
  linarith

theorem master_adjusted {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, weight u ≤ D)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191)
    (hfin : 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine nleaf_adjusted (fun z hz => ⟨(hN z hz).1, hNb z hz⟩) D hD1 hD _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1) (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
      have := T3 q (hLP q hqL) h3
      have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
      have := hNb 3 h3N
      omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
      apply hne
      subst hq3'
      have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
      have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
        Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
      interval_cases d <;> omega
    exact ⟨h2, by omega, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) := by
    refine mersenne_bound11 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1048577 / 1048576 := by
    have h2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) :=
    mul_le_mul hT hKr hKr0 (by norm_num)
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  have e2 : 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) *
      ((1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)))) =
      1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * (32768 / 32767)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) := by ring
  rw [hEq, e2] at hC
  linarith

theorem node_adjusted {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, weight u ≤
        66 / 1000000)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∉ P) :
    False := by
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 607 h607 hd (by norm_num)
  have hA : ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h607
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → q ≠ 607 → 2223 ≤ q := by
    intro q hq e3 e5 e7 e19 e31 e223 e607
    have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), (p + 1) = 16735272960 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), p = 8371401045 := by decide
    rw [e1, e2] at h
    omega
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ 2223 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3; · exact Or.inl e3
      by_cases e5 : r = 5; · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7; · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19; · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      by_cases e607 : r = 607; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e607))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223 e607)))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19422)))) else
      if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19422))) else
      if p = 19 then 20 / 19 * (608 / 607 * (19424 / 19422)) else
      if p = 607 then 608 / 607 * (19424 / 19422) else
      if p = 7 then 8 / 7 * (224 / 223 * (213634 / 213632)) else
      if p = 223 then 224 / 223 * (213634 / 213632) else
      if p = 31 then 32 / 31 * (37634 / 37632) else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19422)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19422))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (19424 / 19422)) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (19424 / 19422) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (213634 / 213632)) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (213634 / 213632) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (37634 / 37632) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 7 → c ≠ 223 → c ≠ 31 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e607 e7 e223 e31 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e7, if_neg e223, if_neg e31,
        if_neg e8191, if_neg e16381, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19; · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607; · subst e607; rw [b607]; norm_num
    by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223; · subst e223; rw [b223]; norm_num
    by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
    by_cases e8191 : p = 8191; · subst e8191; rw [b8191]; norm_num
    by_cases e16381 : p = 16381; · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127; · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e607 e7 e223 e31 e8191 e16381 e127]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine master_adjusted hP hN hK hKr hNb (66 / 1000000)
    (by norm_num) hD E hm T3 β hB ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3; · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5; · subst e5; obtain rfl : p = 19 := T5 p hp hd; rw [b5, b19]; norm_num
    by_cases e19 : c = 19; · subst e19; obtain rfl : p = 607 := T19 p hp hd; rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      have hge : 19423 ≤ p := T607c (hP p hp).1 hd
        (S4b 607 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
        (fun h => by
          have := gap 1213 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
          omega)
      rw [b607]
      exact step_ge (t := 19423) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7; · subst e7; obtain rfl : p = 223 := T7 p hp hd; rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      have hge : 213633 ≤ p := T223y (hP p hp).1 hd
        (S4b 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            omega)
        (fun h => by
          have := gap 1783 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
          omega)
      rw [b223]
      exact step_ge (t := 213633) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      have hge : 37633 ≤ p := T31c (hP p hp).1 hd
        (S4b 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            omega)
        (fun h => by
          have := hs 61 (h ▸ hp) (by norm_num)
          omega)
        (fun h => by
          have := gap 991 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
          omega)
        (fun h => h3967 (h ▸ hp))
      rw [b31]
      exact step_ge (t := 37633) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127; · subst e127; exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e607 e7 e223 e31 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [b3, b7, b31, b127, b8191]; norm_num


end Low607

namespace Low607
set_option maxRecDepth 12000 in
theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ (by omega)
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1)).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power, h, Nat.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt hp] using hmod)

set_option maxRecDepth 16000 in
theorem cert317371 : Nat.Prime 317371 := by
  apply prime_of_cert 317371 12 [2, 3, 5, 71, 149] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with h | h | h | h | h <;> subst q <;> first | norm_num

set_option maxRecDepth 16000 in
theorem cert33641327 : Nat.Prime 33641327 := by
  apply prime_of_cert 33641327 5 [2, 53, 317371] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with h | h | h <;> subst q <;> first | exact cert317371 | norm_num

set_option maxRecDepth 16000 in
theorem cert572765416193 : Nat.Prime 572765416193 := by
  apply prime_of_cert 572765416193 3 [2, 2, 2, 2, 2, 2, 2, 2, 34061, 65687] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h <;> subst q <;> first | norm_num

set_option maxRecDepth 16000 in
theorem cert37802517468739 : Nat.Prime 37802517468739 := by
  apply prime_of_cert 37802517468739 2 [2, 3, 11, 572765416193] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with h | h | h | h <;> subst q <;> first | exact cert572765416193 | norm_num

set_option maxRecDepth 16000 in
theorem cert335631827046798245410603730138717057 : Nat.Prime 335631827046798245410603730138717057 := by
  apply prime_of_cert 335631827046798245410603730138717057 3 [2, 2, 2, 2, 2, 2, 2, 17, 569, 1949, 109367, 33641327, 37802517468739] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst q <;> first | exact cert33641327 | exact cert37802517468739 | norm_num

set_option maxRecDepth 16000 in
theorem cert608633 : Nat.Prime 608633 := by
  apply prime_of_cert 608633 3 [2, 2, 2, 76079] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with h | h | h | h <;> subst q <;> first | norm_num

set_option maxRecDepth 16000 in
theorem cert5105341 : Nat.Prime 5105341 := by
  apply prime_of_cert 5105341 2 [2, 2, 3, 3, 5, 113, 251] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with h | h | h | h | h | h | h <;> subst q <;> first | norm_num

set_option maxRecDepth 16000 in
theorem cert20528439005046674987321 : Nat.Prime 20528439005046674987321 := by
  apply prime_of_cert 20528439005046674987321 3 [2, 2, 2, 5, 7, 353, 66841, 608633, 5105341] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h <;> subst q <;> first | exact cert608633 | exact cert5105341 | norm_num

set_option maxRecDepth 16000 in
theorem cert347464358599420020835395247 : Nat.Prime 347464358599420020835395247 := by
  apply prime_of_cert 347464358599420020835395247 5 [2, 3, 7, 13, 31, 20528439005046674987321] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with h | h | h | h | h | h <;> subst q <;> first | exact cert20528439005046674987321 | norm_num

set_option maxRecDepth 16000 in
theorem cert63406006407727721042109834220642811713 : Nat.Prime 63406006407727721042109834220642811713 := by
  apply prime_of_cert 63406006407727721042109834220642811713 7 [2, 2, 2, 2, 2, 2, 3, 11, 17, 251, 20249, 347464358599420020835395247] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h <;> subst q <;> first | exact cert347464358599420020835395247 | norm_num

end Low607

namespace Low607
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2


theorem kernel_lower_bound {S : Finset ℕ}
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    ∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z := by
  intro z hz
  have h1le : ∀ w ∈ S, w ∉ ({z} : Finset ℕ) →
      (1 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) := by
    intro w hw _
    have hwq : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast (hadm1 w hw).2
    exact (one_le_div (by linarith)).mpr (by linarith)
  have h0le : ∀ w ∈ ({z} : Finset ℕ),
      (0 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) := by
    intro w hw
    rw [Finset.mem_singleton.mp hw]
    have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
    exact div_nonneg (by positivity) (by linarith)
  have hsub : ∏ w ∈ ({z} : Finset ℕ), (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤
      ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) :=
    Finset.prod_le_prod_of_subset_of_one_le (Finset.singleton_subset_iff.mpr hz) h0le h1le
  rw [Finset.prod_singleton] at hsub
  have hle : ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) ≤ 2101 / 2097 := hsub.trans hadm2
  have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
  have hmul := (div_le_iff₀ (by linarith : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ))).mp hle
  have hlin : 2101 * (S.card : ℚ) + 6299 ≤ 4 * (z : ℚ) := by linarith
  exact_mod_cast hlin



set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
theorem impossible_17 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ p ∈ S, 128 ≤ p ∧ S.card+3 ≤ p)
    (hadm2 : ∏ p ∈ S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q<2100 →
        q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (h607 : 607 ∣ n) (h223 : 223 ∣ n) (hn3967 : ¬3967 ∣ n) (h48 : 48 ≤ padicValNat 2 n)
    (two : 2 ≤ S.card) (phase : padicValNat 2 n % 32 = 16) (fermat : 65537^2 ∣ n)
    (m5441 : 5441 ∈ S) (dv17 : 17 ∣ padicValNat 2 n) : False := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide : 1≤48) h48)
  have hNS : ∀ p ∈ S, p.Prime ∧ 128 ≤ p ∧ S.card+3 ≤ p := fun p hp =>
    ⟨((hS p).mp hp).1,hadm1 p hp⟩
  have hNb := adm_ge_2100 hNS hadm2
  have hY := adm_hY hNS hadm2
  obtain ⟨K,K',P,hP,hK,hKK1,hKr0,E,hmem⟩ := setup7 h hS h2
  have hKr : (K':ℚ)/K ≤ 1+1/(2097*2100) := hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨parent,seed,unique,_,_,_,_,_⟩ := facts hP hK E
  have mem (q : ℕ) (hq : q.Prime) (hd : q ∣ n) (hlt : q<2100) (hne : q≠2) : q ∈ P :=
    (hmem q).mpr ⟨hq,hne,hd,big_notMem hNb hlt⟩
  have m5 := mem 5 (by norm_num) h5 (by decide) (by decide)
  have m19 := mem 19 (by norm_num) h19 (by decide) (by decide)
  have T3 (p : ℕ) (hp : p ∈ P) (hd : 3 ∣ p+1) : p=5 :=
    unique 3 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp 5 m5 hd (by decide)
  have T5 (p : ℕ) (hp : p ∈ P) (hd : 5 ∣ p+1) : p=19 :=
    unique 5 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp 19 m19 hd (by decide)
  have hs (p : ℕ) (hp : p ∈ P) (lt : p<152) : p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 := by
    obtain ⟨prime,ne,d,_⟩ := (hmem p).mp hp
    have listed := small p prime d (lt_trans lt (by decide))
    clear * - listed ne lt
    omega
  have mF : 65537 ∈ S := (hS 65537).mpr ⟨by norm_num,by decide,fermat⟩
  have oddBlock : 2^272+1 ∣ 2^(padicValNat 2 n)+1 := by
    let t := padicValNat 2 n / 32
    have eq : padicValNat 2 n = 16*(2*t+1) := by dsimp [t]; clear * - phase; omega
    have hd := dv17
    rw [eq] at hd
    obtain ⟨k,hk⟩ := (show Nat.Coprime 17 16 by decide).dvd_of_dvd_mul_left hd
    have odd : Odd (17*k) := hk ▸ (show Odd (2*t+1) from ⟨t,rfl⟩)
    have d := Odd.nat_add_dvd_pow_add_pow (2^272) 1 (Nat.odd_mul.mp odd).2
    rw [one_pow,←pow_mul] at d
    rw [eq,hk,←Nat.mul_assoc]
    exact d
  have mA : 335631827046798245410603730138717057 ∈ S := by
    by_contra absent
    have simple := seed _ cert335631827046798245410603730138717057 (by decide) absent
      ((by decide : 335631827046798245410603730138717057 ∣ 2^272+1).trans oddBlock)
    have bad := T3 _ simple (by decide)
    norm_num at bad
  have mB : 63406006407727721042109834220642811713 ∈ S := by
    by_contra absent
    have simple := seed _ cert63406006407727721042109834220642811713 (by decide) absent
      ((by decide : 63406006407727721042109834220642811713 ∣ 2^272+1).trans oddBlock)
    have q := parent 839 (by norm_num) (by decide) (big_notMem hNb (by decide)) _ simple (by decide)
    have bad := small 839 (by norm_num) ((hmem 839).mp q).2.2.1 (by decide)
    norm_num at bad
  have lower (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 2622 ≤ p := by
    have floor := kernel_lower_bound hadm1 hadm2 p hp
    refine ⟨(hNS p hp).1,?_⟩
    clear * - two floor
    omega
  have pair : ({5441,65537}:Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff,m5441,mF]
  let c : ℚ := 4/3*(7866/7862)
  let rate := c*((∏ p ∈ S,(p:ℚ)/(p-1))-1)-
      (∑ p ∈ ({5441,65537}:Finset ℕ), (c/p-weight p))
  have cap : rate ≤ 66/1000000 := by
    by_cases ge : 5 ≤ S.card
    · have estimate := euler_bound (fun p hp => (hadm1 p hp).2) hadm2
      have gq : (5:ℚ) ≤ S.card := by exact_mod_cast ge
      have smaller : 4/(2097*((S.card:ℚ)+3)) ≤ (4/(2097*8):ℚ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      have bound := mul_le_mul_of_nonneg_left (estimate.trans smaller) (show 0≤c by norm_num [c])
      dsimp only [rate]
      apply le_trans (sub_le_sub_right bound _)
      norm_num [c,weight,raw,scaled,Finset.sum_insert]
    · have sub : ({5441,65537,335631827046798245410603730138717057,63406006407727721042109834220642811713}:Finset ℕ) ⊆ S := by
        simp [Finset.insert_subset_iff,m5441,mF,mA,mB]
      have eq := Finset.eq_of_subset_of_card_le sub (by norm_num; clear * - ge; omega)
      dsimp only [rate]
      rw [←eq]
      norm_num [c,weight,raw,scaled,Finset.sum_insert,Finset.prod_insert]
  have sb (U : Finset ℕ) (sm : ∀ u ∈ U, u≠0 ∧ u≠1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) :
      ∑ u ∈ U, weight u ≤ 66/1000000 := (discounted_sum lower pair U sm).trans cap
  exact node_adjusted hP hNS hK hKr hKK1 hNb sb E (le_trans (by decide : 20≤48) h48) T3 T5 hs
    (mem 3 (by norm_num) h3 (by decide) (by decide)) m5 (mem 7 (by norm_num) h7 (by decide) (by decide))
    m19 (mem 31 (by norm_num) h31 (by decide) (by decide)) (mem 223 (by norm_num) h223 (by decide) (by decide))
    (mem 607 (by norm_num) h607 (by decide) (by decide)) (fun hp => hn3967 ((hmem 3967).mp hp).2.2.1)
end Low607

/-!
# The 5953 step in the 607 family of Erdős 1052

The block 2^496+1 forces six distinct repeated odd primes. The contribution
from the 5953 fiber is reduced because 2*5953-1 and 4*5953-1 are composite.
The six-member product is explicitly bounded. From seven members onwards
the general Euler-product estimate is sufficient.

This adapts the merged 607-family path estimate and the Mersenne tail through
exponent 19 in the sibling H3.R1.H1.R3. Factors from the Cunningham base 2+
table at exponent 496 are checked below. A large cofactor supplies a prime
2 modulo 3; its primality is not assumed.
-/
namespace Low607B
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2
def raw (u : ℕ) : ℚ :=
  if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)

def scaled (u : ℕ) : ℕ :=
  if u=5953 then 4*u else u

def weight (u : ℕ) : ℚ := raw (scaled u)

theorem raw_nonneg {u : ℕ} (h : 3 ≤ u) : 0 ≤ raw u := by
  have b : (3:ℚ) ≤ u := by exact_mod_cast h
  unfold raw
  split_ifs <;> apply div_nonneg (by norm_num) <;> linarith

theorem scaled_big {u : ℕ} (h : 3 ≤ u) : 3 ≤ scaled u := by
  unfold scaled; split_ifs <;> omega

theorem scaled_mod {u : ℕ} (h : u%3 ≠ 0) : scaled u % 3 ≠ 0 := by
  by_cases a : u=5953
  · subst u; decide
  simpa [scaled,a] using h

theorem weight_le (u : ℕ) : weight u ≤ raw u := by
  by_cases a : u=5953
  · subst u; norm_num [weight,scaled,raw]
  simp [weight,scaled,a]

theorem skip {u k q j : ℕ} (h : q+1=2^k*u) (hj : j<k) :
    ∃ t, 1 ≤ t ∧ q+1=2^t*(2^j*u) := by
  refine ⟨k-j,by omega,?_⟩
  rwa [←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel hj.le]

theorem shifted {q u k : ℕ} (hp : q.Prime) (hm : (q+1)%3=2) (hk : 1 ≤ k)
    (h : q+1=2^k*u) : ∃ t, 1 ≤ t ∧ q+1=2^t*scaled u := by
  have qprime : Nat.Prime (2^k*u-1) := by simpa only [←h,Nat.add_sub_cancel] using hp
  have mod3 : (2^k*u)%3=2 := h ▸ hm
  by_cases a : u=5953
  · subst u
    have ge : 2<k := by
      by_contra! lt
      interval_cases k <;> try norm_num at qprime <;> try norm_num at mod3
    rw [show scaled 5953=2^2*5953 by decide]
    exact skip (j:=2) h ge
  simpa [scaled,a] using (show ∃ t, 1 ≤ t ∧ q+1=2^t*u from ⟨k,hk,h⟩)

theorem adjusted_fiber {u : ℕ} (hu : 3 ≤ u) (hm : u%3 ≠ 0) (Q : Finset ℕ)
    (prime : ∀ q ∈ Q, q.Prime)
    (data : ∀ q ∈ Q, (q+1)%3=2 ∧ ∃ k, 1 ≤ k ∧ q+1=2^k*u) :
    ∏ q ∈ Q, (((q:ℚ)+1)/(q-1)) ≤ 1 + weight u := by
  apply fiber3 (scaled_big hu) (scaled_mod hm)
  intro q hq
  obtain ⟨m,k,hk,eq⟩ := data q hq
  exact ⟨m,shifted (prime q hq) m hk eq⟩


lemma euler_bound {S : Finset ℕ} (adm : ∀ z ∈ S, S.card+3 ≤ z)
    (hX : (∏ z ∈ S, ((z:ℚ)+1)/(z-2-(S.card:ℚ))) ≤ 2101/2097) :
    (∏ z ∈ S, (z:ℚ)/(z-1)) - 1 ≤ 4/(2097*((S.card:ℚ)+3)) := by
  let k : ℚ := S.card+3
  let g := fun z : ℕ => k/((z:ℚ)-2-S.card)
  have ck : 1 ≤ k := by dsimp [k]; have := Nat.cast_nonneg (α:=ℚ) S.card; linarith
  have pos (z : ℕ) (hz : z ∈ S) : 0 < (z:ℚ)-2-S.card := by
    have zz : (S.card:ℚ)+3 ≤ z := by exact_mod_cast adm z hz
    linarith
  have idg {z : ℕ} (hz : z ∈ S) : 1+g z = ((z:ℚ)+1)/(z-2-S.card) := by
    dsimp [g,k]; field_simp [(pos z hz).ne']; ring
  have ref := prod_one_add_mul_le S g (1/k) (by positivity) (by rw [div_le_one (by positivity)]; exact ck)
    (fun z hz => div_nonneg (by positivity) (pos z hz).le)
  have upper : ∏ z ∈ S, (z:ℚ)/(z-1) ≤ ∏ z ∈ S, (1+1/k*g z) := by
    apply prod_le_prod
    · intro z hz; exact div_nonneg (by positivity) (by have := pos z hz; have := Nat.cast_nonneg (α:=ℚ) S.card; linarith)
    · intro z hz
      have h := pos z hz
      have h' : (0:ℚ)<z-1 := by have := Nat.cast_nonneg (α:=ℚ) S.card; linarith
      have e : 1/k*g z = 1/((z:ℚ)-2-S.card) := by dsimp [g]; field_simp
      rw [e,show (z:ℚ)/(z-1) = 1+1/(z-1) by field_simp; ring]
      apply add_le_add_right
      apply one_div_le_one_div_of_le h
      have := Nat.cast_nonneg (α:=ℚ) S.card
      linarith
  rw [prod_congr rfl (fun _ h => idg h)] at ref
  have kp : (0:ℚ) ≤ 1/k := by positivity
  have zz := mul_le_mul_of_nonneg_left (sub_le_sub_right hX 1) kp
  change _ ≤ 4/(2097*k)
  have norm : 1/k*((2101:ℚ)/2097-1) = 4/(2097*k) := by ring
  linarith only [upper,ref,zz,norm]

theorem nleaf_adjusted {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (weight u) ≤ D)
    (L : Finset ℕ)
    (prime : ∀ q ∈ L, q.Prime)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 / (1 - D) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨h2, _, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2) :=
    ⟨_, rfl⟩
  rw [← hU]
  have h3 : ∀ u ∈ U, 3 ≤ u ∧ u % 3 ≠ 0 ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    rw [hU] at hu'
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, hk, he⟩ := hu q hq
    obtain ⟨h2, _, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    have hr : ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N := fun r hr hrd =>
      hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
    refine ⟨by omega, fun h30 => ?_, h0, hne1, hr⟩
    have := (hN 3 (hr 3 (by norm_num) (Nat.dvd_of_mod_eq_zero h30))).2
    omega
  have hx0 : ∀ u ∈ U, (0 : ℚ) ≤ (weight u) := fun u hu' => raw_nonneg (scaled_big (h3 u hu').1)
  refine (Finset.prod_le_prod (g := fun u : ℕ => 1 + (weight u))
    (fun u _ => Finset.prod_nonneg fun x hx => ?_) (fun u hu' => ?_)).trans ?_
  · obtain ⟨h2, _, _, _⟩ := hL x (Finset.mem_filter.mp hx).1
    have hx1 : 1 ≤ x := by omega
    have hx1q : (1 : ℚ) ≤ x := by exact_mod_cast hx1
    exact div_nonneg (by linarith) (by linarith)
  · exact adjusted_fiber (h3 u hu').1 (h3 u hu').2.1 _ (fun q hq => prime q (Finset.mem_filter.mp hq).1) (fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0, hodd, hk, he⟩ := hu q hqL
      exact ⟨(hL q hqL).2.1, _, hk, by rw [← hqu]; exact he⟩)
  have hσ := hD U (fun u hu' => (h3 u hu').2.2)
  have hL1 := one_sub_sum_mul_prod_le U (fun u : ℕ => (weight u)) hx0
  have hP0 : (0 : ℚ) ≤ ∏ u ∈ U, (1 + (weight u)) :=
    Finset.prod_nonneg fun u hu' => by linarith [hx0 u hu']
  rw [le_div_iff₀ (by linarith)]
  have hcmp : (1 : ℚ) - D ≤ 1 - ∑ u ∈ U, (weight u) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hcmp hP0]

lemma discounted_sum {S B : Finset ℕ} (pr : ∀ z ∈ S, z.Prime ∧ 2622 ≤ z)
    (incl : B ⊆ S) (U : Finset ℕ)
    (sm : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) :
    let c : ℚ := 4/3*(7866/7862)
    (∑ u ∈ U, weight u) ≤
    c*((∏ z ∈ S, (z:ℚ)/(z-1))-1) - ∑ z ∈ B, (c/z - weight z) := by
  intro c
  let V := U∪B
  let w := fun u : ℕ => weight u
  have vsm (u : ℕ) (h : u ∈ V) : u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S := by
    rcases mem_union.mp h with h | h
    · exact sm u h
    · have p := (pr u (incl h)).1
      exact ⟨p.ne_zero,p.ne_one,fun r hr d => (Nat.prime_dvd_prime_iff_eq hr p).mp d ▸ incl h⟩
  have big {u : ℕ} (h : u ∈ V) : 2622 ≤ u := by
    obtain ⟨hn,ho,all⟩ := vsm u h
    exact ((pr u.minFac (all _ (Nat.minFac_prime ho) (Nat.minFac_dvd u))).2).trans (Nat.minFac_le (Nat.pos_of_ne_zero hn))
  have non {u : ℕ} (h : u ∈ V) : 0 ≤ w u := raw_nonneg (scaled_big (by have := big h; omega))
  have fee {u : ℕ} (h : u ∈ V) : w u ≤ c*(1/u) := by
    have est := xw_le (c:=2622) (by decide) (big h)
    apply (weight_le u).trans
    norm_num [c,raw] at est ⊢
    exact est
  have marked : B ⊆ V := subset_union_right
  have fees : (∑ u ∈ V,w u)+(∑ z ∈ B,(c/z-weight z)) ≤ ∑ u ∈ V,c*(1/u) := by
    let saving := fun u : ℕ => c*(1/u)-w u
    have sub := sum_le_sum_of_subset_of_nonneg (f:=saving) marked (fun i hi _ => sub_nonneg.mpr (fee hi))
    have bes : (∑ u ∈ B,saving u) = ∑ z ∈ B,(c/z-weight z) := by
      apply sum_congr rfl
      intro z hz
      simp [saving,w,div_eq_mul_inv]
    rw [bes,show (∑ u ∈ V,saving u) = (∑ u ∈ V,c*(1/u)) - ∑ u ∈ V,w u from sum_sub_distrib ..] at sub
    linarith
  have one : 1 ∉ V := fun h => (vsm 1 h).2.1 rfl
  have e := smooth_recip S (fun z h => (pr z h).1) (insert 1 V) (fun u h => by
    rcases mem_insert.mp h with rfl | h
    · exact ⟨one_ne_zero,fun r p d => (p.not_dvd_one d).elim⟩
    · exact ⟨(vsm u h).1,(vsm u h).2.2⟩)
  rw [sum_insert one] at e
  norm_num only [Nat.cast_one,div_one] at e
  have e' := mul_le_mul_of_nonneg_left (show (∑ u ∈ V,1/(u:ℚ)) ≤ (∏ z ∈ S,(z:ℚ)/(z-1))-1 by linarith) (show 0 ≤ c by norm_num [c])
  rw [mul_sum] at e'
  have up := sum_le_sum_of_subset_of_nonneg (f:=w) (show U ⊆ V from subset_union_left) (fun i h _ => non h)
  change (∑ u ∈ U,w u) ≤ _
  linarith

theorem not_prime_of_mul {p a b : ℕ} (ha : a ≠ 1) (hb : b ≠ 1) (h : p = a * b) : ¬ p.Prime := by
  rw [h]
  exact Nat.not_prime_mul ha hb

theorem mersenne_small19 {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 2147483647) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 ∨ q = 8191 ∨ q = 131071 ∨ q = 524287 := by
  have hk31 : k < 31 := by
    by_contra h
    have : 2 ^ 31 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  by_cases h17 : k < 17
  · have hq17 : q < 131071 := by
      have : 2 ^ k ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rcases mersenne_small7 hq hk hq17 with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · have hklo : 17 ≤ k := by omega
    interval_cases k
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 87381) (by decide) (by decide) (by omega))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 349525) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 7) (b := 299593) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 1398101) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 47) (b := 178481) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 5592405) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 31) (b := 1082401) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 22369621) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 7) (b := 19173961) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 89478485) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 233) (b := 2304167) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 357913941) (by decide) (by decide) (by omega))

theorem mersenne_bound19 (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287) :
    ∏ q ∈ L, β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 2147483647) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 2147483647), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287) := by
    have hsub : L.filter (fun q => q < 2147483647) ⊆
        ({3, 7, 31, 127, 8191, 131071, 524287} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small19 (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2
      · exact h8
      · exact h17
      · exact h19)
    have e : ∏ q ∈ ({3, 7, 31, 127, 8191, 131071, 524287} : Finset ℕ), β q =
        (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287) := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton]
      ring
    rwa [e] at h
  have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 2147483647), q ∈ L ∧ 2147483647 ≤ q := fun q hq => by
    obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hq
    exact ⟨ha, by omega⟩
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), β q ≤ 536870912 / 536870911 := by
    have hle : ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT q hq).1).2)
    have htb := tail_bound _ _ 2147483647 rfl (by norm_num) (fun q hq => (hmemT q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  have hnnT : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q hq).1).1.le
  have hM : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287) := by
    have h3 : (0 : ℚ) ≤ β 3 := by linarith [h1.1]
    have h7 : (0 : ℚ) ≤ β 7 := by linarith [h1.2.1]
    have h31 : (0 : ℚ) ≤ β 31 := by linarith [h1.2.2.1]
    have h127 : (0 : ℚ) ≤ β 127 := by linarith [h1.2.2.2]
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    have h17' : (0 : ℚ) ≤ β 131071 := by linarith
    have h19' : (0 : ℚ) ≤ β 524287 := by linarith
    positivity
  have hmul := mul_le_mul hsmall htail hnnT hM
  rw [hsplit] at hmul
  linarith

theorem master_adjusted {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (weight u) ≤ D)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287)
    (hfin : 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine nleaf_adjusted (fun z hz => ⟨(hN z hz).1, hNb z hz⟩) D hD1 hD _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1) (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
      have := T3 q (hLP q hqL) h3
      have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
      have := hNb 3 h3N
      omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
      apply hne
      subst hq3'
      have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
      have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
        Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
      interval_cases d <;> omega
    exact ⟨h2, by omega, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    refine mersenne_bound19 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8 h17 h19
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    have b17 : (0:ℚ) ≤ β 131071 := by linarith
    have b19 : (0:ℚ) ≤ β 524287 := by linarith
    positivity
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1048577 / 1048576 := by
    have h2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) :=
    mul_le_mul hT hKr hKr0 (by norm_num)
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  have e2 : 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) *
      ((1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)))) =
      1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) := by ring
  rw [hEq, e2] at hC
  linarith

theorem node_adjusted {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, weight u ≤
        78 / 1000000)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∉ P) :
    False := by
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 607 h607 hd (by norm_num)
  have hA : ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h607
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → q ≠ 607 → 2223 ≤ q := by
    intro q hq e3 e5 e7 e19 e31 e223 e607
    have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), (p + 1) = 16735272960 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), p = 8371401045 := by decide
    rw [e1, e2] at h
    omega
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ 2223 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3; · exact Or.inl e3
      by_cases e5 : r = 5; · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7; · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19; · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      by_cases e607 : r = 607; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e607))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223 e607)))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19422)))) else
      if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19422))) else
      if p = 19 then 20 / 19 * (608 / 607 * (19424 / 19422)) else
      if p = 607 then 608 / 607 * (19424 / 19422) else
      if p = 7 then 8 / 7 * (224 / 223 * (213634 / 213632)) else
      if p = 223 then 224 / 223 * (213634 / 213632) else
      if p = 31 then 32 / 31 * (37634 / 37632) else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19422)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19422))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (19424 / 19422)) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (19424 / 19422) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (213634 / 213632)) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (213634 / 213632) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (37634 / 37632) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 7 → c ≠ 223 → c ≠ 31 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e607 e7 e223 e31 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e7, if_neg e223, if_neg e31,
        if_neg e8191, if_neg e16381, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19; · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607; · subst e607; rw [b607]; norm_num
    by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223; · subst e223; rw [b223]; norm_num
    by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
    by_cases e8191 : p = 8191; · subst e8191; rw [b8191]; norm_num
    by_cases e16381 : p = 16381; · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127; · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e607 e7 e223 e31 e8191 e16381 e127]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine master_adjusted hP hN hK hKr hNb (78 / 1000000)
    (by norm_num) hD E hm T3 β hB ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3; · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5; · subst e5; obtain rfl : p = 19 := T5 p hp hd; rw [b5, b19]; norm_num
    by_cases e19 : c = 19; · subst e19; obtain rfl : p = 607 := T19 p hp hd; rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      have hge : 19423 ≤ p := T607c (hP p hp).1 hd
        (S4b 607 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
        (fun h => by
          have := gap 1213 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
          omega)
      rw [b607]
      exact step_ge (t := 19423) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7; · subst e7; obtain rfl : p = 223 := T7 p hp hd; rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      have hge : 213633 ≤ p := T223y (hP p hp).1 hd
        (S4b 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            omega)
        (fun h => by
          have := gap 1783 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
          omega)
      rw [b223]
      exact step_ge (t := 213633) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      have hge : 37633 ≤ p := T31c (hP p hp).1 hd
        (S4b 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            omega)
        (fun h => by
          have := hs 61 (h ▸ hp) (by norm_num)
          omega)
        (fun h => by
          have := gap 991 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
          omega)
        (fun h => h3967 (h ▸ hp))
      rw [b31]
      exact step_ge (t := 37633) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127; · subst e127; exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e607 e7 e223 e31 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [hβ]; norm_num
  · rw [hβ]; norm_num
  · rw [b3, b7, b31, b127, b8191, hβ 131071, hβ 524287]; norm_num



end Low607B

namespace Low607B
set_option maxRecDepth 12000 in
theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ (by omega)
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1)).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power, h, Nat.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt hp] using hmod)

set_option maxRecDepth 16000 in
theorem cert3477431 : Nat.Prime 3477431 := by
  apply prime_of_cert 3477431 11 [2, 5, 11, 101, 313] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with h | h | h | h | h <;> subst q <;> first | norm_num

set_option maxRecDepth 16000 in
theorem cert24063822521 : Nat.Prime 24063822521 := by
  apply prime_of_cert 24063822521 3 [2, 2, 2, 5, 173, 3477431] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with h | h | h | h | h | h <;> subst q <;> first | exact cert3477431 | norm_num

set_option maxRecDepth 16000 in
theorem cert5197785664537 : Nat.Prime 5197785664537 := by
  apply prime_of_cert 5197785664537 13 [2, 2, 2, 3, 3, 3, 24063822521] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with h | h | h | h | h | h | h <;> subst q <;> first | exact cert24063822521 | norm_num

set_option maxRecDepth 16000 in
theorem cert2016740837840357 : Nat.Prime 2016740837840357 := by
  apply prime_of_cert 2016740837840357 2 [2, 2, 97, 5197785664537] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with h | h | h | h <;> subst q <;> first | exact cert5197785664537 | norm_num

set_option maxRecDepth 16000 in
theorem cert19301855478655894221313 : Nat.Prime 19301855478655894221313 := by
  apply prime_of_cert 19301855478655894221313 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 31, 67, 2016740837840357] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst q <;> first | exact cert2016740837840357 | norm_num

set_option maxRecDepth 16000 in
theorem cert25782919 : Nat.Prime 25782919 := by
  apply prime_of_cert 25782919 3 [2, 3, 7, 7, 87697] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with h | h | h | h | h <;> subst q <;> first | norm_num

set_option maxRecDepth 16000 in
theorem cert375083 : Nat.Prime 375083 := by
  apply prime_of_cert 375083 2 [2, 167, 1123] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with h | h | h <;> subst q <;> first | norm_num

set_option maxRecDepth 16000 in
theorem cert567125497 : Nat.Prime 567125497 := by
  apply prime_of_cert 567125497 5 [2, 2, 2, 3, 3, 3, 7, 375083] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h <;> subst q <;> first | exact cert375083 | norm_num

set_option maxRecDepth 16000 in
theorem cert32206359010364528536290817 : Nat.Prime 32206359010364528536290817 := by
  apply prime_of_cert 32206359010364528536290817 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 17, 31, 907, 25782919, 567125497] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst q <;> first | exact cert25782919 | exact cert567125497 | norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem large_factor :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2^496+1 ∧ q%3=2 ∧ 262144 ≤ q := by
  let W : ℕ := 15624307475317816130204755452289007981717441
  have hW : W ∣ 2^496+1 := by decide
  obtain ⟨q,hp,hd,hm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 W (by decide)
  have seed := hd.trans hW
  refine ⟨q,hp,seed,hm,?_⟩
  by_contra! small
  have ne : q ≠ 2 := by rintro rfl; exact (show ¬2 ∣ W by decide) hd
  have d := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1.mod_32_of_base2 hp ne seed (by decide)
  have pos := hp.two_le
  have repr : q = 96*(q/96)+65 := by omega
  have scan : (List.range 2731).all (fun j => W%(96*j+65) != 0) = true := by decide +kernel
  have hit := List.all_eq_true.mp scan (q/96) (List.mem_range.mpr (by omega))
  rw [←repr] at hit
  simpa [Nat.mod_eq_zero_of_dvd hd] using hit

end Low607B
namespace Low607B
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2


theorem kernel_lower_bound {S : Finset ℕ}
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    ∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z := by
  intro z hz
  have h1le : ∀ w ∈ S, w ∉ ({z} : Finset ℕ) →
      (1 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) := by
    intro w hw _
    have hwq : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast (hadm1 w hw).2
    exact (one_le_div (by linarith)).mpr (by linarith)
  have h0le : ∀ w ∈ ({z} : Finset ℕ),
      (0 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) := by
    intro w hw
    rw [Finset.mem_singleton.mp hw]
    have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
    exact div_nonneg (by positivity) (by linarith)
  have hsub : ∏ w ∈ ({z} : Finset ℕ), (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤
      ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) :=
    Finset.prod_le_prod_of_subset_of_one_le (Finset.singleton_subset_iff.mpr hz) h0le h1le
  rw [Finset.prod_singleton] at hsub
  have hle : ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) ≤ 2101 / 2097 := hsub.trans hadm2
  have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
  have hmul := (div_le_iff₀ (by linarith : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ))).mp hle
  have hlin : 2101 * (S.card : ℚ) + 6299 ≤ 4 * (z : ℚ) := by linarith
  exact_mod_cast hlin



set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
theorem impossible_31 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ p ∈ S, 128 ≤ p ∧ S.card+3 ≤ p)
    (hadm2 : ∏ p ∈ S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q<2100 →
        q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (h607 : 607 ∣ n) (h223 : 223 ∣ n) (hn3967 : ¬3967 ∣ n) (h48 : 48 ≤ padicValNat 2 n)
    (two : 2 ≤ S.card) (phase : padicValNat 2 n % 32 = 16) (fermat : 65537^2 ∣ n)
    (m5953 : 5953 ∈ S) (dv31 : 31 ∣ padicValNat 2 n) : False := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide : 1≤48) h48)
  have hNS : ∀ p ∈ S, p.Prime ∧ 128 ≤ p ∧ S.card+3 ≤ p := fun p hp =>
    ⟨((hS p).mp hp).1,hadm1 p hp⟩
  have hNb := adm_ge_2100 hNS hadm2
  have hY := adm_hY hNS hadm2
  obtain ⟨K,K',P,hP,hK,hKK1,hKr0,E,hmem⟩ := setup7 h hS h2
  have hKr : (K':ℚ)/K ≤ 1+1/(2097*2100) := hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨parent,seed,unique,_,_,_,_,_⟩ := facts hP hK E
  have mem (q : ℕ) (hq : q.Prime) (hd : q ∣ n) (hlt : q<2100) (hne : q≠2) : q ∈ P :=
    (hmem q).mpr ⟨hq,hne,hd,big_notMem hNb hlt⟩
  have m5 := mem 5 (by norm_num) h5 (by decide) (by decide)
  have m19 := mem 19 (by norm_num) h19 (by decide) (by decide)
  have T3 (p : ℕ) (hp : p ∈ P) (hd : 3 ∣ p+1) : p=5 :=
    unique 3 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp 5 m5 hd (by decide)
  have T5 (p : ℕ) (hp : p ∈ P) (hd : 5 ∣ p+1) : p=19 :=
    unique 5 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp 19 m19 hd (by decide)
  have hs (p : ℕ) (hp : p ∈ P) (lt : p<152) : p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 := by
    obtain ⟨prime,ne,d,_⟩ := (hmem p).mp hp
    have listed := small p prime d (lt_trans lt (by decide))
    clear * - listed ne lt
    omega
  have mF : 65537 ∈ S := (hS 65537).mpr ⟨by norm_num,by decide,fermat⟩
  have oddBlock : 2^496+1 ∣ 2^(padicValNat 2 n)+1 := by
    let t := padicValNat 2 n / 32
    have eq : padicValNat 2 n = 16*(2*t+1) := by dsimp [t]; clear * - phase; omega
    have hd := dv31
    rw [eq] at hd
    obtain ⟨k,hk⟩ := (show Nat.Coprime 31 16 by decide).dvd_of_dvd_mul_left hd
    have odd : Odd (31*k) := hk ▸ (show Odd (2*t+1) from ⟨t,rfl⟩)
    have d := Odd.nat_add_dvd_pow_add_pow (2^496) 1 (Nat.odd_mul.mp odd).2
    rw [one_pow,←pow_mul] at d
    rw [eq,hk,←Nat.mul_assoc]
    exact d
  have force (p r : ℕ) (hp : p.Prime) (ne : p≠2) (base : p ∣ 2^496+1) (hr : r.Prime)
      (r2 : r≠2) (rsmall : r<2100) (denied : r ∉ ([2,3,5,7,19,31,223,607]:List ℕ)) (rd : r ∣ p+1) : p∈S := by
    by_contra outside
    have simple := seed p hp ne outside (base.trans oddBlock)
    have qr := parent r hr r2 (big_notMem hNb rsmall) p simple rd
    have low := small r hr ((hmem r).mp qr).2.2.1 rsmall
    apply denied
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using low
  have m251 := force 251969 37 (by norm_num) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have mA := force 19301855478655894221313 37 cert19301855478655894221313 (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have mB := force 32206359010364528536290817 61 cert32206359010364528536290817 (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨q,qp,qseed,q3,qbig⟩ := large_factor
  have mq : q∈S := by
    by_contra outside
    have simple := seed q qp (by clear * - qbig; omega) outside (qseed.trans oddBlock)
    have eq := T3 q simple (by clear * - q3; omega)
    clear * - eq qbig
    omega
  have lower (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 2622 ≤ p := by
    have floor := kernel_lower_bound hadm1 hadm2 p hp
    refine ⟨(hNS p hp).1,?_⟩
    clear * - two floor
    omega
  have pair : ({5953,65537}:Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff,m5953,mF]
  let c : ℚ := 4/3*(7866/7862)
  let rate := c*((∏ p ∈ S,(p:ℚ)/(p-1))-1)-
      (∑ p ∈ ({5953,65537}:Finset ℕ), (c/p-weight p))
  have cap : rate ≤ 78/1000000 := by
    by_cases ge : 7 ≤ S.card
    · have estimate := euler_bound (fun p hp => (hadm1 p hp).2) hadm2
      have gq : (7:ℚ) ≤ S.card := by exact_mod_cast ge
      have smaller : 4/(2097*((S.card:ℚ)+3)) ≤ (4/(2097*10):ℚ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      have bound := mul_le_mul_of_nonneg_left (estimate.trans smaller) (show 0≤c by norm_num [c])
      dsimp only [rate]
      apply le_trans (sub_le_sub_right bound _)
      norm_num [c,weight,raw,scaled,Finset.sum_insert]
    · let L : Finset ℕ := {5953,65537,251969,19301855478655894221313,32206359010364528536290817}
      have inc : L ⊆ S := by simp [L,Finset.insert_subset_iff,m5953,mF,m251,mA,mB]
      have outside : q ∉ L := by
        simp only [L,Finset.mem_insert,Finset.mem_singleton]
        clear * - q3 qbig
        omega
      have eq : S = insert q L := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨mq,inc⟩) (by rw [Finset.card_insert_of_notMem outside,show L.card=5 by decide]; clear * - ge; omega)).symm
      let f (z : ℕ) : ℚ := (z:ℚ)/(z-1)
      have qq : (262144:ℚ) ≤ q := by exact_mod_cast qbig
      have fq : f q ≤ 262144/262143 := by
        apply (div_le_div_iff₀ (by linarith) (by norm_num)).mpr
        linarith
      have non : 0 ≤ ∏ p ∈ L, f p := by
        apply Finset.prod_nonneg
        intro p hp
        have b : (2100:ℚ) ≤ p := by exact_mod_cast hNb p (inc hp)
        apply div_nonneg (by positivity) (by linarith)
      have u : ∏ p ∈ S, f p ≤ 262144/262143 * (∏ p ∈ L, f p) := by
        rw [eq,Finset.prod_insert outside]
        exact mul_le_mul_of_nonneg_right fq non
      have h := mul_le_mul_of_nonneg_left (sub_le_sub_right u 1) (show 0≤c by norm_num [c])
      dsimp only [rate]
      apply le_trans (sub_le_sub_right h _)
      norm_num [c,L,f,weight,raw,scaled,Finset.sum_insert,Finset.prod_insert]
  have sb (U : Finset ℕ) (sm : ∀ u ∈ U, u≠0 ∧ u≠1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) :
      ∑ u ∈ U, weight u ≤ 78/1000000 := (discounted_sum lower pair U sm).trans cap
  exact node_adjusted hP hNS hK hKr hKK1 hNb sb E (le_trans (by decide : 20≤48) h48) T3 T5 hs
    (mem 3 (by norm_num) h3 (by decide) (by decide)) m5 (mem 7 (by norm_num) h7 (by decide) (by decide))
    m19 (mem 31 (by norm_num) h31 (by decide) (by decide)) (mem 223 (by norm_num) h223 (by decide) (by decide))
    (mem 607 (by norm_num) h607 (by decide) (by decide)) (fun hp => hn3967 ((hmem 3967).mp hp).2.2.1)
end Low607B

/-!
# The 4673 step in the 607 family

The 1168 block forces four repeated primes. At 4673 and 65537, retain the
first prime leaf and exclude composite candidates at exponents four and six.
In the 607 path estimate, treat 19423 and 37633 individually. The resulting
necessary weight exceeds 130/1000000. The four forced primes, or the
admissibility bound for five or more primes, give the opposite inequality.

This proof adapts the merged 607-family path lemmas, the Mersenne tail
from sibling H3.R1.H1.R3, and the earlier Fermat-4 calculations of borisgith.
The Cunningham factors at exponent 1168 are verified in Lean.
-/
namespace Low607C
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2
def raw (u : ℕ) : ℚ := if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)

def sharpened (u : ℕ) : ℚ :=
  ((4*(u:ℚ))/(4*u-2)) * (1+raw (64*u))-1

def weight (u : ℕ) : ℚ := if u=4673 ∨ u=65537 then sharpened u else raw u

theorem raw_nonneg {u : ℕ} (h : 3 ≤ u) : 0 ≤ raw u := by
  have b : (3:ℚ) ≤ u := by exact_mod_cast h
  unfold raw; split_ifs <;> apply div_nonneg (by norm_num) <;> linarith

theorem weight_nonneg {u : ℕ} (h : 3 ≤ u) : 0 ≤ weight u := by
  by_cases a : u=4673
  · subst u; norm_num [weight,sharpened,raw]
  by_cases b : u=65537
  · subst u; norm_num [weight,sharpened,raw]
  simpa [weight,a,b] using raw_nonneg h

theorem weight_le (u : ℕ) : weight u ≤ raw u := by
  by_cases a : u=4673
  · subst u; norm_num [weight,sharpened,raw]
  by_cases b : u=65537
  · subst u; norm_num [weight,sharpened,raw]
  simp [weight,a,b]

theorem adjusted_fiber {u : ℕ} (hu : 3 ≤ u) (hm : u%3 ≠ 0) (Q : Finset ℕ)
    (prime : ∀ q ∈ Q, q.Prime)
    (data : ∀ q ∈ Q, (q+1)%3=2 ∧ ∃ k, 1 ≤ k ∧ q+1=2^k*u) :
    ∏ q ∈ Q, (((q:ℚ)+1)/(q-1)) ≤ 1 + weight u := by
  by_cases special : u=4673 ∨ u=65537
  · let t := 4*u-1
    let f (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1)
    have ft : f t = (4*(u:ℚ))/(4*u-2) := by
      rcases special with rfl | rfl <;> norm_num [t,f]
    have ft1 : 1 ≤ f t := by rw [ft]; rcases special with rfl|rfl <;> norm_num
    have scale3 : (64*u)%3 ≠ 0 := by omega
    have tail : ∏ q ∈ Q.erase t, f q ≤ 1+raw (64*u) := by
      apply fiber3 (by omega : 3 ≤ 64*u) scale3
      intro q hq
      obtain ⟨different,inside⟩ := Finset.mem_erase.mp hq
      obtain ⟨phase,k,positive,eq⟩ := data q inside
      refine ⟨phase,?_⟩
      have qp : Nat.Prime (2^k*u-1) := by simpa only [←eq,Nat.add_sub_cancel] using prime q inside
      have neq : 2^k*u-1 ≠ 4*u-1 := by rwa [←eq,Nat.add_sub_cancel]
      have ge : 6<k := by
        by_contra! small
        clear * - qp neq positive small special
        rcases special with rfl|rfl <;> interval_cases k <;> try norm_num at qp <;> try norm_num at neq
      refine ⟨k-6,by omega,?_⟩
      change q+1=2^(k-6)*(2^6*u)
      rwa [←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel ge.le]
    have full : ∏ q ∈ Q, f q ≤ f t*(1+raw (64*u)) := by
      by_cases present : t ∈ Q
      · rw [←Finset.mul_prod_erase _ _ present]
        exact mul_le_mul_of_nonneg_left tail (zero_le_one.trans ft1)
      · rw [Finset.erase_eq_of_notMem present] at tail
        have pos : 0≤1+raw (64*u) := by linarith [raw_nonneg (show 3≤64*u by omega)]
        exact tail.trans (le_mul_of_one_le_left pos ft1)
    rw [ft] at full
    change ∏ q ∈ Q, f q ≤ _
    rw [weight,if_pos special,sharpened]
    linarith only [full]
  · rw [weight,if_neg special]
    exact fiber3 hu hm Q data

lemma euler_bound {S : Finset ℕ} (adm : ∀ z ∈ S, S.card+3 ≤ z)
    (hX : (∏ z ∈ S, ((z:ℚ)+1)/(z-2-(S.card:ℚ))) ≤ 2101/2097) :
    (∏ z ∈ S, (z:ℚ)/(z-1)) - 1 ≤ 4/(2097*((S.card:ℚ)+3)) := by
  let k : ℚ := S.card+3
  let g := fun z : ℕ => k/((z:ℚ)-2-S.card)
  have ck : 1 ≤ k := by dsimp [k]; have := Nat.cast_nonneg (α:=ℚ) S.card; linarith
  have pos (z : ℕ) (hz : z ∈ S) : 0 < (z:ℚ)-2-S.card := by
    have zz : (S.card:ℚ)+3 ≤ z := by exact_mod_cast adm z hz
    linarith
  have idg {z : ℕ} (hz : z ∈ S) : 1+g z = ((z:ℚ)+1)/(z-2-S.card) := by
    dsimp [g,k]; field_simp [(pos z hz).ne']; ring
  have ref := prod_one_add_mul_le S g (1/k) (by positivity) (by rw [div_le_one (by positivity)]; exact ck)
    (fun z hz => div_nonneg (by positivity) (pos z hz).le)
  have upper : ∏ z ∈ S, (z:ℚ)/(z-1) ≤ ∏ z ∈ S, (1+1/k*g z) := by
    apply prod_le_prod
    · intro z hz; exact div_nonneg (by positivity) (by have := pos z hz; have := Nat.cast_nonneg (α:=ℚ) S.card; linarith)
    · intro z hz
      have h := pos z hz
      have h' : (0:ℚ)<z-1 := by have := Nat.cast_nonneg (α:=ℚ) S.card; linarith
      have e : 1/k*g z = 1/((z:ℚ)-2-S.card) := by dsimp [g]; field_simp
      rw [e,show (z:ℚ)/(z-1) = 1+1/(z-1) by field_simp; ring]
      apply add_le_add_right
      apply one_div_le_one_div_of_le h
      have := Nat.cast_nonneg (α:=ℚ) S.card
      linarith
  rw [prod_congr rfl (fun _ h => idg h)] at ref
  have kp : (0:ℚ) ≤ 1/k := by positivity
  have zz := mul_le_mul_of_nonneg_left (sub_le_sub_right hX 1) kp
  change _ ≤ 4/(2097*k)
  have norm : 1/k*((2101:ℚ)/2097-1) = 4/(2097*k) := by ring
  linarith only [upper,ref,zz,norm]

theorem nleaf_adjusted {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (weight u) ≤ D)
    (L : Finset ℕ)
    (prime : ∀ q ∈ L, q.Prime)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 / (1 - D) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨h2, _, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2) :=
    ⟨_, rfl⟩
  rw [← hU]
  have h3 : ∀ u ∈ U, 3 ≤ u ∧ u % 3 ≠ 0 ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    rw [hU] at hu'
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, hk, he⟩ := hu q hq
    obtain ⟨h2, _, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    have hr : ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N := fun r hr hrd =>
      hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
    refine ⟨by omega, fun h30 => ?_, h0, hne1, hr⟩
    have := (hN 3 (hr 3 (by norm_num) (Nat.dvd_of_mod_eq_zero h30))).2
    omega
  have hx0 : ∀ u ∈ U, (0 : ℚ) ≤ (weight u) := fun u hu' => weight_nonneg (h3 u hu').1
  refine (Finset.prod_le_prod (g := fun u : ℕ => 1 + (weight u))
    (fun u _ => Finset.prod_nonneg fun x hx => ?_) (fun u hu' => ?_)).trans ?_
  · obtain ⟨h2, _, _, _⟩ := hL x (Finset.mem_filter.mp hx).1
    have hx1 : 1 ≤ x := by omega
    have hx1q : (1 : ℚ) ≤ x := by exact_mod_cast hx1
    exact div_nonneg (by linarith) (by linarith)
  · exact adjusted_fiber (h3 u hu').1 (h3 u hu').2.1 _ (fun q hq => prime q (Finset.mem_filter.mp hq).1) (fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0, hodd, hk, he⟩ := hu q hqL
      exact ⟨(hL q hqL).2.1, _, hk, by rw [← hqu]; exact he⟩)
  have hσ := hD U (fun u hu' => (h3 u hu').2.2)
  have hL1 := one_sub_sum_mul_prod_le U (fun u : ℕ => (weight u)) hx0
  have hP0 : (0 : ℚ) ≤ ∏ u ∈ U, (1 + (weight u)) :=
    Finset.prod_nonneg fun u hu' => by linarith [hx0 u hu']
  rw [le_div_iff₀ (by linarith)]
  have hcmp : (1 : ℚ) - D ≤ 1 - ∑ u ∈ U, (weight u) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hcmp hP0]

lemma discounted_sum {S B : Finset ℕ} (pr : ∀ z ∈ S, z.Prime ∧ 2622 ≤ z)
    (incl : B ⊆ S) (U : Finset ℕ)
    (sm : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) :
    let c : ℚ := 4/3*(7866/7862)
    (∑ u ∈ U, weight u) ≤
    c*((∏ z ∈ S, (z:ℚ)/(z-1))-1) - ∑ z ∈ B, (c/z - weight z) := by
  intro c
  let V := U∪B
  let w := fun u : ℕ => weight u
  have vsm (u : ℕ) (h : u ∈ V) : u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S := by
    rcases mem_union.mp h with h | h
    · exact sm u h
    · have p := (pr u (incl h)).1
      exact ⟨p.ne_zero,p.ne_one,fun r hr d => (Nat.prime_dvd_prime_iff_eq hr p).mp d ▸ incl h⟩
  have big {u : ℕ} (h : u ∈ V) : 2622 ≤ u := by
    obtain ⟨hn,ho,all⟩ := vsm u h
    exact ((pr u.minFac (all _ (Nat.minFac_prime ho) (Nat.minFac_dvd u))).2).trans (Nat.minFac_le (Nat.pos_of_ne_zero hn))
  have non {u : ℕ} (h : u ∈ V) : 0 ≤ w u := weight_nonneg (by have := big h; omega)
  have fee {u : ℕ} (h : u ∈ V) : w u ≤ c*(1/u) := by
    have est := xw_le (c:=2622) (by decide) (big h)
    apply (weight_le u).trans
    norm_num [c,raw] at est ⊢
    exact est
  have marked : B ⊆ V := subset_union_right
  have fees : (∑ u ∈ V,w u)+(∑ z ∈ B,(c/z-weight z)) ≤ ∑ u ∈ V,c*(1/u) := by
    let saving := fun u : ℕ => c*(1/u)-w u
    have sub := sum_le_sum_of_subset_of_nonneg (f:=saving) marked (fun i hi _ => sub_nonneg.mpr (fee hi))
    have bes : (∑ u ∈ B,saving u) = ∑ z ∈ B,(c/z-weight z) := by
      apply sum_congr rfl
      intro z hz
      simp [saving,w,div_eq_mul_inv]
    rw [bes,show (∑ u ∈ V,saving u) = (∑ u ∈ V,c*(1/u)) - ∑ u ∈ V,w u from sum_sub_distrib ..] at sub
    linarith
  have one : 1 ∉ V := fun h => (vsm 1 h).2.1 rfl
  have e := smooth_recip S (fun z h => (pr z h).1) (insert 1 V) (fun u h => by
    rcases mem_insert.mp h with rfl | h
    · exact ⟨one_ne_zero,fun r p d => (p.not_dvd_one d).elim⟩
    · exact ⟨(vsm u h).1,(vsm u h).2.2⟩)
  rw [sum_insert one] at e
  norm_num only [Nat.cast_one,div_one] at e
  have e' := mul_le_mul_of_nonneg_left (show (∑ u ∈ V,1/(u:ℚ)) ≤ (∏ z ∈ S,(z:ℚ)/(z-1))-1 by linarith) (show 0 ≤ c by norm_num [c])
  rw [mul_sum] at e'
  have up := sum_le_sum_of_subset_of_nonneg (f:=w) (show U ⊆ V from subset_union_left) (fun i h _ => non h)
  change (∑ u ∈ U,w u) ≤ _
  linarith

theorem not_prime_of_mul {p a b : ℕ} (ha : a ≠ 1) (hb : b ≠ 1) (h : p = a * b) : ¬ p.Prime := by
  rw [h]
  exact Nat.not_prime_mul ha hb

theorem mersenne_small19 {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 2147483647) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 ∨ q = 8191 ∨ q = 131071 ∨ q = 524287 := by
  have hk31 : k < 31 := by
    by_contra h
    have : 2 ^ 31 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  by_cases h17 : k < 17
  · have hq17 : q < 131071 := by
      have : 2 ^ k ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rcases mersenne_small7 hq hk hq17 with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · have hklo : 17 ≤ k := by omega
    interval_cases k
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 87381) (by decide) (by decide) (by omega))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 349525) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 7) (b := 299593) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 1398101) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 47) (b := 178481) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 5592405) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 31) (b := 1082401) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 22369621) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 7) (b := 19173961) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 89478485) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 233) (b := 2304167) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 357913941) (by decide) (by decide) (by omega))

theorem mersenne_bound19 (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287) :
    ∏ q ∈ L, β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 2147483647) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 2147483647), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287) := by
    have hsub : L.filter (fun q => q < 2147483647) ⊆
        ({3, 7, 31, 127, 8191, 131071, 524287} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small19 (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2
      · exact h8
      · exact h17
      · exact h19)
    have e : ∏ q ∈ ({3, 7, 31, 127, 8191, 131071, 524287} : Finset ℕ), β q =
        (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287) := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton]
      ring
    rwa [e] at h
  have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 2147483647), q ∈ L ∧ 2147483647 ≤ q := fun q hq => by
    obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hq
    exact ⟨ha, by omega⟩
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), β q ≤ 536870912 / 536870911 := by
    have hle : ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT q hq).1).2)
    have htb := tail_bound _ _ 2147483647 rfl (by norm_num) (fun q hq => (hmemT q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  have hnnT : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q hq).1).1.le
  have hM : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287) := by
    have h3 : (0 : ℚ) ≤ β 3 := by linarith [h1.1]
    have h7 : (0 : ℚ) ≤ β 7 := by linarith [h1.2.1]
    have h31 : (0 : ℚ) ≤ β 31 := by linarith [h1.2.2.1]
    have h127 : (0 : ℚ) ≤ β 127 := by linarith [h1.2.2.2]
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    have h17' : (0 : ℚ) ≤ β 131071 := by linarith
    have h19' : (0 : ℚ) ≤ β 524287 := by linarith
    positivity
  have hmul := mul_le_mul hsmall htail hnnT hM
  rw [hsplit] at hmul
  linarith

theorem master_adjusted {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (weight u) ≤ D)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287)
    (hfin : 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine nleaf_adjusted (fun z hz => ⟨(hN z hz).1, hNb z hz⟩) D hD1 hD _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1) (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
      have := T3 q (hLP q hqL) h3
      have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
      have := hNb 3 h3N
      omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
      apply hne
      subst hq3'
      have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
      have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
        Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
      interval_cases d <;> omega
    exact ⟨h2, by omega, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    refine mersenne_bound19 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8 h17 h19
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    have b17 : (0:ℚ) ≤ β 131071 := by linarith
    have b19 : (0:ℚ) ≤ β 524287 := by linarith
    positivity
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1048577 / 1048576 := by
    have h2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) :=
    mul_le_mul hT hKr hKr0 (by norm_num)
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  have e2 : 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) *
      ((1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)))) =
      1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) := by ring
  rw [hEq, e2] at hC
  linarith

theorem child_eight {p c : ℕ} (hc : c=19423 ∨ c=37633) (hp : p.Prime)
    (d : c ∣ p+1) (no3 : ¬3 ∣ p+1) : 8*c-1 ≤ p := by
  obtain ⟨k,eq⟩ := d
  by_contra! small
  have pv : p=c*k-1 := by omega
  have pp : (c*k-1).Prime := pv ▸ hp
  rw [eq] at no3
  rcases hc with rfl | rfl
  · have cap : k≤7 := by omega
    interval_cases k <;> try norm_num at pp <;> try norm_num at no3
  · have cap : k≤7 := by omega
    interval_cases k <;> try norm_num at pp <;> try norm_num at no3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem window607 (k : ℕ) (lo : 33 ≤ k) (hi : k ≤ 52) :
    ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r<53 ∧ r∣k ∧ r≠223 ∧ r≠607 := by
  let L : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 37, 41, 43, 47]
  have good : L.all (fun r => decide (r.Prime ∧ r≠2 ∧ r<53 ∧ r≠223 ∧ r≠607)) = true := by decide +kernel
  have scan : (List.range' 33 20).all (fun t => L.any (fun r => t%r==0)) = true := by decide +kernel
  have mem : k ∈ List.range' 33 20 := List.mem_range'.mpr ⟨k-33,by omega,by omega⟩
  obtain ⟨r,rin,d⟩ := List.any_eq_true.mp (List.all_eq_true.mp scan _ mem)
  obtain ⟨rp,n2,lt,n223,n607⟩ := of_decide_eq_true (List.all_eq_true.mp good _ rin)
  exact ⟨r,rp,n2,lt,Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp d),n223,n607⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem window31 (k : ℕ) (lo : 1215 ≤ k) (hi : k ≤ 1612) :
    ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r<1613 ∧ r∣k ∧ r≠223 ∧ r≠607 := by
  let L : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 79, 83, 89, 97, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609]
  have good : L.all (fun r => decide (r.Prime ∧ r≠2 ∧ r<1613 ∧ r≠223 ∧ r≠607)) = true := by decide +kernel
  have scan : (List.range' 1215 398).all (fun t => L.any (fun r => t%r==0)) = true := by decide +kernel
  have mem : k ∈ List.range' 1215 398 := List.mem_range'.mpr ⟨k-1215,by omega,by omega⟩
  obtain ⟨r,rin,d⟩ := List.any_eq_true.mp (List.all_eq_true.mp scan _ mem)
  obtain ⟨rp,n2,lt,n223,n607⟩ := of_decide_eq_true (List.all_eq_true.mp good _ rin)
  exact ⟨r,rp,n2,lt,Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp d),n223,n607⟩


set_option maxHeartbeats 1800000 in
theorem node_adjusted {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, weight u ≤
        130 / 1000000)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∉ P) :
    False := by
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 607 h607 hd (by norm_num)
  have hA : ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h607
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → q ≠ 607 → 2223 ≤ q := by
    intro q hq e3 e5 e7 e19 e31 e223 e607
    have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), (p + 1) = 16735272960 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), p = 8371401045 := by decide
    rw [e1, e2] at h
    omega
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ 2223 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3; · exact Or.inl e3
      by_cases e5 : r = 5; · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7; · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19; · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      by_cases e607 : r = 607; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e607))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223 e607)))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382))))) else
      if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382)))) else
      if p = 19 then 20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382))) else
      if p = 607 then 608 / 607 * (19424 / 19423 * (155384 / 155382)) else
      if p = 7 then 8 / 7 * (224 / 223 * (213634 / 213632)) else
      if p = 223 then 224 / 223 * (213634 / 213632) else
      if p = 31 then 32 / 31 * (50001 / 49999) else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 19423 then 19424/19423*(155384/155382) else
      if p = 37633 then 37634/37633*(301064/301062) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382))))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382)))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382))) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (19424 / 19423 * (155384 / 155382)) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (213634 / 213632)) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (213634 / 213632) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (50001 / 49999) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b19423 : β 19423 = 19424/19423*(155384/155382) := by rw [hβ]; norm_num
  have b37633 : β 37633 = 37634/37633*(301064/301062) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 7 → c ≠ 223 → c ≠ 31 → c ≠ 8191 → c ≠ 16381 → c ≠ 19423 → c ≠ 37633 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e607 e7 e223 e31 e8191 e16381 e19423 e37633 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e7, if_neg e223, if_neg e31,
        if_neg e8191, if_neg e16381, if_neg e19423, if_neg e37633, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19; · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607; · subst e607; rw [b607]; norm_num
    by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223; · subst e223; rw [b223]; norm_num
    by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
    by_cases e8191 : p = 8191; · subst e8191; rw [b8191]; norm_num
    by_cases e16381 : p = 16381; · subst e16381; rw [b16381]; norm_num
    by_cases e19423 : p = 19423; · subst e19423; rw [b19423]; norm_num
    by_cases e37633 : p = 37633; · subst e37633; rw [b37633]; norm_num
    by_cases e127 : p = 127; · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e607 e7 e223 e31 e8191 e16381 e19423 e37633 e127]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine master_adjusted hP hN hK hKr hNb (130 / 1000000)
    (by norm_num) hD E hm T3 β hB ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3; · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5; · subst e5; obtain rfl : p = 19 := T5 p hp hd; rw [b5, b19]; norm_num
    by_cases e19 : c = 19; · subst e19; obtain rfl : p = 607 := T19 p hp hd; rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      have hge : 19423 ≤ p := T607c (hP p hp).1 hd
        (S4b 607 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
        (fun h => by
          have := gap 1213 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
          omega)
      by_cases eqp : p=19423
      · subst p; rw [b607,b19423]; norm_num
      · have stronger : 32000 ≤ p := by
          by_contra! lt
          obtain ⟨k,eq⟩ := hd
          have range : 33 ≤ k ∧ k ≤ 52 := by clear * - eq lt eqp hge; omega
          obtain ⟨r,rp,r2,rl,rd,_⟩ := window607 k range.1 range.2
          have rp1 : r ∣ p+1 := eq ▸ rd.trans (dvd_mul_left k 607)
          have mn := hmin r rp r2 (big_notMem hNb (lt_trans rl (by decide))) rp1
          clear * - mn rl
          omega
        rw [b607]
        exact step_ge (t:=32000) (by norm_num) stronger (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7; · subst e7; obtain rfl : p = 223 := T7 p hp hd; rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      have hge : 213633 ≤ p := T223y (hP p hp).1 hd
        (S4b 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            omega)
        (fun h => by
          have := gap 1783 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
          omega)
      rw [b223]
      exact step_ge (t := 213633) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      have hge : 37633 ≤ p := T31c (hP p hp).1 hd
        (S4b 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            omega)
        (fun h => by
          have := hs 61 (h ▸ hp) (by norm_num)
          omega)
        (fun h => by
          have := gap 991 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
          omega)
        (fun h => h3967 (h ▸ hp))
      by_cases eqp : p=37633
      · subst p; rw [b31,b37633]; norm_num
      · have stronger : 50000 ≤ p := by
          by_contra! lt
          obtain ⟨k,eq⟩ := hd
          have range : 1215 ≤ k ∧ k ≤ 1612 := by clear * - eq lt eqp hge; omega
          obtain ⟨r,rp,r2,rl,rd,r223,r607⟩ := window31 k range.1 range.2
          have rp1 : r ∣ p+1 := eq ▸ rd.trans (dvd_mul_left k 31)
          have out := big_notMem hNb (lt_trans rl (by decide))
          have rP := S1 r rp r2 out p hp rp1
          have mn := hmin r rp r2 out rp1
          have n31 : r≠31 := by
            rintro rfl
            have sq : 31*31 ∣ p+1 := eq ▸ (Nat.mul_dvd_mul_left 31 rd)
            exact S4b 31 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp sq
          have wide := gap r rP (by clear * - mn; omega) (by clear * - mn; omega)
            (by clear * - mn; omega) (by clear * - mn; omega) n31 r223 r607
          clear * - wide rl
          omega
        rw [b31]
        exact step_ge (t:=50000) (by norm_num) stronger (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e19423 : c = 19423
    · subst e19423
      have bound := child_eight (Or.inl rfl) (hP p hp).1 hd (by
        intro three
        have eq := T3 p hp three
        subst p
        norm_num at hd)
      rw [b19423]
      exact step_ge (t:=155383) (by norm_num) bound (hB p hp).2 (by norm_num)
    by_cases e37633 : c = 37633
    · subst e37633
      have bound := child_eight (Or.inr rfl) (hP p hp).1 hd (by
        intro three
        have eq := T3 p hp three
        subst p
        norm_num at hd)
      rw [b37633]
      exact step_ge (t:=301063) (by norm_num) bound (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127; · subst e127; exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e607 e7 e223 e31 e8191 e16381 e19423 e37633 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [hβ]; norm_num
  · rw [hβ]; norm_num
  · rw [b3, b7, b31, b127, b8191, hβ 131071, hβ 524287]; norm_num




end Low607C

namespace Low607C
set_option maxRecDepth 12000 in
theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ (by omega)
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1)).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power, h, Nat.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt hp] using hmod)



set_option maxRecDepth 12000 in
theorem large_seed_prime : Nat.Prime 1137948235396559809 := by
  apply prime_of_cert 1137948235396559809 19 [2,2,2,2,2,2,3,13,73,349,206203,86783] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h <;> subst q <;> norm_num

-- The Cunningham table, base 2+, exponent 1168, gives W as a divisor.
-- Divisibility and the small-factor sieve are checked below. Primality of W is unnecessary.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem fourth_seed :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2^1168+1 ∧ q%3=2 ∧ 262144 ≤ q := by
  let W : ℕ := 789688536844684328364305871688941510968356033000351798926398711362886984174316007313175568806316100993
  have hW : W ∣ 2^1168+1 := by decide
  obtain ⟨q,hp,hd,hm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 W (by decide)
  have seed := hd.trans hW
  refine ⟨q,hp,seed,hm,?_⟩
  by_contra! small
  have qt : 2 < q := by
    have := hp.two_le
    by_contra! le
    obtain rfl : q=2 := by omega
    exact (show ¬2 ∣ W by decide) hd
  have d := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1.mod_32_of_base2 hp (by omega) seed (by decide)
  change 32 ∣ q-1 at d
  have repr : q = 96 * (q/96) + 65 := by omega
  have sieve : (List.range 2731).all (fun j => W % (96*j+65) != 0) = true := by decide
  have hit := List.all_eq_true.mp sieve (q/96) (List.mem_range.mpr (by omega))
  rw [← repr] at hit
  simpa [Nat.mod_eq_zero_of_dvd hd] using hit


end Low607C

namespace Low607C
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2


theorem kernel_lower_bound {S : Finset ℕ}
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    ∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z := by
  intro z hz
  have h1le : ∀ w ∈ S, w ∉ ({z} : Finset ℕ) →
      (1 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) := by
    intro w hw _
    have hwq : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast (hadm1 w hw).2
    exact (one_le_div (by linarith)).mpr (by linarith)
  have h0le : ∀ w ∈ ({z} : Finset ℕ),
      (0 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) := by
    intro w hw
    rw [Finset.mem_singleton.mp hw]
    have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
    exact div_nonneg (by positivity) (by linarith)
  have hsub : ∏ w ∈ ({z} : Finset ℕ), (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤
      ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) :=
    Finset.prod_le_prod_of_subset_of_one_le (Finset.singleton_subset_iff.mpr hz) h0le h1le
  rw [Finset.prod_singleton] at hsub
  have hle : ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) ≤ 2101 / 2097 := hsub.trans hadm2
  have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
  have hmul := (div_le_iff₀ (by linarith : (0 : ℚ) < (z : ℚ) - 2 - (S.card : ℚ))).mp hle
  have hlin : 2101 * (S.card : ℚ) + 6299 ≤ 4 * (z : ℚ) := by linarith
  exact_mod_cast hlin



set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
theorem impossible_73 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ p ∈ S, 128 ≤ p ∧ S.card+3 ≤ p)
    (hadm2 : ∏ p ∈ S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q<2100 →
        q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (h607 : 607 ∣ n) (h223 : 223 ∣ n) (hn3967 : ¬3967 ∣ n) (h48 : 48 ≤ padicValNat 2 n)
    (two : 2 ≤ S.card) (phase : padicValNat 2 n % 32 = 16) (fermat : 65537^2 ∣ n)
    (m4673 : 4673 ∈ S) (dv73 : 73 ∣ padicValNat 2 n) : False := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide : 1≤48) h48)
  have hNS : ∀ p ∈ S, p.Prime ∧ 128 ≤ p ∧ S.card+3 ≤ p := fun p hp =>
    ⟨((hS p).mp hp).1,hadm1 p hp⟩
  have hNb := adm_ge_2100 hNS hadm2
  have hY := adm_hY hNS hadm2
  obtain ⟨K,K',P,hP,hK,hKK1,hKr0,E,hmem⟩ := setup7 h hS h2
  have hKr : (K':ℚ)/K ≤ 1+1/(2097*2100) := hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨parent,seed,unique,_,_,_,_,_⟩ := facts hP hK E
  have mem (q : ℕ) (hq : q.Prime) (hd : q ∣ n) (hlt : q<2100) (hne : q≠2) : q ∈ P :=
    (hmem q).mpr ⟨hq,hne,hd,big_notMem hNb hlt⟩
  have m5 := mem 5 (by norm_num) h5 (by decide) (by decide)
  have m19 := mem 19 (by norm_num) h19 (by decide) (by decide)
  have T3 (p : ℕ) (hp : p ∈ P) (hd : 3 ∣ p+1) : p=5 :=
    unique 3 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp 5 m5 hd (by decide)
  have T5 (p : ℕ) (hp : p ∈ P) (hd : 5 ∣ p+1) : p=19 :=
    unique 5 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp 19 m19 hd (by decide)
  have hs (p : ℕ) (hp : p ∈ P) (lt : p<152) : p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 := by
    obtain ⟨prime,ne,d,_⟩ := (hmem p).mp hp
    have listed := small p prime d (lt_trans lt (by decide))
    clear * - listed ne lt
    omega
  have mF : 65537 ∈ S := (hS 65537).mpr ⟨by norm_num,by decide,fermat⟩
  have oddBlock : 2^1168+1 ∣ 2^(padicValNat 2 n)+1 := by
    let t := padicValNat 2 n / 32
    have eq : padicValNat 2 n = 16*(2*t+1) := by dsimp [t]; clear * - phase; omega
    have hd := dv73
    rw [eq] at hd
    obtain ⟨k,hk⟩ := (show Nat.Coprime 73 16 by decide).dvd_of_dvd_mul_left hd
    have odd : Odd (73*k) := hk ▸ (show Odd (2*t+1) from ⟨t,rfl⟩)
    have d := Odd.nat_add_dvd_pow_add_pow (2^1168) 1 (Nat.odd_mul.mp odd).2
    rw [one_pow,←pow_mul] at d
    rw [eq,hk,←Nat.mul_assoc]
    exact d
  have mA : 1137948235396559809 ∈ S := by
    by_contra outside
    have simple := seed _ large_seed_prime (by decide) outside
      ((by decide : 1137948235396559809 ∣ 2^1168+1).trans oddBlock)
    have bad := T5 _ simple (by decide)
    norm_num at bad
  obtain ⟨q,qp,qseed,q3,qbig⟩ := fourth_seed
  have mq : q∈S := by
    by_contra outside
    have simple := seed q qp (by clear * - qbig; omega) outside (qseed.trans oddBlock)
    have eq := T3 q simple (by clear * - q3; omega)
    clear * - eq qbig
    omega
  have lower (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 2622 ≤ p := by
    have floor := kernel_lower_bound hadm1 hadm2 p hp
    refine ⟨(hNS p hp).1,?_⟩
    clear * - two floor
    omega
  have pair : ({4673,65537}:Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff,m4673,mF]
  let c : ℚ := 4/3*(7866/7862)
  let rate := c*((∏ p ∈ S,(p:ℚ)/(p-1))-1)-
      (∑ p ∈ ({4673,65537}:Finset ℕ), (c/p-weight p))
  have cap : rate ≤ 130/1000000 := by
    by_cases ge : 5 ≤ S.card
    · have estimate := euler_bound (fun p hp => (hadm1 p hp).2) hadm2
      have gq : (5:ℚ) ≤ S.card := by exact_mod_cast ge
      have smaller : 4/(2097*((S.card:ℚ)+3)) ≤ (4/(2097*8):ℚ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      have bound := mul_le_mul_of_nonneg_left (estimate.trans smaller) (show 0≤c by norm_num [c])
      dsimp only [rate]
      apply le_trans (sub_le_sub_right bound _)
      norm_num [c,weight,sharpened,raw,Finset.sum_insert]
    · let L : Finset ℕ := {4673,65537,1137948235396559809}
      have inc : L ⊆ S := by simp [L,Finset.insert_subset_iff,m4673,mF,mA]
      have outside : q ∉ L := by
        simp only [L,Finset.mem_insert,Finset.mem_singleton]
        clear * - q3 qbig
        omega
      have eq : S = insert q L := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨mq,inc⟩) (by rw [Finset.card_insert_of_notMem outside,show L.card=3 by decide]; clear * - ge; omega)).symm
      let f (z : ℕ) : ℚ := (z:ℚ)/(z-1)
      have qq : (262144:ℚ) ≤ q := by exact_mod_cast qbig
      have fq : f q ≤ 262144/262143 := by
        apply (div_le_div_iff₀ (by linarith) (by norm_num)).mpr
        linarith
      have non : 0 ≤ ∏ p ∈ L, f p := by
        apply Finset.prod_nonneg
        intro p hp
        have b : (2100:ℚ) ≤ p := by exact_mod_cast hNb p (inc hp)
        apply div_nonneg (by positivity) (by linarith)
      have u : ∏ p ∈ S, f p ≤ 262144/262143 * (∏ p ∈ L, f p) := by
        rw [eq,Finset.prod_insert outside]
        exact mul_le_mul_of_nonneg_right fq non
      have h := mul_le_mul_of_nonneg_left (sub_le_sub_right u 1) (show 0≤c by norm_num [c])
      dsimp only [rate]
      apply le_trans (sub_le_sub_right h _)
      norm_num [c,L,f,weight,sharpened,raw,Finset.sum_insert,Finset.prod_insert]
  have sb (U : Finset ℕ) (sm : ∀ u ∈ U, u≠0 ∧ u≠1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) :
      ∑ u ∈ U, weight u ≤ 130/1000000 := (discounted_sum lower pair U sm).trans cap
  exact node_adjusted hP hNS hK hKr hKK1 hNb sb E (le_trans (by decide : 20≤48) h48) T3 T5 hs
    (mem 3 (by norm_num) h3 (by decide) (by decide)) m5 (mem 7 (by norm_num) h7 (by decide) (by decide))
    m19 (mem 31 (by norm_num) h31 (by decide) (by decide)) (mem 223 (by norm_num) h223 (by decide) (by decide))
    (mem 607 (by norm_num) h607 (by decide) (by decide)) (fun hp => hn3967 ((hmem 3967).mp hp).2.2.1)
end Low607C

/-!
# Excluding a support made up of small high binary suppliers

For each support prime below 500000 other than 65537, the hypothesis gives
a binary divisor at least 6000. Its residue modulo 64 and a modular power
test leave a finite list. The necessary power condition uses that a/16 is
odd and prime to 3 and 7, as observed in the earlier H4 desk note 332645.

For fixed odd part u, check the first eight binary exponents. Retain every
possible prime successor and bound the remaining geometric tail. For each
cardinality from 3 to 15, a finite affine majorant charges these weights
against the admissibility budget; the surplus table is checked in Lean.
Smooth odd parts which are not single primes account for at most 1/5000000.
The combined upper bound contradicts the 130/1000000 path inequality.

The 607 path estimates are adapted from the checked parent reduction.
All modular, numerical and finite-table certificates use kernel evaluation.
-/

namespace Pure607
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2


def raw (u : ℕ) : ℚ := if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)
def wheel : ℕ := 20832554441869718052627855920402874457268652856889007473404900784018145718728624430191587286316088572148631389379309284743016940885980871887083026597753881317772605885038331625282052311121306792193540483321703645630071776168885357126715023250865563442766366180331200980711247645589424056809053468323906745795726223468483433625259000887411959197323973613488345031913058775358684690576146066276875058596100236112260054944287636530
def front (u : ℕ) : Finset ℕ := ((Finset.Icc 1 8).image (fun k : ℕ => 2^k*u-1)).filter
  (fun q => (q+1)%3=2 ∧ Nat.gcd q wheel=1)
def factor (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1)
def refined (u : ℕ) : ℚ := (∏ q ∈ front u, factor q)*(1+raw (256*u))-1
def weight (u : ℕ) : ℚ := if 6000≤u ∧ u<500000 then min (raw u) (refined u) else raw u

set_option maxRecDepth 32000 in
theorem wheel_dvd : wheel ∣ Nat.factorial 1021 := by decide +kernel

theorem prime_wheel {p : ℕ} (hp : p.Prime) (lo : 1021<p) : Nat.gcd p wheel=1 :=
  hp.coprime_iff_not_dvd.mpr (fun d => (not_le_of_gt lo) (hp.dvd_factorial.mp (d.trans wheel_dvd)))

theorem raw_nonnegative {u : ℕ} (hu : 3≤u) : 0≤raw u := by
  have uq : (3:ℚ) ≤ u := by exact_mod_cast hu
  unfold raw; split_ifs <;> apply div_nonneg (by norm_num) <;> linarith

theorem one_factor {p : ℕ} (b : 2 ≤ p) : 1 ≤ factor p := by
  have q : (2:ℚ) ≤ p := by exact_mod_cast b
  apply (one_le_div (by linarith : (0:ℚ)<p-1)).mpr; linarith

theorem front_size {u q : ℕ} (hu : 3 ≤ u) (mem : q ∈ front u) : 2 ≤ q := by
  obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp mem).1
  have pow : 1 ≤ 2^k := Nat.one_le_pow _ _ (by decide)
  have ge := Nat.le_mul_of_pos_left u (show 0<2^k by omega)
  omega

theorem weight_nonnegative {u : ℕ} (hu : 3≤u) : 0 ≤ weight u := by
  unfold weight; split_ifs
  · apply le_min (raw_nonnegative hu)
    have a : 1 ≤ ∏ q ∈ front u, factor q := Finset.one_le_prod (fun q h => one_factor (front_size hu h))
    have b := raw_nonnegative (show 3 ≤ 256*u by omega)
    unfold refined
    nlinarith [mul_nonneg (zero_le_one.trans a) b]
  · exact raw_nonnegative hu

theorem weight_le (u : ℕ) : weight u ≤ raw u := by
  unfold weight; split_ifs
  · exact min_le_left _ _
  · rfl

theorem fiber {u : ℕ} (hu : 3 ≤ u) (mod : u%3≠0) (Q : Finset ℕ)
    (prime : ∀ q ∈ Q, q.Prime)
    (data : ∀ q ∈ Q, (q+1)%3=2 ∧ ∃ k, 1≤k ∧ q+1=2^k*u) :
    ∏ q ∈ Q, (((q:ℚ)+1)/(q-1)) ≤ 1+weight u := by
  have old : ∏ q ∈ Q, factor q ≤ 1+raw u := fiber3 hu mod Q data
  by_cases cut : 6000≤u ∧ u<500000
  · suffices strong : ∏ q ∈ Q,factor q ≤ 1+refined u by
      change ∏ q ∈ Q,factor q ≤ 1+weight u
      rw [weight,if_pos cut,add_min]
      exact le_min old strong
    let A := Q.filter (fun q => q∈front u)
    let B := Q.filter (fun q => q∉front u)
    have tail : ∏ q ∈ B,factor q ≤ 1+raw (256*u) := by
      apply fiber3 (show 3≤256*u by omega) (show (256*u)%3≠0 by omega)
      intro q hq
      obtain ⟨inside,out⟩ := Finset.mem_filter.mp hq
      obtain ⟨res,k,pos,eq⟩ := data q inside
      refine ⟨res,?_⟩
      have ge : 9≤k := by
        by_contra! le
        apply out
        apply Finset.mem_filter.mpr
        have high : 1021<q := by
          have hh := Nat.le_mul_of_pos_left u (show 0<2^k by positivity)
          omega
        refine ⟨Finset.mem_image.mpr ⟨k,Finset.mem_Icc.mpr ⟨pos,by omega⟩,?_⟩,
          res,prime_wheel (prime q inside) high⟩
        omega
      refine ⟨k-8,by omega,?_⟩
      change q+1=2^(k-8)*(2^8*u)
      rwa [←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel (by omega : 8≤k)]
    have sub : A ⊆ front u := fun q h => (Finset.mem_filter.mp h).2
    have hd : ∏ q ∈ A,factor q ≤ ∏ q ∈ front u,factor q :=
      Finset.prod_le_prod_of_subset_of_one_le sub (fun q h => zero_le_one.trans (one_factor (front_size hu (sub h))))
        (fun q h _ => one_factor (front_size hu h))
    have hb : 0 ≤ ∏ q ∈ B,factor q := Finset.prod_nonneg (fun q h =>
      zero_le_one.trans (one_factor (prime q (Finset.mem_filter.mp h).1).two_le))
    have hf : 0 ≤ ∏ q ∈ front u,factor q := Finset.prod_nonneg (fun q h => zero_le_one.trans (one_factor (front_size hu h)))
    have bound := mul_le_mul hd tail hb hf
    have joined : (∏ q ∈ A,factor q)*(∏ q ∈ B,factor q)=∏ q ∈ Q,factor q :=
      Finset.prod_filter_mul_prod_filter_not Q (fun q => q∈front u) factor
    rw [joined] at bound
    unfold refined
    linarith only [bound]
  · simpa only [weight,if_neg cut,factor] using old

end Pure607

namespace Pure607
def kernelMod : ℕ := 2^20 * 3^12 * 7^8
def exponentProbe (p : ℕ) := (p-1)/(Nat.gcd (p-1) kernelMod)

def powerResidue (z m : ℕ) : ℕ → ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun b _ t => (if b then z*(t*t) else t*t)%m)

theorem residue_cast (z m e : ℕ) : (powerResidue z m e : ZMod m) = (z:ZMod m)^e := by
  induction e using Nat.binaryRec with
  | zero => simp [powerResidue,Nat.binaryRec_zero,ZMod.natCast_mod]
  | bit b n ih =>
    unfold powerResidue
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m)*(1 % m))%m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    change (((if b then z*(powerResidue z m n*powerResidue z m n)
      else powerResidue z m n*powerResidue z m n)%m:ℕ):ZMod m) = (z:ZMod m)^n.bit b
    rw [ZMod.natCast_mod]
    cases b <;> simp [Nat.bit,two_mul,pow_add,ih,mul_comm,pow_mul,pow_two]



def screened (p : ℕ) : Bool :=
  decide (6000 ≤ p ∧ p < 500000 ∧ p≠65537) && (Nat.gcd p wheel == 1) &&
    ((exponentProbe p)%2 == 0 || powerResidue 2 p (16*exponentProbe p) == p-1)

set_option maxHeartbeats 1000000 in
theorem passes {a p : ℕ} (hp : p.Prime) (lo : 6000 ≤ p) (hi : p < 500000) (ne : p≠65537)
    (phase : a%32=16) (n3 : ¬3 ∣ a) (n7 : ¬7 ∣ a) (root : p ∣ 2^a+1) :
    screened p = true := by
  letI : Fact p.Prime := ⟨hp⟩
  have wheelPass := prime_wheel hp (by omega)
  simp only [screened,decide_eq_true (show 6000≤p ∧ p<500000 ∧ p≠65537 from ⟨lo,hi,ne⟩),
    Bool.true_and,wheelPass,beq_self_eq_true]
  by_cases even : exponentProbe p%2=0
  · simp [even]
  · suffices val : powerResidue 2 p (16*exponentProbe p) = p-1 by simp [val]
    let t := a/16
    let u := exponentProbe p
    have split : a=16*t := by dsimp [t]; omega
    have ot : Odd t := ⟨a/32,by dsimp [t]; omega⟩
    have ou : Odd u := by apply Nat.odd_iff.mpr; change exponentProbe p%2=1; omega
    have cp (d : ℕ) (prime : d.Prime) (nd : ¬ d∣t) : t.Coprime d := (prime.coprime_iff_not_dvd.mpr nd).symm
    have c2 := cp 2 Nat.prime_two (by clear * - ot; obtain ⟨v,h⟩ := ot; omega)
    have tdiv : t ∣ a := split ▸ dvd_mul_left t 16
    have c3 := cp 3 (by norm_num) (fun h => n3 (h.trans tdiv))
    have c7 := cp 7 (by norm_num) (fun h => n7 (h.trans tdiv))
    have cop : t.Coprime kernelMod := ((c2.pow_right 20).mul_right (c3.pow_right 12)).mul_right (c7.pow_right 8)
    have peq : p-1 = Nat.gcd (p-1) kernelMod * u := by
      dsimp [u,exponentProbe]
      exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left (p-1) kernelMod)).symm
    obtain ⟨j,jh⟩ := Nat.gcd_dvd_right (p-1) kernelMod
    have E : 16*u*kernelMod=(p-1)*(16*j) := by
      calc 16*u*kernelMod = 16*u*(Nat.gcd (p-1) kernelMod*j) := congrArg (16*u*·) jh
           _ = (Nat.gcd (p-1) kernelMod*u)*(16*j) := by ring
           _ = _ := by rw [←peq]
    let x : ZMod p := (2:ZMod p)^(16*u)
    have nz := High607.two_nonzero (p:=p) (by omega)
    have full : x^kernelMod=1 := by
      dsimp [x]; rw [←pow_mul,E,pow_mul,ZMod.pow_card_sub_one_eq_one nz,one_pow]
    have et : 16*u*t=a*u := by rw [split]; ring
    have neg : x^t = -1 := by
      dsimp [x]; rw [←pow_mul,et,pow_mul,High607.root_power root,ou.neg_one_pow]
    have Ym : (-x)^t=1 := by rw [ot.neg_pow,neg]; simp
    have YC : (-x)^kernelMod=1 := by rw [(by decide : Even kernelMod).neg_pow,full]
    have d := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one Ym) (orderOf_dvd_of_pow_eq_one YC)
    rw [show t.gcd kernelMod=1 from cop] at d
    have e := orderOf_eq_one_iff.mp (Nat.dvd_one.mp d)
    have xneg : x = -1 := by linear_combination -e
    have eqCast : (powerResidue 2 p (16*u) : ZMod p) = ((p-1:ℕ):ZMod p) := by
      rw [residue_cast,Nat.cast_sub (by omega : 1≤p),ZMod.natCast_self,Nat.cast_one,zero_sub]
      exact xneg
    have modEq := (ZMod.natCast_eq_natCast_iff' _ _ _).mp eqCast
    have lowPower : ∀ n, powerResidue 2 p n < p := by
      intro n
      induction n using Nat.binaryRec with
      | zero => simp [powerResidue,Nat.binaryRec_zero,Nat.mod_lt _ hp.pos]
      | bit b n ih =>
        unfold powerResidue
        rw [Nat.binaryRec_eq b n (Or.inl (by
          change ((1%p)*(1%p))%p=1%p
          simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
        exact Nat.mod_lt _ hp.pos
    rw [Nat.mod_eq_of_lt (lowPower _),Nat.mod_eq_of_lt (by omega : p-1<p)] at modEq
    exact modEq
end Pure607

namespace Pure607
open Finset
def rows : List (ℕ × ℕ) := [(6977,374),(7873,32417),(12161,215),(14657,9240),(15937,63078),(19841,132),(28097,1483),(29633,4307),(35521,147),(36161,73),(36929,283),(42689,245),(44417,59),(45377,230),(47681,55),(48449,54),(51329,2639),(53441,49),(60737,558),(61121,43),(63809,41),(64577,525),(65921,40),(67073,7610),(67777,999),(70529,37),(74177,36),(77377,12992),(78017,1636),(78593,431),(80833,65),(82241,32),(85313,123),(88001,30),(88897,59),(93761,5694),(97729,10446),(98369,106),(99137,6410),(100673,4993),(102593,102),(103553,1535),(104513,5183),(106433,1273),(107201,25),(110017,48),(110273,24),(113537,23),(114113,4405),(119489,22),(120641,281),(129089,21),(130241,3860),(131777,20),(134081,3749),(136769,77),(139457,916),(142529,896),(144577,469),(144961,36),(146369,18),(147073,1736),(147137,18),(149441,227),(149953,1702),(150401,226),(150721,1694),(152897,3339),(153281,17),(155201,219),(158657,1002),(159233,3157),(161921,210),(162881,16),(165569,63),(171713,16),(172097,742),(177217,30),(177473,720),(179393,59),(187073,683),(188801,2663),(190529,14),(192833,14),(195137,14),(197441,14),(201281,13),(201473,3116),(202817,52),(203969,52),(204353,13),(207041,164),(208577,50),(208961,13),(212801,2362),(213953,13),(214849,1188),(215297,13),(216641,157),(217409,12),(220673,189),(225217,301),(227393,562),(230017,23),(231041,12),(231809,45),(233921,12),(236609,12),(238529,11),(239297,534),(240257,532),(246017,519),(250049,11),(251201,11),(251969,11),(252737,134),(257857,21),(258113,11),(259009,3942),(263489,10),(264577,3800),(265729,4724),(266177,10),(267521,10),(267713,1878),(269441,1982),(273473,1981),(273857,1864),(276673,19),(276929,10),(278849,10),(280769,10),(281153,10),(281921,1783),(287681,10),(287873,471),(290113,72),(290369,9),(292673,9),(292801,4501),(299969,35),(302273,526),(308801,9),(310721,109),(315521,1692),(316097,1591),(319169,9),(324161,105),(335681,1498),(336577,16),(337217,8),(339649,2960),(342593,8),(343489,3655),(346433,121),(347969,390),(348353,30),(350657,1434),(351041,1521),(352193,8),(354881,8),(357569,357),(360257,355),(361409,8),(361793,94),(362177,8),(363841,58),(364993,58),(365249,8),(366593,1819),(366721,185),(368513,368),(370241,92),(372353,91),(375233,1777),(376001,91),(381761,7),(383297,354),(384577,14),(384641,89),(387137,330),(388481,7),(391873,54),(394817,27),(396353,1347),(402881,7),(404161,13),(407489,7),(409153,13),(409217,1305),(414721,13),(416513,7),(421313,7),(423233,80),(423617,1205),(424001,7),(424577,375),(424769,7),(427073,7),(427457,372),(429953,25),(432577,2324),(432961,734),(435649,12),(438401,1218),(438721,12),(446273,76),(448193,1192),(449153,285),(449921,6),(450113,1395),(453569,23),(455489,23),(460673,345),(465089,6),(467009,6),(471617,337),(476737,2109),(478273,44),(480449,22),(488513,6),(491201,1087),(495617,1093)]
def slopeNum : ℕ → ℕ
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 24
  | 7 => 22
  | 8 => 21
  | 9 => 19
  | 10 => 20
  | 11 => 23
  | 12 => 22
  | 13 => 21
  | 14 => 22
  | 15 => 30
  | _ => 0
def allowanceNum : ℕ → ℕ
  | 3 => 32417000
  | 4 => 12992000
  | 5 => 10446000
  | 6 => 4389248
  | 7 => 4190662
  | 8 => 3712051
  | 9 => 3416749
  | 10 => 2920640
  | 11 => 2670000
  | 12 => 2670000
  | 13 => 2670000
  | 14 => 2670000
  | 15 => 2670000
  | _ => 0
def extras : ℕ → List (ℕ × ℕ)
  | 3 => [(15937,30661000)]
  | 4 => [(7873,19425000),(15937,50086000)]
  | 5 => [(7873,21971000),(15937,52632000),(77377,2546000)]
  | 6 => [(7873,564312),(15937,45128584),(77377,5810952),(97729,3846400)]
  | 7 => [(7873,250764),(15937,45075188),(67073,138896),(77377,5957794),(97729,4004012)]
  | 8 => [(15937,44862278),(67073,453445),(77377,6294190),(97729,4370042),(99137,367621),(265729,142612)]
  | 9 => [(15937,45345055),(67073,793429),(77377,6628237),(97729,4696013),(99137,693149),(265729,449211),(292801,305536)]
  | 10 => [(15937,43830840),(67073,812300),(77377,6710680),(97729,4864620),(99137,866420),(259009,17500),(265729,824880),(292801,692360)]
  | 11 => [(15937,40186952),(67073,138336),(77377,6159874),(97729,4480744),(99137,491549),(259009,28758),(265729,842199),(292801,731232),(343489,47543)]
  | 12 => [(15937,39683274),(67073,18974),(77377,6056398),(97729,4398846),(99137,410806),(265729,812078),(292801,703918),(343489,24238)]
  | 13 => [(15937,39305142),(77377,5978801),(97729,4337397),(99137,350243),(265729,789485),(292801,683413),(343489,6778)]
  | 14 => [(15937,36917016),(77377,5487544),(97729,3948484),(265729,646484),(292801,553614)]
  | 15 => [(15937,26488410),(77377,3341660),(97729,2249580),(265729,21740)]
  | _ => []

def cost (k p : ℕ) : ℚ := ((k:ℚ)+3)/((p:ℚ)-2-k)
def slope (k : ℕ) : ℚ := slopeNum k/1000
def allowance (k : ℕ) : ℚ := allowanceNum k/1000000000000
def extra (k p : ℕ) : ℚ := ∑ row ∈ (extras k).toFinset, if p=row.1 then (row.2:ℚ)/1000000000000 else 0
def excessTotal (k : ℕ) : ℚ := ∑ row ∈ (extras k).toFinset, (row.2:ℚ)/1000000000000

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
theorem contains_all : (List.range 79).all (fun block =>
    (List.range' (block*100) 100).all (fun j =>
      !screened (64*j+1) || rows.any (fun row => row.1 == 64*j+1))) = true := by decide +kernel

theorem in_rows {p a : ℕ} (hp : p.Prime) (lo : 6000 ≤ p) (hi : p < 500000) (ne : p≠65537)
    (mod : 64 ∣ p-1) (phase : a%32=16) (n3 : ¬3∣a) (n7 : ¬7∣a) (root : p ∣ 2^a+1) :
    ∃ v, (p,v) ∈ rows := by
  have valid := passes hp lo hi ne phase n3 n7 root
  obtain ⟨j,eq⟩ := mod
  have repr : p=64*j+1 := by omega
  have block := List.all_eq_true.mp contains_all (j/100) (List.mem_range.mpr (by omega))
  have m : j ∈ List.range' (j/100*100) 100 := List.mem_range'.mpr ⟨j%100,by omega,by omega⟩
  have z := List.all_eq_true.mp block j m
  rw [←repr,valid] at z
  have any : rows.any (fun row => row.1 == p) = true := by simpa using z
  obtain ⟨⟨u,v⟩,mem,e⟩ := List.any_eq_true.mp any
  have h : u=p := beq_iff_eq.mp e
  exact ⟨v,h ▸ mem⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
theorem checked_weights :
    rows.all (fun row => decide (weight row.1 ≤ (row.2:ℚ)/1000000000)) = true := by decide +kernel

set_option maxRecDepth 32000 in
theorem fixed_weight : weight 65537 ≤ 7789/1000000000 := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
theorem dual_rows : (List.range' 3 13).all (fun k => rows.all (fun row =>
    decide (cost k row.1 + cost k 65537 ≤ 4/2097 →
      (row.2:ℚ)/1000000000 ≤ slope k * cost k row.1 + allowance k + extra k row.1))) = true := by
  decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
theorem dual_total : (List.range' 3 13).all (fun k => decide (
    (2670/1000000000:ℚ) ≤ allowance k ∧
    7789/1000000000 + slope k*(4/2097 - cost k 65537) +
    ((k:ℚ)-1)*allowance k + excessTotal k + 1/5000000 ≤ 127769/1000000000)) = true := by decide +kernel

theorem extra_nonnegative (k u : ℕ) : 0 ≤ extra k u := by
  apply Finset.sum_nonneg
  intro x _
  split_ifs <;> positivity

theorem sum_extra (k : ℕ) (T : Finset ℕ) : ∑ p ∈ T, extra k p ≤ excessTotal k := by
  simp only [extra,excessTotal]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro row _
  by_cases h : row.1 ∈ T <;> simp [h] <;> positivity

end Pure607

namespace Pure607
open Finset

theorem sum_prices {S : Finset ℕ} {k : ℕ} (count : S.card=k)
    (adm : ∀ p ∈ S,k+3 ≤ p)
    (prod : ∏ p ∈ S, (((p:ℚ)+1)/((p:ℚ)-2-k)) ≤ 2101/2097) :
    ∑ p ∈ S,cost k p ≤ 4/2097 := by
  have den (p : ℕ) (hp : p∈S) : 0<(p:ℚ)-2-k := by
    have b : (k:ℚ)+3≤p := by exact_mod_cast adm p hp
    linarith
  have non (p : ℕ) (hp : p∈S) : 0≤cost k p := div_nonneg (by positivity) (den p hp).le
  have lower (T : Finset ℕ) (sub : T ⊆ S) :
      1+∑ p ∈ T,cost k p ≤ ∏ p ∈ T,(1+cost k p) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T out ih =>
      have ⟨mem,ss⟩ := Finset.insert_subset_iff.mp sub
      have ind := ih ss
      have prod1 := Finset.one_le_prod (f:=fun q => 1+cost k q) (fun q h => by linarith [non q (ss h)])
      rw [Finset.sum_insert out,Finset.prod_insert out]
      nlinarith only [ind,mul_nonneg (non p mem) (sub_nonneg.mpr prod1)]
  have eq : ∏ p ∈ S,(1+cost k p) = ∏ p ∈ S,(((p:ℚ)+1)/((p:ℚ)-2-k)) := by
    apply Finset.prod_congr rfl
    intro p hp
    dsimp [cost]
    field_simp [(den p hp).ne']; ring
  have h := (lower S (Finset.Subset.refl _)).trans (eq.le.trans prod)
  linarith

theorem reciprocal_gap (S : Finset ℕ) (large : ∀ p ∈ S, 3 ≤ p) :
    (1-∑ p ∈ S,1/(p:ℚ))*(∏ p ∈ S,(p:ℚ)/(p-1)) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p T out ih =>
    have lb : (3:ℚ)≤p := by exact_mod_cast large p (Finset.mem_insert_self _ _)
    have dp : 0<(p:ℚ)-1 := by linarith
    have pp : 0<(p:ℚ) := by linarith
    have smaller (q : ℕ) (hq : q∈T) : 3≤q := large q (Finset.mem_insert_of_mem hq)
    have pos : 0 ≤ ∏ q ∈ T,(q:ℚ)/(q-1) := by
      apply Finset.prod_nonneg
      intro q h
      have b : (3:ℚ) ≤ q := by exact_mod_cast smaller q h
      exact div_nonneg (by positivity) (by linarith)
    have s : 0 ≤ ∑ q ∈ T,1/(q:ℚ) := Finset.sum_nonneg (fun q _ => by positivity)
    have id : (1-1/(p:ℚ))*(p/(p-1))=1 := by field_simp <;> ring
    rw [Finset.sum_insert out,Finset.prod_insert out]
    calc
      _ ≤ ((1-∑ q ∈ T,1/(q:ℚ))*(1-1/(p:ℚ)))*((p/(p-1))*∏ q ∈ T,(q:ℚ)/(q-1)) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (div_nonneg pp.le dp.le) pos)
        nlinarith only [mul_nonneg s (show (0:ℚ)≤1/p by positivity)]
      _ = (1-∑ q ∈ T,1/(q:ℚ))*(∏ q ∈ T,(q:ℚ)/(q-1)) := by
        rw [show ∀ x y : ℚ, (x*(1-1/(p:ℚ)))*((p/(p-1))*y)=x*y from fun x y => by
          calc _ = (x*y)*((1-1/(p:ℚ))*(p/(p-1))) := by ring
               _ = _ := by rw [id,mul_one]]
      _ ≤ _ := ih smaller

theorem mixed_error (S : Finset ℕ) (three : 3≤S.card)
    (adm : ∀ z ∈ S,S.card+3 ≤ z)
    (prod : ∏ p ∈ S,(((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097) :
    let c : ℚ := 4/3*(7866/7862)
    c*((∏ z ∈ S,(z:ℚ)/(z-1))-1-∑ z ∈ S,1/(z:ℚ)) ≤ 1/5000000 := by
  intro c
  let E := ∏ z ∈ S,(z:ℚ)/(z-1)
  let s := ∑ z ∈ S,1/(z:ℚ)
  have big (z : ℕ) (hz : z∈S) : 3≤z := by have := adm z hz; omega
  have pos : 1≤E := Finset.one_le_prod (fun p hp => by
    have b : (3:ℚ)≤p := by exact_mod_cast big p hp
    exact (one_le_div (by linarith)).mpr (by linarith))
  have gap : (1-s)*E≤1 := reciprocal_gap S big
  have eb := High607.euler_bound adm prod
  have kq : (3:ℚ)≤S.card := by exact_mod_cast three
  have t : E-1 ≤ 4/(2097*6:ℚ) := eb.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
  change c*(E-1-s) ≤ _
  by_cases small : s ≤ E-1
  · have hs : 0 ≤ s := Finset.sum_nonneg (fun i _ => by positivity)
    have sq := mul_le_mul t (small.trans t) hs (by norm_num : (0:ℚ)≤4/(2097*6))
    have rest : E-1-s ≤ (4/(2097*6:ℚ))^2 := by nlinarith only [gap,sq]
    exact (mul_le_mul_of_nonneg_left rest (by norm_num [c])).trans (by norm_num [c])
  · have hn : E-1-s≤0 := by linarith
    exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num [c]) hn).trans (by norm_num)

set_option maxHeartbeats 1800000 in
theorem aggregate {S : Finset ℕ} {a : ℕ} (ad : ∀ p ∈ S,128≤p ∧ S.card+3≤p)
    (prod : ∏ p ∈ S,(((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (range : 3≤S.card ∧ S.card≤15) (fermat : 65537∈S)
    (props : ∀ p ∈ S, p≠65537 → p<500000 → p.Prime ∧ 6000≤p ∧ p ∣ 2^a+1 ∧ 64∣p-1)
    (phase : a%32=16) (n3 : ¬3∣a) (n7 : ¬7∣a) :
    weight 65537 + (∑ p ∈ S.erase 65537, weight p) + 1/5000000 ≤ 127769/1000000000 := by
  let k := S.card
  have kmem : k ∈ List.range' 3 13 := List.mem_range'.mpr ⟨k-3,by dsimp [k]; omega,by dsimp [k]; omega⟩
  obtain ⟨base,total⟩ := of_decide_eq_true (List.all_eq_true.mp dual_total k kmem)
  have prices := sum_prices (S:=S) (k:=k) rfl (fun p hp => (ad p hp).2) prod
  have poscost (p : ℕ) (hp : p∈S) : 0≤cost k p := by
    have b : (k:ℚ)+3 ≤ p := by exact_mod_cast (ad p hp).2
    apply div_nonneg (by positivity) (by linarith)
  have mus : 0 ≤ slope k := by dsimp [slope]; positivity
  have each (p : ℕ) (inT : p∈S.erase 65537) : weight p ≤ slope k*cost k p + allowance k + extra k p := by
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp inT
    by_cases lt : p<500000
    · obtain ⟨hp,low,root,m⟩ := props p mem ne lt
      obtain ⟨v,row⟩ := in_rows hp low lt ne m phase n3 n7 root
      have weightBound := of_decide_eq_true (List.all_eq_true.mp checked_weights (p,v) row)
      have line := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp dual_rows k kmem) (p,v) row)
      have sub : ({p,65537}:Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff,mem,fermat]
      have e := (Finset.sum_le_sum_of_subset_of_nonneg (f:=cost k) sub (fun i hi _ => poscost i hi)).trans prices
      rw [Finset.sum_insert (show p ∉ ({65537}:Finset ℕ) by simp [ne]),Finset.sum_singleton] at e
      exact weightBound.trans (line e)
    · have lower : (500000:ℚ) ≤ p := by exact_mod_cast Nat.le_of_not_gt lt
      have rate : raw p ≤ 2670/1000000000 := by
        unfold raw
        split_ifs <;> apply (div_le_iff₀ (by linarith)).mpr <;> linarith
      have h := (weight_le p).trans (rate.trans base)
      linarith only [h,extra_nonnegative k p,mul_nonneg mus (poscost p mem)]
  have sum := Finset.sum_le_sum each
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum] at sum
  have pc := Finset.add_sum_erase (f:=cost k) _ fermat
  have pc' : ∑ p ∈ S.erase 65537,cost k p ≤ 4/2097-cost k 65537 := by linarith only [prices,pc]
  have tc : ((S.erase 65537).card:ℚ) = (k:ℚ)-1 := by
    rw [Finset.card_erase_of_mem fermat,Nat.cast_sub (by omega : 1≤S.card),Nat.cast_one]
  rw [tc] at sum
  linarith only [sum,total,fixed_weight,mul_le_mul_of_nonneg_left pc' mus,sum_extra k (S.erase 65537)]

end Pure607

namespace Pure607
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2
open High607 (mersenne_bound19 child_eight window607 window31)
theorem nleaf_adjusted {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, ((weight u)) ≤ D)
    (L : Finset ℕ)
    (prime : ∀ q ∈ L, q.Prime)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 / (1 - D) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨h2, _, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2) :=
    ⟨_, rfl⟩
  rw [← hU]
  have h3 : ∀ u ∈ U, 3 ≤ u ∧ u % 3 ≠ 0 ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    rw [hU] at hu'
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, hk, he⟩ := hu q hq
    obtain ⟨h2, _, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    have hr : ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N := fun r hr hrd =>
      hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
    refine ⟨by omega, fun h30 => ?_, h0, hne1, hr⟩
    have := (hN 3 (hr 3 (by norm_num) (Nat.dvd_of_mod_eq_zero h30))).2
    omega
  have hx0 : ∀ u ∈ U, (0 : ℚ) ≤ ((weight u)) := fun u hu' => weight_nonnegative (h3 u hu').1
  refine (Finset.prod_le_prod (g := fun u : ℕ => 1 + ((weight u)))
    (fun u _ => Finset.prod_nonneg fun x hx => ?_) (fun u hu' => ?_)).trans ?_
  · obtain ⟨h2, _, _, _⟩ := hL x (Finset.mem_filter.mp hx).1
    have hx1 : 1 ≤ x := by omega
    have hx1q : (1 : ℚ) ≤ x := by exact_mod_cast hx1
    exact div_nonneg (by linarith) (by linarith)
  · exact fiber (h3 u hu').1 (h3 u hu').2.1 _ (fun q hq => prime q (Finset.mem_filter.mp hq).1) (fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0, hodd, hk, he⟩ := hu q hqL
      exact ⟨(hL q hqL).2.1, _, hk, by rw [← hqu]; exact he⟩)
  have hσ := hD U (fun u hu' => (h3 u hu').2.2)
  have hL1 := one_sub_sum_mul_prod_le U (fun u : ℕ => ((weight u))) hx0
  have hP0 : (0 : ℚ) ≤ ∏ u ∈ U, (1 + ((weight u))) :=
    Finset.prod_nonneg fun u hu' => by linarith [hx0 u hu']
  rw [le_div_iff₀ (by linarith)]
  have hcmp : (1 : ℚ) - D ≤ 1 - ∑ u ∈ U, ((weight u)) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hcmp hP0]

lemma discounted_sum {S B : Finset ℕ} (pr : ∀ z ∈ S, z.Prime ∧ 2622 ≤ z)
    (incl : B ⊆ S) (U : Finset ℕ)
    (sm : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) :
    let c : ℚ := 4/3*(7866/7862)
    (∑ u ∈ U, (weight u)) ≤
    c*((∏ z ∈ S, (z:ℚ)/(z-1))-1) - ∑ z ∈ B, (c/z - (weight z)) := by
  intro c
  let V := U∪B
  let w := fun u : ℕ => (weight u)
  have vsm (u : ℕ) (h : u ∈ V) : u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S := by
    rcases mem_union.mp h with h | h
    · exact sm u h
    · have p := (pr u (incl h)).1
      exact ⟨p.ne_zero,p.ne_one,fun r hr d => (Nat.prime_dvd_prime_iff_eq hr p).mp d ▸ incl h⟩
  have big {u : ℕ} (h : u ∈ V) : 2622 ≤ u := by
    obtain ⟨hn,ho,all⟩ := vsm u h
    exact ((pr u.minFac (all _ (Nat.minFac_prime ho) (Nat.minFac_dvd u))).2).trans (Nat.minFac_le (Nat.pos_of_ne_zero hn))
  have non {u : ℕ} (h : u ∈ V) : 0 ≤ w u := weight_nonnegative (by have := big h; omega)
  have fee {u : ℕ} (h : u ∈ V) : w u ≤ c*(1/u) := by
    have est := xw_le (c:=2622) (by decide) (big h)
    apply (weight_le u).trans
    norm_num [c,raw] at est ⊢
    exact est
  have marked : B ⊆ V := subset_union_right
  have fees : (∑ u ∈ V,w u)+(∑ z ∈ B,(c/z-(weight z))) ≤ ∑ u ∈ V,c*(1/u) := by
    let saving := fun u : ℕ => c*(1/u)-w u
    have sub := sum_le_sum_of_subset_of_nonneg (f:=saving) marked (fun i hi _ => sub_nonneg.mpr (fee hi))
    have bes : (∑ u ∈ B,saving u) = ∑ z ∈ B,(c/z-(weight z)) := by
      apply sum_congr rfl
      intro z hz
      simp [saving,w,div_eq_mul_inv]
    rw [bes,show (∑ u ∈ V,saving u) = (∑ u ∈ V,c*(1/u)) - ∑ u ∈ V,w u from sum_sub_distrib ..] at sub
    linarith
  have one : 1 ∉ V := fun h => (vsm 1 h).2.1 rfl
  have e := smooth_recip S (fun z h => (pr z h).1) (insert 1 V) (fun u h => by
    rcases mem_insert.mp h with rfl | h
    · exact ⟨one_ne_zero,fun r p d => (p.not_dvd_one d).elim⟩
    · exact ⟨(vsm u h).1,(vsm u h).2.2⟩)
  rw [sum_insert one] at e
  norm_num only [Nat.cast_one,div_one] at e
  have e' := mul_le_mul_of_nonneg_left (show (∑ u ∈ V,1/(u:ℚ)) ≤ (∏ z ∈ S,(z:ℚ)/(z-1))-1 by linarith) (show 0 ≤ c by norm_num [c])
  rw [mul_sum] at e'
  have up := sum_le_sum_of_subset_of_nonneg (f:=w) (show U ⊆ V from subset_union_left) (fun i h _ => non h)
  change (∑ u ∈ U,w u) ≤ _
  linarith

theorem master_adjusted {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, ((weight u)) ≤ D)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287)
    (hfin : 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine nleaf_adjusted (fun z hz => ⟨(hN z hz).1, hNb z hz⟩) D hD1 hD _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1) (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
      have := T3 q (hLP q hqL) h3
      have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
      have := hNb 3 h3N
      omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
      apply hne
      subst hq3'
      have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
      have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
        Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
      interval_cases d <;> omega
    exact ⟨h2, by omega, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    refine mersenne_bound19 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8 h17 h19
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    have b17 : (0:ℚ) ≤ β 131071 := by linarith
    have b19 : (0:ℚ) ≤ β 524287 := by linarith
    positivity
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1048577 / 1048576 := by
    have h2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) :=
    mul_le_mul hT hKr hKr0 (by norm_num)
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  have e2 : 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) *
      ((1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)))) =
      1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) := by ring
  rw [hEq, e2] at hC
  linarith

theorem node_adjusted {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (weight u) ≤
        130 / 1000000)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h607 : 607 ∈ P) (h3967 : 3967 ∉ P) :
    False := by
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T19 : ∀ p ∈ P, 19 ∣ p + 1 → p = 607 := fun p hp hd =>
    S2 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 607 h607 hd (by norm_num)
  have hA : ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h607
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → q ≠ 607 → 2223 ≤ q := by
    intro q hq e3 e5 e7 e19 e31 e223 e607
    have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), (p + 1) = 16735272960 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607} : Finset ℕ), p = 8371401045 := by decide
    rw [e1, e2] at h
    omega
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ 2223 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3; · exact Or.inl e3
      by_cases e5 : r = 5; · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7; · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19; · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      by_cases e607 : r = 607; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e607))))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223 e607)))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382))))) else
      if p = 5 then 6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382)))) else
      if p = 19 then 20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382))) else
      if p = 607 then 608 / 607 * (19424 / 19423 * (155384 / 155382)) else
      if p = 7 then 8 / 7 * (224 / 223 * (213634 / 213632)) else
      if p = 223 then 224 / 223 * (213634 / 213632) else
      if p = 31 then 32 / 31 * (50001 / 49999) else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 19423 then 19424/19423*(155384/155382) else
      if p = 37633 then 37634/37633*(301064/301062) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382))))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382)))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (608 / 607 * (19424 / 19423 * (155384 / 155382))) := by rw [hβ]; norm_num
  have b607 : β 607 = 608 / 607 * (19424 / 19423 * (155384 / 155382)) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (213634 / 213632)) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (213634 / 213632) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (50001 / 49999) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have b19423 : β 19423 = 19424/19423*(155384/155382) := by rw [hβ]; norm_num
  have b37633 : β 37633 = 37634/37633*(301064/301062) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 607 → c ≠ 7 → c ≠ 223 → c ≠ 31 → c ≠ 8191 → c ≠ 16381 → c ≠ 19423 → c ≠ 37633 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e607 e7 e223 e31 e8191 e16381 e19423 e37633 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e607, if_neg e7, if_neg e223, if_neg e31,
        if_neg e8191, if_neg e16381, if_neg e19423, if_neg e37633, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19; · subst e19; rw [b19]; norm_num
    by_cases e607 : p = 607; · subst e607; rw [b607]; norm_num
    by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223; · subst e223; rw [b223]; norm_num
    by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
    by_cases e8191 : p = 8191; · subst e8191; rw [b8191]; norm_num
    by_cases e16381 : p = 16381; · subst e16381; rw [b16381]; norm_num
    by_cases e19423 : p = 19423; · subst e19423; rw [b19423]; norm_num
    by_cases e37633 : p = 37633; · subst e37633; rw [b37633]; norm_num
    by_cases e127 : p = 127; · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e607 e7 e223 e31 e8191 e16381 e19423 e37633 e127]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine master_adjusted hP hN hK hKr hNb (130 / 1000000)
    (by norm_num) hD E hm T3 β hB ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3; · subst e3; obtain rfl : p = 5 := T3 p hp hd; rw [b3, b5]; norm_num
    by_cases e5 : c = 5; · subst e5; obtain rfl : p = 19 := T5 p hp hd; rw [b5, b19]; norm_num
    by_cases e19 : c = 19; · subst e19; obtain rfl : p = 607 := T19 p hp hd; rw [b19, b607]; norm_num
    by_cases e607 : c = 607
    · subst e607
      have hge : 19423 ≤ p := T607c (hP p hp).1 hd
        (S4b 607 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
        (fun h => by
          have := gap 1213 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
          omega)
      by_cases eqp : p=19423
      · subst p; rw [b607,b19423]; norm_num
      · have stronger : 32000 ≤ p := by
          by_contra! lt
          obtain ⟨k,eq⟩ := hd
          have range : 33 ≤ k ∧ k ≤ 52 := by clear * - eq lt eqp hge; omega
          obtain ⟨r,rp,r2,rl,rd,_⟩ := window607 k range.1 range.2
          have rp1 : r ∣ p+1 := eq ▸ rd.trans (dvd_mul_left k 607)
          have mn := hmin r rp r2 (big_notMem hNb (lt_trans rl (by decide))) rp1
          clear * - mn rl
          omega
        rw [b607]
        exact step_ge (t:=32000) (by norm_num) stronger (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7; · subst e7; obtain rfl : p = 223 := T7 p hp hd; rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      have hge : 213633 ≤ p := T223y (hP p hp).1 hd
        (S4b 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            omega)
        (fun h => by
          have := gap 1783 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
          omega)
      rw [b223]
      exact step_ge (t := 213633) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      have hge : 37633 ≤ p := T31c (hP p hp).1 hd
        (S4b 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have := hmin r hr hr2 hrN hrd
            omega)
        (fun h => by
          have := hs 61 (h ▸ hp) (by norm_num)
          omega)
        (fun h => by
          have := gap 991 (h ▸ hp) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
          omega)
        (fun h => h3967 (h ▸ hp))
      by_cases eqp : p=37633
      · subst p; rw [b31,b37633]; norm_num
      · have stronger : 50000 ≤ p := by
          by_contra! lt
          obtain ⟨k,eq⟩ := hd
          have range : 1215 ≤ k ∧ k ≤ 1612 := by clear * - eq lt eqp hge; omega
          obtain ⟨r,rp,r2,rl,rd,r223,r607⟩ := window31 k range.1 range.2
          have rp1 : r ∣ p+1 := eq ▸ rd.trans (dvd_mul_left k 31)
          have out := big_notMem hNb (lt_trans rl (by decide))
          have rP := S1 r rp r2 out p hp rp1
          have mn := hmin r rp r2 out rp1
          have n31 : r≠31 := by
            rintro rfl
            have sq : 31*31 ∣ p+1 := eq ▸ (Nat.mul_dvd_mul_left 31 rd)
            exact S4b 31 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp sq
          have wide := gap r rP (by clear * - mn; omega) (by clear * - mn; omega)
            (by clear * - mn; omega) (by clear * - mn; omega) n31 r223 r607
          clear * - wide rl
          omega
        rw [b31]
        exact step_ge (t:=50000) (by norm_num) stronger (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e19423 : c = 19423
    · subst e19423
      have bound := child_eight (Or.inl rfl) (hP p hp).1 hd (by
        intro three
        have eq := T3 p hp three
        subst p
        norm_num at hd)
      rw [b19423]
      exact step_ge (t:=155383) (by norm_num) bound (hB p hp).2 (by norm_num)
    by_cases e37633 : c = 37633
    · subst e37633
      have bound := child_eight (Or.inr rfl) (hP p hp).1 hd (by
        intro three
        have eq := T3 p hp three
        subst p
        norm_num at hd)
      rw [b37633]
      exact step_ge (t:=301063) (by norm_num) bound (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127; · subst e127; exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e607 e7 e223 e31 e8191 e16381 e19423 e37633 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [hβ]; norm_num
  · rw [hβ]; norm_num
  · rw [b3, b7, b31, b127, b8191, hβ 131071, hβ 524287]; norm_num






end Pure607

namespace Pure607
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2


set_option maxHeartbeats 1400000 in
theorem pure_impossible {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ p ∈ S, 128 ≤ p ∧ S.card+3 ≤ p)
    (hadm2 : ∏ p ∈ S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q<2100 →
        q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (h607 : 607 ∣ n) (h223 : 223 ∣ n) (hn3967 : ¬3967 ∣ n) (h48 : 48 ≤ padicValNat 2 n)
    (three : 3≤S.card) (cap : S.card≤15) (phase : padicValNat 2 n % 32 = 16) (fermat : 65537^2 ∣ n)
    (no3 : ¬3∣padicValNat 2 n) (no7 : ¬7∣padicValNat 2 n)
    (allBinary : ∀ p ∈ S, p ≠ 65537 → p < 500000 → 6000 ≤ p ∧ p ∣ 2^padicValNat 2 n+1) : False := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide : 1≤48) h48)
  have hNS : ∀ p ∈ S, p.Prime ∧ 128 ≤ p ∧ S.card+3 ≤ p := fun p hp =>
    ⟨((hS p).mp hp).1,hadm1 p hp⟩
  have hNb := adm_ge_2100 hNS hadm2
  have hY := adm_hY hNS hadm2
  obtain ⟨K,K',P,hP,hK,hKK1,hKr0,E,hmem⟩ := setup7 h hS h2
  have hKr : (K':ℚ)/K ≤ 1+1/(2097*2100) := hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨parent,seed,unique,_,_,_,_,_⟩ := facts hP hK E
  have mem (q : ℕ) (hq : q.Prime) (hd : q ∣ n) (hlt : q<2100) (hne : q≠2) : q ∈ P :=
    (hmem q).mpr ⟨hq,hne,hd,big_notMem hNb hlt⟩
  have m5 := mem 5 (by norm_num) h5 (by decide) (by decide)
  have m19 := mem 19 (by norm_num) h19 (by decide) (by decide)
  have T3 (p : ℕ) (hp : p ∈ P) (hd : 3 ∣ p+1) : p=5 :=
    unique 3 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp 5 m5 hd (by decide)
  have T5 (p : ℕ) (hp : p ∈ P) (hd : 5 ∣ p+1) : p=19 :=
    unique 5 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp 19 m19 hd (by decide)
  have hs (p : ℕ) (hp : p ∈ P) (lt : p<152) : p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 := by
    obtain ⟨prime,ne,d,_⟩ := (hmem p).mp hp
    have listed := small p prime d (lt_trans lt (by decide))
    clear * - listed ne lt
    omega
  have mF : 65537 ∈ S := (hS 65537).mpr ⟨by norm_num,by decide,fermat⟩
  have two : 2≤S.card := le_trans (by decide) three
  have lower (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 2622 ≤ p := by
    have floor := High607.kernel_lower_bound hadm1 hadm2 p hp
    refine ⟨(hNS p hp).1,?_⟩
    clear * - two floor
    omega
  have props (p : ℕ) (hp : p∈S) (ne : p≠65537) (lt : p<500000) :
      p.Prime ∧ 6000≤p ∧ p∣2^padicValNat 2 n+1 ∧ 64∣p-1 := by
    obtain ⟨lo,d⟩ := allBinary p hp ne lt
    have pp := ((hS p).mp hp).1
    have m32 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1.mod_32_of_base2 pp
      (by clear * - lo; omega) d phase
    exact ⟨pp,lo,d,OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1.mod64_of_base2 pp phase d m32⟩
  have agg := aggregate hadm1 hadm2 ⟨three,cap⟩ mF props phase no3 no7
  rw [Finset.add_sum_erase _ _ mF] at agg
  have err := mixed_error S three (fun p hp => (hadm1 p hp).2) hadm2
  let c : ℚ := 4/3*(7866/7862)
  have identity : ∑ z ∈ S,c/z = c*(∑ z ∈ S,1/(z:ℚ)) := by simp [Finset.mul_sum,div_eq_mul_inv]
  have sb (U : Finset ℕ) (sm : ∀ u ∈ U,u≠0 ∧ u≠1 ∧ ∀ d : ℕ,d.Prime → d∣u → d∈S) :
      ∑ u ∈ U,weight u ≤ 130/1000000 := by
    have h := discounted_sum lower (Finset.Subset.refl S) U sm
    change ∑ u ∈ U,weight u ≤ c*((∏ z ∈ S,(z:ℚ)/(z-1))-1)-(∑ z ∈ S,(c/z-weight z)) at h
    rw [Finset.sum_sub_distrib,identity] at h
    change c*((∏ z ∈ S,(z:ℚ)/(z-1))-1-∑ z ∈ S,1/(z:ℚ)) ≤ _ at err
    linarith only [h,err,agg]
  exact node_adjusted hP hNS hK hKr hKK1 hNb sb E (le_trans (by decide : 20≤48) h48) T3 T5 hs
    (mem 3 (by norm_num) h3 (by decide) (by decide)) m5 (mem 7 (by norm_num) h7 (by decide) (by decide))
    m19 (mem 31 (by norm_num) h31 (by decide) (by decide)) (mem 223 (by norm_num) h223 (by decide) (by decide))
    (mem 607 (by norm_num) h607 (by decide) (by decide)) (fun hp => hn3967 ((hmem 3967).mp hp).2.2.1)

end Pure607

namespace Fermat607
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2


open High607 (kernel_lower_bound euler_bound)
open Pure607 (node_adjusted discounted_sum)


set_option maxHeartbeats 1800000 in
theorem missing_binary_factor {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ p ∈ S, 128 ≤ p ∧ S.card+3 ≤ p)
    (hadm2 : ∏ p ∈ S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q<2100 →
        q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (h607 : 607 ∣ n) (h223 : 223 ∣ n) (hn3967 : ¬3967 ∣ n) (h48 : 48 ≤ padicValNat 2 n)
    (two : 2≤S.card) (phase : padicValNat 2 n % 32 = 16) (fermat : 65537^2 ∣ n) :
    S.card ≤ 14 ∧ ∃ p ∈ S, p ≠ 65537 ∧ p < 500000 ∧ ¬ p ∣ 2^padicValNat 2 n+1 := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide : 1≤48) h48)
  have hNS : ∀ p ∈ S, p.Prime ∧ 128 ≤ p ∧ S.card+3 ≤ p := fun p hp =>
    ⟨((hS p).mp hp).1,hadm1 p hp⟩
  have hNb := adm_ge_2100 hNS hadm2
  have hY := adm_hY hNS hadm2
  obtain ⟨K,K',P,hP,hK,hKK1,hKr0,E,hmem⟩ := setup7 h hS h2
  have hKr : (K':ℚ)/K ≤ 1+1/(2097*2100) := hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨parent,seed,unique,_,_,_,_,_⟩ := facts hP hK E
  have mem (q : ℕ) (hq : q.Prime) (hd : q ∣ n) (hlt : q<2100) (hne : q≠2) : q ∈ P :=
    (hmem q).mpr ⟨hq,hne,hd,big_notMem hNb hlt⟩
  have m5 := mem 5 (by norm_num) h5 (by decide) (by decide)
  have m19 := mem 19 (by norm_num) h19 (by decide) (by decide)
  have T3 (p : ℕ) (hp : p ∈ P) (hd : 3 ∣ p+1) : p=5 :=
    unique 3 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp 5 m5 hd (by decide)
  have T5 (p : ℕ) (hp : p ∈ P) (hd : 5 ∣ p+1) : p=19 :=
    unique 5 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp 19 m19 hd (by decide)
  have hs (p : ℕ) (hp : p ∈ P) (lt : p<152) : p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 := by
    obtain ⟨prime,ne,d,_⟩ := (hmem p).mp hp
    have listed := small p prime d (lt_trans lt (by decide))
    clear * - listed ne lt
    omega
  have mF : 65537 ∈ S := (hS 65537).mpr ⟨by norm_num,by decide,fermat⟩
  have lower (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 2622 ≤ p := by
    have floor := kernel_lower_bound hadm1 hadm2 p hp
    refine ⟨(hNS p hp).1,?_⟩
    clear * - two floor
    omega
  let c : ℚ := 4/3*(7866/7862)
  let w := Pure607.weight
  have need (B : Finset ℕ) (inc : B ⊆ S) :
      130/1000000 < c*((∏ z ∈ S,(z:ℚ)/(z-1))-1)-(∑ z ∈ B,(c/z-w z)) := by
    by_contra! bound
    have sb (U : Finset ℕ) (sm : ∀ u ∈ U, u≠0 ∧ u≠1 ∧ ∀ d : ℕ, d.Prime → d ∣ u → d ∈ S) :
        ∑ u ∈ U, w u ≤ 130/1000000 := (discounted_sum lower inc U sm).trans bound
    exact node_adjusted hP hNS hK hKr hKK1 hNb sb E (le_trans (by decide : 20≤48) h48) T3 T5 hs
      (mem 3 (by norm_num) h3 (by decide) (by decide)) m5 (mem 7 (by norm_num) h7 (by decide) (by decide))
      m19 (mem 31 (by norm_num) h31 (by decide) (by decide)) (mem 223 (by norm_num) h223 (by decide) (by decide))
      (mem 607 (by norm_num) h607 (by decide) (by decide)) (fun hp => hn3967 ((hmem 3967).mp hp).2.2.1)
  have wf : w 65537 ≤ 7789/1000000000 := Pure607.fixed_weight
  have cardLim : S.card ≤ 14 := by
    by_contra! ge
    have hlow := need {65537} (Finset.singleton_subset_iff.mpr mF)
    rw [Finset.sum_singleton] at hlow
    have estimate := euler_bound (fun z hz => (hadm1 z hz).2) hadm2
    have gq : (15:ℚ) ≤ S.card := by exact_mod_cast ge
    have bd : 4/(2097*((S.card:ℚ)+3)) ≤ (4/(2097*18):ℚ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have up := mul_le_mul_of_nonneg_left (estimate.trans bd) (show 0≤c by norm_num [c])
    norm_num [c] at hlow up
    linarith only [hlow,up,wf]
  obtain ⟨no3,no7,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1.not_three_and_not_seven_dvd_a h hS hadm1 hadm2 small h48 phase
  refine ⟨cardLim,?_⟩
  by_contra none
  have allSmall (p : ℕ) (mp : p ∈ S) (diff : p ≠ 65537) (smallP : p<500000) :
      6000 ≤ p ∧ p ∣ 2^padicValNat 2 n+1 := by
    have sd : p ∣ 2^padicValNat 2 n+1 := by
      by_contra outside
      exact none ⟨p,mp,diff,smallP,outside⟩
    have pr := ((hS p).mp mp).1
    have multiple := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1.mod_32_of_base2 pr ((hS p).mp mp).2.1 sd phase
    have lo := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1.base2_core_ge_4673 h hS hadm1 hadm2 h2 h5 phase mF no7 mp sd multiple
    refine ⟨?_,sd⟩
    by_contra! lt
    rcases OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1.small_root_classes pr lo lt phase sd multiple with ⟨rfl,d⟩|⟨rfl,d⟩|⟨rfl,d⟩
    · exact Low607C.impossible_73 h hS hadm1 hadm2 h3 h5 h7 h19 h31 small h607 h223 hn3967 h48 two phase fermat mp d
    · exact Low607.impossible_17 h hS hadm1 hadm2 h3 h5 h7 h19 h31 small h607 h223 hn3967 h48 two phase fermat mp d
    · exact Low607B.impossible_31 h hS hadm1 hadm2 h3 h5 h7 h19 h31 small h607 h223 hn3967 h48 two phase fermat mp d
  have three : 3≤S.card := by
    by_contra! lt
    have eq2 : S.card=2 := by clear * - two lt; omega
    have size : 0 < (S.erase 65537).card := by rw [Finset.card_erase_of_mem mF,eq2]; decide
    obtain ⟨p,pm⟩ := Finset.card_pos.mp size
    obtain ⟨diff,mp⟩ := Finset.mem_erase.mp pm
    have sub : ({p,65537}:Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff,mp,mF]
    have eq : S={p,65537} := (Finset.eq_of_subset_of_card_le sub (by simp [eq2,diff])).symm
    have bound : p<500000 := by
      by_contra! big
      have pq : (500000:ℚ) ≤ p := by exact_mod_cast big
      have inv : (p:ℚ)/(p-1) ≤ 500000/499999 :=
        (div_le_iff₀ (by linarith only [pq] : 0 < (p:ℚ)-1)).mpr (by linarith only [pq])
      have needed := need ∅ (Finset.empty_subset S)
      rw [eq] at needed
      simp only [Finset.prod_insert (show p ∉ ({65537}:Finset ℕ) by simp [diff]),
        Finset.prod_singleton,Nat.cast_ofNat,Finset.sum_empty,sub_zero] at needed
      norm_num [c] at needed
      linarith only [needed,inv]
    obtain ⟨lowerP,sd⟩ := allSmall p mp diff bound
    have pr := ((hS p).mp mp).1
    have m32 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1.mod_32_of_base2 pr ((hS p).mp mp).2.1 sd phase
    have mult := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1.mod64_of_base2 pr phase sd m32
    obtain ⟨_,v,mv,nF,nP,_⟩ := High607.support_constraints h hS hadm1 hadm2 h3 h5 h7 h19 h31 small
      h607 h223 hn3967 h48 two phase fermat mp diff lowerP sd mult
    simpa [eq,nF,nP] using mv
  exact Pure607.pure_impossible h hS hadm1 hadm2 h3 h5 h7 h19 h31 small h607 h223 hn3967 h48
    three (cardLim.trans (by decide : 14≤15)) phase fermat no3 no7 allSmall

private theorem forced_factor {p a d : ℕ} (phase : a % 32 = 16) (dv : d ∣ a)
    (cop : d.Coprime 16) (factor : p ∣ 2^(16*d)+1) : p ∣ 2^a+1 := by
  let t := a/32
  have eq : a = 16*(2*t+1) := by dsimp [t]; omega
  rw [eq] at dv ⊢
  obtain ⟨k,hk⟩ := cop.dvd_of_dvd_mul_left dv
  have odd : Odd (d*k) := hk ▸ (show Odd (2*t+1) from ⟨t,rfl⟩)
  have block := Odd.nat_add_dvd_pow_add_pow (2^(16*d)) 1 (Nat.odd_mul.mp odd).2
  rw [one_pow,←pow_mul] at block
  rw [hk,←Nat.mul_assoc]
  exact factor.trans block

/-- Five prime divisors are excluded from the binary exponent throughout this family. -/
theorem exponent_coprime {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ p ∈ S, 128 ≤ p ∧ S.card+3 ≤ p)
    (hadm2 : ∏ p ∈ S, (((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q<2100 →
        q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (h607 : 607 ∣ n) (h223 : 223 ∣ n) (hn3967 : ¬3967 ∣ n) (h48 : 48 ≤ padicValNat 2 n)
    (two : 2≤S.card) (phase : padicValNat 2 n % 32 = 16) (fermat : 65537^2 ∣ n) :
    Nat.Coprime (3*7*17*31*73) (padicValNat 2 n) := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide : 1≤48) h48)
  have hNS : ∀ p ∈ S, p.Prime ∧ 128 ≤ p ∧ S.card+3 ≤ p := fun p hp =>
    ⟨((hS p).mp hp).1,hadm1 p hp⟩
  have hNb := adm_ge_2100 hNS hadm2
  obtain ⟨K,K',P,hP,hK,_,_,E,hmem⟩ := setup7 h hS h2
  obtain ⟨parent,seed,unique,_,_,_,_,_⟩ := facts hP hK E
  have m5 := (hmem 5).mpr ⟨by norm_num,by decide,h5,big_notMem hNb (by decide)⟩
  have force3 (p : ℕ) (pr : p.Prime) (odd : p≠2) (diff : p≠5)
      (sd : p∣2^padicValNat 2 n+1) (dv : 3∣p+1) : p∈S := by
    by_contra absent
    exact diff (unique 3 (by norm_num) (by decide) (big_notMem hNb (by decide))
      p (seed p pr odd absent sd) 5 m5 dv (by decide))
  obtain ⟨no3,no7,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1.not_three_and_not_seven_dvd_a h hS hadm1 hadm2 small h48 phase
  have no17 (dv : 17 ∣ padicValNat 2 n) : False := by
    have root : 5441 ∣ 2^padicValNat 2 n+1 := forced_factor phase dv (by decide) (by decide +kernel)
    have mem := force3 5441 (by norm_num) (by decide) (by decide) root (by decide)
    exact Low607.impossible_17 h hS hadm1 hadm2 h3 h5 h7 h19 h31 small h607 h223 hn3967 h48 two phase fermat mem dv
  have no31 (dv : 31 ∣ padicValNat 2 n) : False := by
    have root : 5953 ∣ 2^padicValNat 2 n+1 := forced_factor phase dv (by decide) (by decide +kernel)
    have mem : 5953∈S := by
      by_contra absent
      have m := seed 5953 (by norm_num) (by decide) absent root
      have bad := parent 13 (by norm_num) (by decide) (big_notMem hNb (by decide)) 5953 m (by decide)
      have div := (hmem 13).mp bad
      exact (by norm_num : ¬ (13=2 ∨ 13=3 ∨ 13=5 ∨ 13=7 ∨ 13=19 ∨ 13=31 ∨ 13=223 ∨ 13=607)) (small 13 (by norm_num) div.2.2.1 (by decide))
    exact Low607B.impossible_31 h hS hadm1 hadm2 h3 h5 h7 h19 h31 small h607 h223 hn3967 h48 two phase fermat mem dv
  have no73 (dv : 73 ∣ padicValNat 2 n) : False := by
    have root : 4673 ∣ 2^padicValNat 2 n+1 := forced_factor phase dv (by decide) (by decide +kernel)
    have mem := force3 4673 (by norm_num) (by decide) (by decide) root (by decide)
    exact Low607C.impossible_73 h hS hadm1 hadm2 h3 h5 h7 h19 h31 small h607 h223 hn3967 h48 two phase fermat mem dv
  simp only [Nat.coprime_mul_iff_left]
  exact ⟨⟨⟨⟨(show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr no3,
    (show Nat.Prime 7 by decide).coprime_iff_not_dvd.mpr no7⟩,
    (show Nat.Prime 17 by decide).coprime_iff_not_dvd.mpr no17⟩,
    (show Nat.Prime 31 by decide).coprime_iff_not_dvd.mpr no31⟩,
    (show Nat.Prime 73 by decide).coprime_iff_not_dvd.mpr no73⟩

end Fermat607

