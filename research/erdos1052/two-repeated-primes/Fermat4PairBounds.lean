import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H1_R2
import Mathlib.NumberTheory.Multiplicity

/-!
# The two repeated primes in the remaining Fermat-4 branch of Erdős 1052

With exactly two repeated odd primes, write the support as {z, 65537}.
One of the simple prime divisors of n is forced: 2*z-1 for z=1 mod 3,
and 4*z-1 for z=2 mod 3. Omitting it shifts the corresponding geometric
fiber by two binary exponents and makes the necessary path bound impossible.

The complete finite scan gives 110 possible values of z in total. The
conditional lists have 10, 55, 21 and 110 entries depending on whether
7927 and 8191 occur to exponent exactly one. Membership is necessary.
The final theorem reconstructs the original H1 from a bound for each
fixed listed prime and a bound for supports of cardinality at least three.

For the residue-one candidates the exponent a is prime to 65537, the
binary component supplies exactly one copy of 65537, and the other
repeated component supplies none. A multiplicity total congruent to
127 modulo 128 must therefore come from simple odd primes.

The path comparisons follow the checked parent PR #74986 and the sibling
H3.R1.H1.R3. The scan uses Lean kernel evaluation.
-/

namespace Pair1052
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C11 Erdos1052C16

def supplier (u : ℕ) : ℕ := if u%3=1 then 2*u-1 else 4*u-1
def raw (u : ℕ) : ℚ := if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)
def scaled (t u : ℕ) : ℕ := if u=t then 4*u else u
def weight (t u : ℕ) : ℚ := raw (scaled t u)

theorem raw_nonneg {u : ℕ} (h : 3 ≤ u) : 0 ≤ raw u := by
  have b : (3:ℚ) ≤ u := by exact_mod_cast h
  unfold raw; split_ifs <;> apply div_nonneg (by norm_num) <;> linarith

theorem scaled_big (t : ℕ) {u : ℕ} (h : 3 ≤ u) : 3 ≤ scaled t u := by
  unfold scaled; split_ifs <;> omega

theorem scaled_mod (t u : ℕ) : scaled t u % 3 = u%3 := by
  unfold scaled; split_ifs <;> omega

theorem weight_le (t u : ℕ) (hu : 3 ≤ u) : weight t u ≤ raw u := by
  have uq : (3:ℚ) ≤ u := by exact_mod_cast hu
  unfold weight raw
  rw [scaled_mod]
  by_cases ut : u=t
  · rw [scaled,if_pos ut,Nat.cast_mul,Nat.cast_ofNat]
    split_ifs <;> apply div_le_div_of_nonneg_left (by norm_num) <;> linarith
  · simp [scaled,ut]

theorem adjusted_fiber {u t : ℕ} (hu : 3 ≤ u) (hm : u%3 ≠ 0) (Q : Finset ℕ)
    (absent : ∀ q ∈ Q, q ≠ supplier t)
    (data : ∀ q ∈ Q, (q+1)%3=2 ∧ ∃ k, 1 ≤ k ∧ q+1=2^k*u) :
    ∏ q ∈ Q, (((q:ℚ)+1)/(q-1)) ≤ 1 + weight t u := by
  apply fiber3 (scaled_big t hu) (by rwa [scaled_mod] : scaled t u%3 ≠ 0)
  intro q hq
  obtain ⟨mod3,k,hk,eq⟩ := data q hq
  refine ⟨mod3,?_⟩
  by_cases ut : u=t
  · subst t
    rw [scaled,if_pos rfl]
    have no := absent q hq
    have ge : 3 ≤ k := by
      by_contra! small
      interval_cases k <;> norm_num at eq <;> unfold supplier at no <;>
        split_ifs at no <;> omega
    refine ⟨k-2,by omega,?_⟩
    change q+1=2^(k-2)*(2^2*u)
    rwa [←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel (by omega : 2≤k)]
  · simpa [scaled,ut] using (show ∃ k, 1 ≤ k ∧ q+1=2^k*u from ⟨k,hk,eq⟩)

end Pair1052

namespace Pair1052
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16
open Graham73 (mersenne_bound19 parent19_of_kernel_gap relaxed7927)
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

theorem nleaf_adjusted (focus : ℕ) {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (weight focus u) ≤ D)
    (L : Finset ℕ)
    (absent : ∀ q ∈ L, q ≠ supplier focus)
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
  have hx0 : ∀ u ∈ U, (0 : ℚ) ≤ (weight focus u) := fun u hu' => raw_nonneg (scaled_big focus (h3 u hu').1)
  refine (Finset.prod_le_prod (g := fun u : ℕ => 1 + (weight focus u))
    (fun u _ => Finset.prod_nonneg fun x hx => ?_) (fun u hu' => ?_)).trans ?_
  · obtain ⟨h2, _, _, _⟩ := hL x (Finset.mem_filter.mp hx).1
    have hx1 : 1 ≤ x := by omega
    have hx1q : (1 : ℚ) ≤ x := by exact_mod_cast hx1
    exact div_nonneg (by linarith) (by linarith)
  · exact adjusted_fiber (h3 u hu').1 (h3 u hu').2.1 _ (fun q hq => absent q (Finset.mem_filter.mp hq).1) (fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0, hodd, hk, he⟩ := hu q hqL
      exact ⟨(hL q hqL).2.1, _, hk, by rw [← hqu]; exact he⟩)
  have hσ := hD U (fun u hu' => (h3 u hu').2.2)
  have hL1 := one_sub_sum_mul_prod_le U (fun u : ℕ => (weight focus u)) hx0
  have hP0 : (0 : ℚ) ≤ ∏ u ∈ U, (1 + (weight focus u)) :=
    Finset.prod_nonneg fun u hu' => by linarith [hx0 u hu']
  rw [le_div_iff₀ (by linarith)]
  have hcmp : (1 : ℚ) - D ≤ 1 - ∑ u ∈ U, (weight focus u) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hcmp hP0]

lemma discounted_sum (focus : ℕ) {S B : Finset ℕ} (pr : ∀ z ∈ S, z.Prime ∧ 2622 ≤ z)
    (incl : B ⊆ S) (U : Finset ℕ)
    (sm : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) :
    let c : ℚ := 4/3*(7866/7862)
    (∑ u ∈ U, weight focus u) ≤
    c*((∏ z ∈ S, (z:ℚ)/(z-1))-1) - ∑ z ∈ B, (c/z - weight focus z) := by
  intro c
  let V := U∪B
  let w := fun u : ℕ => weight focus u
  have vsm (u : ℕ) (h : u ∈ V) : u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S := by
    rcases mem_union.mp h with h | h
    · exact sm u h
    · have p := (pr u (incl h)).1
      exact ⟨p.ne_zero,p.ne_one,fun r hr d => (Nat.prime_dvd_prime_iff_eq hr p).mp d ▸ incl h⟩
  have big {u : ℕ} (h : u ∈ V) : 2622 ≤ u := by
    obtain ⟨hn,ho,all⟩ := vsm u h
    exact ((pr u.minFac (all _ (Nat.minFac_prime ho) (Nat.minFac_dvd u))).2).trans (Nat.minFac_le (Nat.pos_of_ne_zero hn))
  have non {u : ℕ} (h : u ∈ V) : 0 ≤ w u := raw_nonneg (scaled_big focus (by have := big h; omega))
  have fee {u : ℕ} (h : u ∈ V) : w u ≤ c*(1/u) := by
    have est := xw_le (c:=2622) (by decide) (big h)
    apply (weight_le focus u (by have := big h; omega)).trans
    norm_num [c,raw] at est ⊢
    exact est
  have marked : B ⊆ V := subset_union_right
  have fees : (∑ u ∈ V,w u)+(∑ z ∈ B,(c/z-weight focus z)) ≤ ∑ u ∈ V,c*(1/u) := by
    let saving := fun u : ℕ => c*(1/u)-w u
    have sub := sum_le_sum_of_subset_of_nonneg (f:=saving) marked (fun i hi _ => sub_nonneg.mpr (fee hi))
    have bes : (∑ u ∈ B,saving u) = ∑ z ∈ B,(c/z-weight focus z) := by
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

theorem master_refined (focus : ℕ) {m K K' : ℕ} {N P : Finset ℕ} (absent : supplier focus ∉ P) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (weight focus u) ≤ D)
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
    refine nleaf_adjusted focus (fun z hz => ⟨(hN z hz).1, hNb z hz⟩) D hD1 hD _ (fun q hq eq => absent (eq ▸ hLP q (Finset.mem_filter.mp hq).1)) (fun q hq => ?_)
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

theorem obstruct_out (focus : ℕ) {m K K' : ℕ} {N P : Finset ℕ} (absent : supplier focus ∉ P) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (rate : ℚ) (rate_lt : rate < 1) (cap : rate ≤ (if 8191 ∈ P then 239 else 424)/1000000) (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (weight focus u) ≤ rate)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h607 : 607 ∉ P) (h7927 : 7927 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have hA : ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h991
    · exact h1783
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → 920 ≤ q := by
    intro q hq e3 e5 e7 e19 e31 e223
    by_cases e991 : q = 991
    · omega
    by_cases e1783 : q = 1783
    · omega
    have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), (p + 1) = 48711975567360 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), p = 24368817447555 := by decide
    rw [e1, e2] at h
    omega
  -- an odd prime factor r of p + 1 (p ∈ P): either r ∈ N (so r ≥ 2100) or r ∈ P
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ 920 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3
      · exact Or.inl e3
      by_cases e5 : r = 5
      · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7
      · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19
      · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (34960 / 34958))) else
      if p = 5 then 6 / 5 * (20 / 19 * (34960 / 34958)) else
      if p = 19 then 20 / 19 * (34960 / 34958) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991 * (126848 / 126846)) else
      if p = 991 then 992 / 991 * (126848 / 126846) else
      if p = 8191 then (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else 1) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (34960 / 34958))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (34960 / 34958)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (34960 / 34958) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (126848 / 126846)) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (126848 / 126846) := by rw [hβ]; norm_num
  have b8191 : β 8191 = (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else 1) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e8191, if_neg e16381, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191,if_pos hp]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine master_refined focus absent hP hN hK hKr hNb rate rate_lt hD E hm T3 β hB ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge : 34959 ≤ p := T19a (hP p hp).1 hd
        (S4b 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have h19r := hmin r hr hr2 hrN hrd
            rcases h with h | h | h | h | h | h | h
            · omega
            · omega
            · omega
            · exact Or.inl h
            · exfalso
              subst h
              have e991 : p = 991 := T31 p hp hrd
              subst e991
              norm_num at hd
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h))
        (by
          by_contra hlt
          rcases hs p hp (by omega) with rfl | rfl | rfl | rfl | rfl <;> norm_num at hd)
        (fun h => h607 (h ▸ hp))
      rw [b19]
      exact step_ge (t := 34959) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rw [b1783]
      exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      have hge : 126847 ≤ p := T991c (hP p hp).1 hd
        (S4b 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
        (fun h => h7927 (h ▸ hp))
      rw [b991]
      exact step_ge (t := 126847) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rw [if_pos hc] at b8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; split_ifs <;> norm_num
  · rw [hβ]; norm_num
  · rw [hβ]; norm_num
  · have m17 : β 131071 = 131072/131070 := by rw [hβ]; norm_num
    have m19' : β 524287 = 524288/524286 := by rw [hβ]; norm_num
    rw [b3,b7,b31,b127,b8191,m17,m19']
    have den : 0 < 1-rate := by linarith
    rw [show (1+1/((2097:ℚ)*2100))*(1/(1-rate)) = (1+1/(2097*2100))/(1-rate) by ring,←mul_div_assoc,div_lt_iff₀ den]
    by_cases seen : 8191 ∈ P <;> norm_num [seen] at cap ⊢ <;> linarith

theorem obstruct_in (focus : ℕ) {m K K' : ℕ} {N P : Finset ℕ} (absent : supplier focus ∉ P) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (L : ℕ) (opts : L = 2622 ∨ L = 4000 ∨ L = 7000) (ker : ∀ r ∈ N, L ≤ r)
    (raw : ∀ r ∈ P, r<1899 → r ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ))
    (rate : ℚ) (rate_lt : rate < 1) (cap : rate ≤ (if 8191 ∈ P then (if L = 7000 then 176 else (if L = 4000 then 171 else 164)) else (if L = 7000 then 361 else 349))/1000000) (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (weight focus u) ≤ rate)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h7927 : 7927 ∈ P) (h7927N : 7927 ∉ N)
    (h607 : 607 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have T991p : ∀ p ∈ P, 991 ∣ p + 1 → p = 7927 := fun p hp hd =>
    S2 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 7927 h7927 hd (by norm_num)
  have below : 1899 ≤ L := by omega
  have lim : L ≤ 7000 := by omega
  have h19 := parent19_of_kernel_gap hP hK E hNb ker below lim raw T3 T5 T7 T31 T223 T991p
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2))))) else
      if p = 5 then 6 / 5 * (20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2)))) else
      if p = 19 then 20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2))) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654))) else
      if p = 991 then 992 / 991 * (7928 / 7927 * (1014656 / 1014654)) else
      if p = 7927 then 7928 / 7927 * (1014656 / 1014654) else
      if p = 8191 then (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else 1) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2))))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2)))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2))) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654))) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (7928 / 7927 * (1014656 / 1014654)) := by rw [hβ]; norm_num
  have b7927 : β 7927 = 7928 / 7927 * (1014656 / 1014654) := by rw [hβ]; norm_num
  have b8191 : β 8191 = (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else 1) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 7927 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e7927, if_neg e8191, if_neg e16381, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; rcases opts with rfl|rfl|rfl <;> norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; rcases opts with rfl|rfl|rfl <;> norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; rcases opts with rfl|rfl|rfl <;> norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e7927 : p = 7927
    · subst e7927; rw [b7927]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191,if_pos hp]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine master_refined focus absent hP hN hK hKr hNb rate rate_lt hD E hm T3 β hB ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; rcases opts with rfl|rfl|rfl <;> norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; rcases opts with rfl|rfl|rfl <;> norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge := h19 p hp hd
      rw [b19]
      exact step_ge (t := 38*L-1) (by omega) hge (hB p hp).2 (by rcases opts with rfl|rfl|rfl <;> norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rw [b1783]
      exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      obtain rfl : p = 7927 := T991p p hp hd
      rw [b991, b7927]; norm_num
    by_cases e7927 : c = 7927
    · subst e7927
      have hge : 1014655 ≤ p := relaxed7927 (hP p hp).1 hd
        (S4b 7927 (by norm_num) (by norm_num) h7927N p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then hNb r hrN else le_trans (by decide) (hmin r hr hr2 hrN hrd))
      rw [b7927]
      exact step_ge (t := 1014655) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rw [if_pos hc] at b8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; rcases opts with rfl|rfl|rfl <;> norm_num
  · rw [b8191]; split_ifs <;> norm_num
  · rw [hβ]; norm_num
  · rw [hβ]; norm_num
  · have m17 : β 131071 = 131072/131070 := by rw [hβ]; norm_num
    have m19' : β 524287 = 524288/524286 := by rw [hβ]; norm_num
    rw [b3,b7,b31,b127,b8191,m17,m19']
    have den : 0 < 1-rate := by linarith
    rw [show (1+1/((2097:ℚ)*2100))*(1/(1-rate)) = (1+1/(2097*2100))/(1-rate) by ring,←mul_div_assoc,div_lt_iff₀ den]
    rcases opts with rfl|rfl|rfl <;> by_cases seen : 8191 ∈ P <;> norm_num [seen] at cap ⊢ <;> linarith

theorem necessary (focus : ℕ) {n : ℕ} {S B : Finset ℕ} {L : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hadm2 : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) (ha : 48 ≤ padicValNat 2 n)
    (card : 2 ≤ S.card) (opts : L = 2622 ∨ L = 4000 ∨ L = 7000) (ker : ∀r ∈ S,L ≤ r)
    (incl : B ⊆ S) (missing : ¬ ((supplier focus).Prime ∧ supplier focus ∣ n ∧ ¬ (supplier focus)^2 ∣ n)) :
    let c : ℚ := 4/3*(7866/7862)
    let rate := c*((∏z ∈ S,(z:ℚ)/(z-1))-1)-(∑z ∈ B,(c/z-weight focus z))
    (if 7927 ∣ n ∧ ¬7927^2 ∣ n then
        (if 8191 ∣ n ∧ ¬8191^2 ∣ n then (if L = 7000 then 176 else (if L = 4000 then 171 else 164)) else (if L = 7000 then 361 else 349))
      else if 8191 ∣ n ∧ ¬8191^2 ∣ n then 239 else 424)/1000000 < rate := by
  intro c rate
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (show 1 ≤ padicValNat 2 n from le_trans (by decide : 1 ≤ 48) ha)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  have hY := adm_hY hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100) := hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 2100 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, big_notMem hNb hlt⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)

  have m991 := mem 991 (by norm_num) h991 (by decide) (by decide)
  have m1783 := mem 1783 (by norm_num) h1783 (by decide) (by decide)
  have raw (q : ℕ) (hq : q ∈ P) (lt : q<1899) : q ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ) := by
    obtain ⟨hp,ne,d,_⟩ := (hmem q).mp hq
    have t := sm q hp d lt
    simp only [Finset.mem_insert,Finset.mem_singleton]
    clear * - t ne
    omega
  have hs (q : ℕ) (hq : q ∈ P) (lt : q<152) : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by
    have t := raw q hq (by clear * - lt; omega)
    simp only [Finset.mem_insert,Finset.mem_singleton] at t
    clear * - t lt
    omega
  have n607 : 607 ∉ P := fun h => by have t := raw 607 h (by decide); norm_num at t
  have inP (p : ℕ) (pr : p.Prime) (ne : p ≠ 2) : p ∈ P ↔ p ∣ n ∧ ¬p^2 ∣ n := by
    rw [hmem p,hS p]
    tauto
  have absent : supplier focus ∉ P := by
    intro hx
    obtain ⟨hp,ne,d,out⟩ := (hmem _).mp hx
    exact missing ⟨hp,d,fun twice => out ((hS _).mpr ⟨hp,ne,twice⟩)⟩
  simp only [←inP 7927 (by norm_num) (by decide),←inP 8191 (by norm_num) (by decide)]
  by_contra! cap
  have lt : rate<1 := by split_ifs at cap <;> linarith
  have hD := discounted_sum focus (fun z hz => ⟨(hNS z hz).1,show 2622 ≤ z by have b := ker z hz; clear * - opts b; omega⟩) incl
  by_cases m : 7927 ∈ P
  · rw [if_pos m] at cap
    exact obstruct_in focus absent hP hNS hK hKr hKK1 hNb L opts ker raw rate lt cap hD E (le_trans (by decide : 20 ≤ 48) ha) T3 T5 hs
      m3 m5 m7 m19 m31 m223 m991 m1783 m ((hmem _).mp m).2.2.2 n607
  · rw [if_neg m] at cap
    exact obstruct_out focus absent hP hNS hK hKr hKK1 hNb rate lt cap hD E (le_trans (by decide : 20 ≤ 48) ha) T3 T5 hs
      m3 m5 m7 m19 m31 m223 m991 m1783 n607 m



end Pair1052

namespace Pair1052
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2 (kernel_lower_bound)

def coeff : ℚ := 4/3*(7866/7862)
def pairRate (z : ℕ) (w wF : ℚ) : ℚ :=
  coeff*((z:ℚ)/(z-1)*(65537/65536)-1)-((coeff/z-w)+(coeff/65537-wF))

theorem rate_error {z : ℕ} (large : 2626 ≤ z) (w wF : ℚ) :
    pairRate z w wF ≤ w+wF+1/4000000 := by
  have b : (2626:ℚ) ≤ z := by exact_mod_cast large
  have d : 0 < (z:ℚ)-1 := by linarith
  have pos : (0:ℚ) < z := by linarith
  have algebra : pairRate z w wF = w+wF+coeff*
      (1/((z:ℚ)*(z-1)) + 1/(65537*65536) + 1/((z-1)*65536)) := by
    dsimp [pairRate,coeff]
    field_simp
    ring
  have term1 : 1/((z:ℚ)*(z-1)) ≤ 1/(2626*2625:ℚ) := by
    apply one_div_le_one_div_of_le (by norm_num)
    exact mul_le_mul b (by linarith) (by norm_num) pos.le
  have term2 : 1/(((z:ℚ)-1)*65536) ≤ 1/(2625*65536:ℚ) := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  rw [algebra]
  norm_num [coeff] at term1 term2 ⊢
  linarith only [term1,term2]

theorem raw_upper {u b : ℕ} (low : 3 ≤ b) (bound : b ≤ u) :
    raw u ≤ 4/(3*(b:ℚ)-4) := by
  have bq : (3:ℚ) ≤ b := by exact_mod_cast low
  have uq : (b:ℚ) ≤ u := by exact_mod_cast bound
  unfold raw
  split_ifs <;> apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr <;> linarith

def cutoff (z : ℕ) (in7 in8 : Bool) : ℚ :=
  (if in7 then (if in8 then (if 7000 ≤ z then 176 else if 4000 ≤ z then 171 else 164)
        else (if 7000 ≤ z then 361 else 349)) else if in8 then 239 else 424)/1000000

theorem cutoff_floor (z : ℕ) (a b : Bool) : (164/1000000:ℚ) ≤ cutoff z a b := by
  cases a <;> cases b <;> unfold cutoff <;> split_ifs <;> norm_num

def candidate (a b : Bool) (z : ℕ) : Bool := decide (
  2626 ≤ z ∧ z.Prime ∧ (supplier z).Prime ∧
  (((z:ℚ)+1)/(z-4))*(65538/65533) ≤ 2101/2097 ∧
  cutoff z a b < pairRate z (raw z) (raw 65537))

def survivors : Bool → Bool → List ℕ
  | false, false => [2791, 2851, 3019, 3037, 3061, 3067, 3109, 3169, 3181, 3187]
  | false, true => [2791, 2851, 2861, 2897, 3019, 3037, 3061, 3067, 3109, 3169, 3181, 3187, 3319, 3331, 3391, 3499, 3529, 3607, 3697, 3709, 3739, 3769, 3877, 3967, 4027, 4051, 4111, 4159, 4177, 4231, 4261, 4339, 4357, 4447, 4507, 4567, 4591, 4621, 4639, 4801, 4831, 4861, 4909, 4951, 4987, 5167, 5179, 5227, 5419, 5431, 5479, 5557, 5581, 5659, 5749]
  | true, false => [2791, 2851, 3019, 3037, 3061, 3067, 3109, 3169, 3181, 3187, 3319, 3331, 3391, 3499, 3529, 3607, 3697, 3709, 3739, 3769, 3877]
  | true, true => [2791, 2851, 2861, 2897, 2957, 3011, 3019, 3037, 3041, 3061, 3067, 3109, 3137, 3169, 3181, 3187, 3191, 3251, 3319, 3323, 3331, 3391, 3407, 3491, 3499, 3527, 3529, 3581, 3607, 3671, 3697, 3709, 3739, 3769, 3797, 3833, 3863, 3877, 3911, 3917, 3947, 3967, 4027, 4051, 4091, 4111, 4159, 4177, 4231, 4261, 4339, 4357, 4447, 4507, 4567, 4591, 4621, 4639, 4801, 4831, 4861, 4909, 4951, 4987, 5167, 5179, 5227, 5419, 5431, 5479, 5557, 5581, 5659, 5749, 5839, 5851, 6037, 6079, 6121, 6151, 6211, 6217, 6229, 6271, 6277, 6301, 6361, 6379, 6421, 6427, 6547, 6691, 6709, 6841, 6961, 6967, 7219, 7297, 7369, 7411, 7507, 7537, 7561, 7621, 7639, 7681, 7687, 7867, 7951, 8017]


end Pair1052

namespace Pair1052
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2 (kernel_lower_bound)
set_option maxHeartbeats 1000000 in
theorem pair_certificate {n z : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (adm : ∀ v ∈ S, 128 ≤ v ∧ S.card+3 ≤ v)
    (prod : ∏ v ∈ S, (((v:ℚ)+1)/((v:ℚ)-2-S.card)) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (small : ∀ p : ℕ, p.Prime → p ∣ n → p < 1899 →
      p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=991 ∨ p=1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) (ha : 48 ≤ padicValNat 2 n)
    (diff : z ≠ 65537) (eq : S = {z,65537}) :
    let a := decide (7927 ∣ n ∧ ¬7927^2 ∣ n)
    let b := decide (8191 ∣ n ∧ ¬8191^2 ∣ n)
    (supplier z).Prime ∧ supplier z ∣ n ∧ ¬ (supplier z)^2 ∣ n ∧
      z < 9000 ∧ candidate a b z = true := by
  intro a b
  have mz : z ∈ S := by simp [eq]
  have zp := ((hS z).mp mz).1
  have card : S.card=2 := by simp [eq,diff]
  have large : 2626 ≤ z := by
    have h := kernel_lower_bound adm prod z mz
    rw [card] at h
    clear * - h
    omega
  let L : ℕ := if 7000 ≤ z then 7000 else if 4000 ≤ z then 4000 else 2622
  have opts : L=2622 ∨ L=4000 ∨ L=7000 := by dsimp [L]; split_ifs <;> simp
  have minimum (r : ℕ) (hr : r ∈ S) : L ≤ r := by
    simp only [eq,Finset.mem_insert,Finset.mem_singleton] at hr
    clear * - hr large L
    rcases hr with rfl|rfl <;> dsimp [L] <;> split_ifs <;> omega
  have need (t : ℕ)
      (missing : ¬ ((supplier t).Prime ∧ supplier t ∣ n ∧ ¬ (supplier t)^2 ∣ n)) :
      cutoff z a b < pairRate z (weight t z) (weight t 65537) := by
    have req := necessary t (B:=S) hn hS adm prod h3 h5 h7 h19 h31 small h223 h991 h1783 ha
      (by rw [card] : 2 ≤ S.card) opts minimum (Finset.Subset.refl _) missing
    dsimp only at req
    rw [eq] at req
    simp only [Finset.prod_insert (show z ∉ ({65537}:Finset ℕ) by simp [diff]),
      Finset.sum_insert (show z ∉ ({65537}:Finset ℕ) by simp [diff]),
      Finset.sum_singleton,Finset.prod_singleton,Nat.cast_ofNat] at req
    by_cases g7 : 7000 ≤ z <;> by_cases g4 : 4000 ≤ z <;>
      norm_num [cutoff,pairRate,coeff,a,b,L,g7,g4] at req ⊢ <;> exact req
  have forced : (supplier z).Prime ∧ supplier z ∣ n ∧ ¬ (supplier z)^2 ∣ n := by
    by_contra missing
    have ll := (cutoff_floor z a b).trans_lt (need z missing)
    have eq1 : weight z z = raw (4*z) := by simp [weight,scaled]
    have eq2 : weight z 65537 = 2/196609 := by simp [weight,scaled,Ne.symm diff]; norm_num [raw]
    rw [eq1,eq2] at ll
    have ub := rate_error large (raw (4*z)) (2/196609)
    have w := raw_upper (b:=10504) (by decide) (show 10504 ≤ 4*z by clear * - large; omega)
    norm_num at w
    linarith only [ll,ub,w]
  have ordinary := need 0 (by norm_num [supplier])
  have zne : z ≠ 0 := by clear * - large; omega
  simp only [weight,scaled,if_neg zne, if_neg (by decide : (65537:ℕ)≠0)] at ordinary
  have upper : z<9000 := by
    by_contra! ge
    have ll := (cutoff_floor z a b).trans_lt ordinary
    have ub := rate_error large (raw z) (raw 65537)
    have w := raw_upper (by decide : 3 ≤ 9000) ge
    have fixedWeight : raw 65537 = 2/196609 := by norm_num [raw]
    rw [fixedWeight] at ub ll
    norm_num at w
    linarith only [ll,ub,w]
  have test : candidate a b z = true := by
    apply decide_eq_true
    refine ⟨large,zp,forced.1,?_,ordinary⟩
    rw [card,eq] at prod
    simp only [Finset.prod_insert (show z ∉ ({65537}:Finset ℕ) by simp [diff]),
      Finset.prod_singleton,Nat.cast_ofNat] at prod
    convert prod using 1 <;> norm_num <;> ring
  exact ⟨forced.1,forced.2.1,forced.2.2,upper,test⟩

end Pair1052

namespace Pair1052


def wheel : ℕ := 1030893141925860008499560888835674370998623848299590975192766715520279329390
def fast (a b : Bool) (z : ℕ) : Bool :=
  decide (2626 ≤ z) && (Nat.gcd z wheel == 1) && (Nat.gcd (supplier z) wheel == 1) &&
  decide ((((z:ℚ)+1)/(z-4))*(65538/65533) ≤ 2101/2097 ∧
    cutoff z a b < pairRate z (raw z) (raw 65537))

set_option maxRecDepth 32000 in
theorem fast_of_candidate {z : ℕ} (a b : Bool) (h : candidate a b z = true) : fast a b z = true := by
  obtain ⟨large,p,p',hm,hr⟩ := of_decide_eq_true h
  have wdiv : wheel ∣ Nat.factorial 191 := by decide +kernel
  have ok (v : ℕ) (hv : v.Prime) (big : 191 < v) : Nat.gcd v wheel = 1 := by
    apply hv.coprime_iff_not_dvd.mpr
    exact fun d => (not_le_of_gt big) (hv.dvd_factorial.mp (d.trans wdiv))
  have other : 191 < supplier z := by dsimp [supplier]; split_ifs <;> omega
  simp [fast,large,ok _ p (by omega),ok _ p' other,hm,hr]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 6000000 in
theorem scan (a b : Bool) : (List.range 90).all (fun i =>
    (List.range' (i*100) 100).all (fun z => !(fast a b z) || (survivors a b).contains z)) = true := by
  cases a <;> cases b <;> decide +kernel

theorem finite_list {z : ℕ} (a b : Bool) (upper : z < 9000) (test : candidate a b z = true) : z ∈ survivors a b := by
  have block := List.all_eq_true.mp (scan a b) (z/100) (List.mem_range.mpr (by omega))
  have mem : z ∈ List.range' (z/100*100) 100 := List.mem_range'.mpr ⟨z%100,by omega,by omega⟩
  have hit := List.all_eq_true.mp block z mem
  simpa [fast_of_candidate a b test] using hit

end Pair1052

namespace Pair1052
open Finset

def fixedPair (z : ℕ) : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 →
    (∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z) →
    padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    (∀ u ∈ S, u ≤ 5953 → ∀ v ∈ S, v ≤ 7447 → u = v) →
    (¬ 73 ∣ padicValNat 2 n) →
    (({17,31,109} : Finset ℕ).filter (fun d => d ∣ padicValNat 2 n)).card = 0 →
    S = {z,65537} → (supplier z).Prime → supplier z ∣ n → ¬ (supplier z)^2 ∣ n →
    z ∈ survivors (decide (7927 ∣ n ∧ ¬7927^2 ∣ n)) (decide (8191 ∣ n ∧ ¬8191^2 ∣ n)) →
    padicValNat 2 n ≤ A

def largerKernel : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 →
    (∀ z ∈ S, 2101 * S.card + 6299 ≤ 4 * z) →
    padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    (∀ u ∈ S, u ≤ 5953 → ∀ v ∈ S, v ≤ 7447 → u = v) →
    (¬ 73 ∣ padicValNat 2 n) →
    (({17,31,109} : Finset ℕ).filter (fun d => d ∣ padicValNat 2 n)).card = 0 →
    3 ≤ S.card → padicValNat 2 n ≤ A

set_option maxRecDepth 16000 in
theorem in_universal {z : ℕ} {a b : Bool} (mem : z ∈ survivors a b) : z ∈ survivors true true := by
  have sub : (survivors a b).all (fun x => (survivors true true).contains x) = true := by
    cases a <;> cases b <;> decide +kernel
  simpa using List.all_eq_true.mp sub z mem

theorem case_counts : (survivors false false).length=10 ∧ (survivors false true).length=55 ∧
    (survivors true false).length=21 ∧ (survivors true true).length=110 := by decide

set_option maxHeartbeats 1000000 in
theorem reduce_remaining (pair : ∀ z ∈ survivors true true, fixedPair z) (larger : largerKernel) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H1_R2.H1 := by
  classical
  obtain ⟨B,boundB⟩ := larger
  let bound (z : ℕ) := if hz : z ∈ survivors true true then Classical.choose (pair z hz) else 0
  let A := (survivors true true).toFinset.sup bound
  refine ⟨max A B,?_⟩
  intro n hn nsq S hS adm prod h4 h3 h5 h7 h19 univ h16 h64 h31 small
    h223 h991 h1783 ha thick cap floor phase fermat apart no73 none
  have mF := (hS 65537).mpr ⟨by norm_num,by decide,fermat⟩
  by_cases many : 3 ≤ S.card
  · exact (boundB n hn nsq S hS adm prod h4 h3 h5 h7 h19 univ h16 h64 h31 small
      h223 h991 h1783 ha thick cap floor phase fermat apart no73 none many).trans (le_max_right _ _)
  · have two : S.card=2 := by
      by_contra ne
      have sz : S.card ≤ 1 := by clear * - many ne; omega
      have eq : ({65537}:Finset ℕ) = S := Finset.eq_of_subset_of_card_le
        (Finset.singleton_subset_iff.mpr mF) (by simpa using sz)
      rw [←eq] at thick
      norm_num at thick
    have er : 0 < (S.erase 65537).card := by rw [Finset.card_erase_of_mem mF,two]; decide
    obtain ⟨z,hz⟩ := Finset.card_pos.mp er
    obtain ⟨diff,mz⟩ := Finset.mem_erase.mp hz
    have sub : ({z,65537}:Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff,mz,mF]
    have eq : S = {z,65537} := (Finset.eq_of_subset_of_card_le sub (by simp [two,diff])).symm
    obtain ⟨pr,divides,once,hi,test⟩ := pair_certificate hn hS adm prod h3 h5 h7 h19 h31 small
      h223 h991 h1783 ha diff eq
    have hit := finite_list _ _ hi test
    have allz := in_universal hit
    have localBound := Classical.choose_spec (pair z allz) n hn nsq S hS adm prod h4 h3 h5 h7 h19 univ
      h16 h64 h31 small h223 h991 h1783 ha thick cap floor phase fermat apart no73 none eq pr divides once hit
    have leA : bound z ≤ A := Finset.le_sup (f:=bound) (List.mem_toFinset.mpr allz)
    rw [show bound z = Classical.choose (pair z allz) by simp [bound,allz]] at leA
    exact (localBound.trans leA).trans (le_max_left _ _)

end Pair1052

namespace Pair1052
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R2_H1_R2 (lift_factor)

theorem component_divides_double {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) : p^n.factorization p + 1 ∣ 2*n := by
  rw [← prod_eq_two_mul hn,add_comm]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp,hd,hn.2.ne'⟩)

theorem residue_obstruction {n z W : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (shape : S={z,65537}) (big : 5<z) (modz : z%3=1) (h2 : 2 ∣ n) (h5 : 5 ∣ n)
    (hW : W ∣ 2*n) (res : W%3=2) (oddW : ¬2∣W) (no5 : ¬5∣W) (noF : ¬65537∣W) : False := by
  obtain ⟨q,hq,qd,q3⟩ := exists_prime_mod3 W res
  have ne2 : q≠2 := by rintro rfl; exact oddW qd
  have ne5 : q≠5 := by rintro rfl; exact no5 qd
  have neF : q≠65537 := by rintro rfl; exact noF qd
  have nez : q≠z := by rintro rfl; clear * - q3 modz; omega
  have qn := (hq.dvd_mul.mp (qd.trans hW)).resolve_left
    (fun e => ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp e))
  obtain ⟨K,K',P,hP,hK,_,_,balance,hmem⟩ := setup7 hn hS h2
  obtain ⟨_,_,unique,_,_,_,_,_⟩ := facts hP hK balance
  have m : q ∈ P := (hmem q).mpr ⟨hq,ne2,qn,by simp [shape,nez,neF]⟩
  have five : 5 ∈ P := (hmem 5).mpr ⟨by norm_num,by decide,h5,by simp [shape,show 5≠z by omega]⟩
  have out : 3 ∉ S := by simp [shape,show 3≠z by omega]
  have eq := unique 3 (by norm_num) (by decide) out q m 5 five
    (show 3 ∣ q+1 by clear * - q3; omega) (by decide)
  exact ne5 eq

theorem binary_seed_valuation {a : ℕ} (phase : a%32=16) :
    padicValNat 65537 (2^a+1) = 1 + padicValNat 65537 a := by
  letI : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  let b := 2*(a/32)+1
  have eq : a = 16*b := by dsimp [b]; omega
  have oddB : Odd b := ⟨a/32,rfl⟩
  have h := padicValNat.pow_add_pow (p:=65537) (x:=2^16) (y:=1) (by decide)
    (by decide) (by decide) oddB
  have valF : padicValNat 65537 65537 = 1 := padicValNat_self
  have val16 : padicValNat 65537 16 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  have va : padicValNat 65537 a = padicValNat 65537 b := by
    conv_lhs => rw [eq,padicValNat.mul (by decide) oddB.pos.ne',val16,zero_add]
  rw [one_pow,←pow_mul,←eq,show (2:ℕ)^16+1=65537 by decide,valF] at h
  rwa [va]

set_option maxHeartbeats 700000 in
theorem fermat_seed_exactly_once {n z : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (shape : S={z,65537}) (big : 5<z) (modz : z%3=1) (h5 : 5 ∣ n)
    (phase : padicValNat 2 n % 32 = 16) :
    ¬65537 ∣ padicValNat 2 n ∧ padicValNat 65537 (2^padicValNat 2 n+1)=1 := by
  letI : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by clear * - phase; omega)
  have seed := component_divides_double hn Nat.prime_two h2
  rw [Nat.factorization_def _ Nat.prime_two] at seed
  have no : ¬65537 ∣ padicValNat 2 n := by
    intro d
    let Y : ℕ := 2^(16*65537)+1
    have Ypos : Y≠0 := Nat.add_one_ne_zero (2^(16*65537))
    have block : Y ∣ 2^padicValNat 2 n+1 :=
      lift_factor phase (by decide : Nat.Coprime 65537 16) d (dvd_refl _)
    have vY : padicValNat 65537 Y=2 := by
      have h := binary_seed_valuation (by decide : (16*65537)%32=16)
      have ex : padicValNat 65537 (16*65537) = 1 := by
        rw [padicValNat.mul (by decide) (by decide),padicValNat.eq_zero_of_not_dvd
          (by decide : ¬65537 ∣ 16),padicValNat_self,zero_add]
      exact h.trans (by rw [ex])
    obtain ⟨W,hW⟩ := (padicValNat_dvd_iff_le Ypos).mpr (show 2≤padicValNat 65537 Y by rw [vY])
    have noF : ¬65537 ∣ W := by
      intro dW
      obtain ⟨t,et⟩ := dW
      have h3 : (65537:ℕ)^3 ∣ Y := ⟨t,by rw [hW,et,pow_succ]; ring⟩
      have le := (padicValNat_dvd_iff_le Ypos).mp h3
      clear * - vY le
      omega
    have Wdvd : W ∣ Y := hW ▸ dvd_mul_left W _
    have modY (p : ℕ) (h : (2:ℕ)^16 ≡ 1 [MOD p]) : Y ≡ 2 [MOD p] := by
      have k := (h.pow 65537).add (Nat.ModEq.refl (n:=p) 1)
      simpa only [Y,pow_mul,one_pow,one_add_one_eq_two] using k
    have r3 := modY 3 (by decide)
    have r5 := modY 5 (by decide)
    have wr : W%3=2 := by
      change Y%3=2%3 at r3
      rw [hW,Nat.mul_mod] at r3
      norm_num at r3
      exact r3
    have oddW : ¬2 ∣ W := by
      have next (x : ℕ) (hx : 2∣x) : ¬2∣x+1 := by clear * - hx; omega
      have hOdd : ¬2 ∣ Y := next (2^(16*65537)) (dvd_pow_self 2 (by decide))
      exact fun two => hOdd (two.trans Wdvd)
    have no5 : ¬5 ∣ W := by
      intro five
      have hzero := Nat.mod_eq_zero_of_dvd (five.trans Wdvd)
      change Y%5=2%5 at r5
      clear * - r5 hzero
      omega
    exact residue_obstruction hn hS shape big modz h2 h5 (Wdvd.trans (block.trans seed)) wr oddW no5 noF
  exact ⟨no,by rw [binary_seed_valuation phase,padicValNat.eq_zero_of_not_dvd no]⟩

end Pair1052

namespace Pair1052

theorem smaller_block {z e k : ℕ} (small : 65537 ∣ z^(2^k)+1) (full : 65537 ∣ z^e+1) :
    z^(2^k)+1 ∣ z^e+1 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let x : ZMod 65537 := z
  have neg (i : ℕ) (h : 65537 ∣ z^i+1) : x^i = -1 := by
    have eq := (ZMod.natCast_eq_zero_iff (z^i+1) 65537).mpr h
    push_cast at eq
    change (z:ZMod 65537)^i = -1
    linear_combination eq
  have half := neg _ small
  have one : x^(2^(k+1))=1 := by rw [pow_succ,pow_mul,half]; norm_num
  have non : x^(2^k)≠1 := by rw [half]; decide
  have ord := orderOf_eq_prime_pow non one
  have fin : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.mpr ⟨2^(k+1),by positivity,one⟩
  have mod := fin.pow_eq_pow_iff_modEq.mp ((neg _ full).trans half.symm)
  rw [ord,pow_succ] at mod
  let d := 2^k
  change e%(d*2)=d%(d*2) at mod
  have pos : 0<d := by dsimp [d]; positivity
  rw [Nat.mod_eq_of_lt (by omega : d<d*2)] at mod
  have form : e=d*(2*(e/(d*2))+1) := by
    calc e = e%(d*2)+(d*2)*(e/(d*2)) := (Nat.mod_add_div _ _).symm
         _ = _ := by rw [mod]; ring
  have odd : Odd (2*(e/(d*2))+1) := ⟨_,rfl⟩
  have h := odd.nat_add_dvd_pow_add_pow (z^d) 1
  rw [one_pow,←pow_mul,←form] at h
  exact h

theorem strip_component {n z Y : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (shape : S={z,65537}) (big : 5<z) (modz : z%3=1) (h2n : 2 ∣ n) (h5n : 5 ∣ n)
    (part : Y ∣ 2*n) (evenY : 2 ∣ Y) (no4 : ¬4∣Y) (mod3 : Y%3=2) (no5 : ¬5∣Y)
    (first : 65537 ∣ Y) (second : ¬65537^2∣Y) : False := by
  obtain ⟨W,eq⟩ := (show Nat.Coprime 2 65537 by decide).mul_dvd_of_dvd_of_dvd evenY first
  have wd : W ∣ Y := eq ▸ dvd_mul_left W _
  have modW : W%3=2 := by rw [eq,Nat.mul_mod] at mod3; norm_num at mod3; exact mod3
  have oddW : ¬2∣W := by
    rintro ⟨v,ev⟩
    exact no4 ⟨65537*v,by rw [eq,ev]; ring⟩
  have noF : ¬65537∣W := by
    rintro ⟨v,ev⟩
    exact second ⟨2*v,by rw [eq,ev]; ring⟩
  exact residue_obstruction hn hS shape big modz h2n h5n (wd.trans part) modW oddW
    (fun h => no5 (h.trans wd)) noF

-- The certified list contains the residue-one members of the Lean pair sieve.
def sourceTable : List (ℕ × ℕ) := [(2791, 15), (2851, 15), (3019, 13), (3037, 14), (3061, 11), (3067, 14), (3109, 15), (3169, 14), (3181, 13), (3187, 14), (3319, 14), (3331, 14), (3391, 13), (3499, 15), (3529, 13), (3607, 15), (3697, 13), (3709, 14), (3739, 15), (3769, 13), (3877, 11), (3967, 15), (4027, 15), (4051, 15), (4111, 14), (4159, 9), (4177, 13), (4231, 15), (4261, 14), (4339, 15), (4357, 15), (4447, 15), (4507, 14), (4567, 15), (4591, 13), (4621, 14), (4639, 14), (4801, 15), (4831, 15), (4861, 14), (4909, 13), (4951, 14), (4987, 14), (5167, 15), (5179, 14), (5227, 11), (5419, 11), (5431, 15), (5479, 14), (5557, 13), (5581, 13), (5659, 15), (5749, 15), (5839, 14), (5851, 9), (6037, 13), (6079, 15), (6121, 15), (6151, 13), (6211, 15), (6217, 14), (6229, 15), (6271, 13), (6277, 15), (6301, 12), (6361, 15), (6379, 13), (6421, 15), (6427, 14), (6547, 12), (6691, 14), (6709, 14), (6841, 15), (6961, 14), (6967, 14), (7219, 14), (7297, 14), (7369, 13), (7411, 14), (7507, 15), (7537, 12), (7561, 14), (7621, 15), (7639, 12), (7681, 15), (7687, 15), (7867, 14), (7951, 14), (8017, 15)]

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

def blockResidue (z k : ℕ) := (powerResidue z (60*65537^2) (2^k)+1)%(60*65537^2)
def suitable (r : ℕ) : Prop := 2∣r ∧ ¬4∣r ∧ r%3=2 ∧ ¬5∣r ∧ 65537∣r ∧ ¬65537^2∣r
instance (r : ℕ) : Decidable (suitable r) := by unfold suitable; infer_instance

set_option maxRecDepth 32000 in
theorem table_valid : sourceTable.all (fun row => decide (suitable (blockResidue row.1 row.2))) = true := by
  decide +kernel

set_option maxRecDepth 32000 in
theorem table_covers :
    (survivors true true).all (fun z => z%3 != 1 || sourceTable.any (fun row => row.1 == z)) = true := by
  decide +kernel

theorem checked_blocks {z : ℕ} (hz : z ∈ survivors true true) (modz : z%3=1) :
    ∃ k R : ℕ, (z^(2^k)+1) ≡ R [MOD 60*65537^2] ∧ 2 ∣ R ∧ ¬4∣R ∧
      R%3=2 ∧ ¬5∣R ∧ 65537 ∣ R ∧ ¬65537^2 ∣ R := by
  have row := List.all_eq_true.mp table_covers z hz
  have flag : (z%3 != 1) = false := by simp [modz]
  rw [flag,Bool.false_or] at row
  obtain ⟨⟨b,k⟩,mem,eq⟩ := List.any_eq_true.mp row
  have bz : b=z := beq_iff_eq.mp eq
  subst b
  have ok := of_decide_eq_true (List.all_eq_true.mp table_valid _ mem)
  refine ⟨k,blockResidue _ k,?_,ok⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simp only [blockResidue,ZMod.natCast_mod,Nat.cast_add,Nat.cast_one,Nat.cast_pow,residue_cast]


theorem no_alternate_supply {n z : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (shape : S={z,65537}) (values : z ∈ survivors true true) (rz : z%3=1)
    (h2n : 2 ∣ n) (h5n : 5 ∣ n) : ¬65537 ∣ z^n.factorization z+1 := by
  intro full
  have basic : 5<z ∧ z%3=1 := by
    have bounds : (survivors true true).all (fun v => decide (5<v)) = true := by decide +kernel
    exact ⟨of_decide_eq_true (List.all_eq_true.mp bounds _ values),rz⟩
  have zInfo := (hS z).mp (by simp [shape])
  have zn := (dvd_pow_self z (by decide : 2≠0)).trans zInfo.2.2
  have component := component_divides_double hn zInfo.1 zn
  obtain ⟨k,R,eq,evenR,no4,r3,no5,first,second⟩ := checked_blocks values rz
  have fd := (eq.dvd_iff (by decide : 65537 ∣ 60*65537^2)).mpr first
  have mod3 := eq.of_dvd (by decide : 3 ∣ 60*65537^2)
  change (z^(2^k)+1)%3=R%3 at mod3
  exact strip_component hn hS shape basic.1 basic.2 h2n h5n ((smaller_block fd full).trans component)
    ((eq.dvd_iff (by decide : 2 ∣ 60*65537^2)).mpr evenR)
    (fun h => no4 ((eq.dvd_iff (by decide : 4 ∣ 60*65537^2)).mp h)) (mod3.trans r3)
    (fun h => no5 ((eq.dvd_iff (by decide : 5 ∣ 60*65537^2)).mp h)) fd
    (fun h => second ((eq.dvd_iff (by decide : 65537^2 ∣ 60*65537^2)).mp h))

end Pair1052

namespace Pair1052
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)
open Finset

-- Source multiplicity identity from the accepted sibling reduction H3.R2.H1.R3.
lemma source_account {n r : ℕ} (hp : r.Prime) (hne2 : r ≠ 2)
    (hn : n ≠ 0) (htwo : 2 ∈ n.primeFactors) (hr : r ∈ n.primeFactors)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (hs : (2 ^ padicValNat 2 n + 1).factorization r =
      1 + (padicValNat 2 n).factorization r) :
    n.factorization r = 1 + (padicValNat 2 n).factorization r +
      ∑ p ∈ ((n.primeFactors.erase 2).erase r), (1 + p ^ n.factorization p).factorization r := by
  classical
  let f := fun p : ℕ => (1 + p ^ n.factorization p).factorization r
  have hsum := congrArg (fun m : ℕ => m.factorization r) hprod
  rw [Nat.factorization_prod_apply (by intros; positivity), Nat.factorization_mul (by decide) hn,
    Finsupp.add_apply, Nat.factorization_eq_zero_of_lt (show 2 < r by have := hp.two_le; omega),
    zero_add] at hsum
  change ∑ p ∈ n.primeFactors, f p = n.factorization r at hsum
  have htwo' : f 2 = 1 + (padicValNat 2 n).factorization r := by
    simpa [f, Nat.factorization_def n Nat.prime_two, add_comm] using hs
  have hex : n.factorization r ≠ 0 := Finsupp.mem_support_iff.mp
    (show r ∈ n.factorization.support by simpa using hr)
  have hself : f r = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    rw [add_comm]
    exact fun h => hp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self r hex)).mp h)
  have hsplit := Finset.add_sum_erase n.primeFactors f htwo
  have hsplit' := Finset.add_sum_erase (n.primeFactors.erase 2) f (Finset.mem_erase.mpr ⟨hne2, hr⟩)
  change n.factorization r = 1 + (padicValNat 2 n).factorization r +
    ∑ p ∈ ((n.primeFactors.erase 2).erase r), f p
  omega



theorem fermat_account {n z : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (shape : S={z,65537}) (big : 5<z) (diff : z≠65537) (rz : z%3=1)
    (values : z ∈ survivors true true) (h5 : 5∣n) (phase : padicValNat 2 n %32=16) :
    let P := ((n.primeFactors.erase 2).erase 65537).erase z
    (∀ p ∈ P, p.Prime ∧ n.factorization p=1) ∧
    n.factorization 65537 = 1 + ∑ p ∈ P, (p+1).factorization 65537 ∧
    ∃ p ∈ P, Odd ((p+1).factorization 65537) ∧ 65537 ∣ p+1 := by
  intro P
  have hpF : Nat.Prime 65537 := by norm_num
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by clear * - phase; omega)
  obtain ⟨no,once⟩ := fermat_seed_exactly_once hn hS shape big rz h5 phase
  have zOut := no_alternate_supply hn hS shape values rz h2 h5
  have zInfo := (hS z).mp (by simp [shape])
  have fInfo := (hS 65537).mp (by simp [shape])
  have hz := Nat.mem_primeFactors.mpr ⟨zInfo.1,(dvd_pow_self z (by decide : 2≠0)).trans zInfo.2.2,hn.2.ne'⟩
  have hf := Nat.mem_primeFactors.mpr ⟨hpF,(dvd_pow_self 65537 (by decide : 2≠0)).trans fInfo.2.2,hn.2.ne'⟩
  have acc := source_account hpF (by decide) hn.2.ne' (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hn.2.ne'⟩) hf
    (prod_eq_two_mul hn) (by rw [Nat.factorization_eq_zero_of_not_dvd no,Nat.factorization_def _ hpF,once])
  rw [Nat.factorization_eq_zero_of_not_dvd no,add_zero] at acc
  let f (p : ℕ) := (1 + p^n.factorization p).factorization 65537
  have sz : z ∈ (n.primeFactors.erase 2).erase 65537 := mem_erase.mpr ⟨diff,mem_erase.mpr ⟨zInfo.2.1,hz⟩⟩
  have zz : f z = 0 := Nat.factorization_eq_zero_of_not_dvd (by simpa [add_comm] using zOut)
  have simple (p : ℕ) (mp : p∈P) : p.Prime ∧ n.factorization p=1 := by
    obtain ⟨nz,hh⟩ := mem_erase.mp mp
    obtain ⟨nf,hh⟩ := mem_erase.mp hh
    obtain ⟨nt,hh⟩ := mem_erase.mp hh
    obtain ⟨pr,dn,_⟩ := Nat.mem_primeFactors.mp hh
    have pos := pr.factorization_pos_of_dvd hn.2.ne' dn
    have out : p ∉ S := by simp [shape,nz,nf]
    have low : ¬2 ≤ n.factorization p := fun lt =>
      out ((hS p).mpr ⟨pr,nt,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr lt⟩)
    exact ⟨pr,by clear * - low pos; omega⟩
  have summed : n.factorization 65537 = 1+∑ p ∈ P, (p+1).factorization 65537 := by
    have split := Finset.add_sum_erase (f:=f) _ sz
    change n.factorization 65537 = 1+∑ p ∈ ((n.primeFactors.erase 2).erase 65537), f p at acc
    rw [←split,zz,zero_add] at acc
    have rewriteSum : (∑ p ∈ P, f p) = ∑ p ∈ P, (p+1).factorization 65537 := by
      apply Finset.sum_congr rfl
      intro p mp
      simp [f,(simple p mp).2,add_comm]
    exact acc.trans (congrArg (Nat.add 1) rewriteSum)
  have evenF : Even (n.factorization 65537) := by
    by_contra bad
    have odd := Nat.not_even_iff_odd.mp bad
    have q := odd.nat_add_dvd_pow_add_pow 65537 1
    rw [one_pow] at q
    have cd := component_divides_double hn hpF (Nat.dvd_of_mem_primeFactors hf)
    exact residue_obstruction (W:=11) hn hS shape big rz h2 h5
      (((by decide : 11 ∣ 65537+1).trans q).trans cd) (by decide) (by decide) (by decide) (by decide)
  have someOdd : ∃ p ∈ P, Odd ((p+1).factorization 65537) := by
    by_contra! all
    have evenSum : Even (∑ p ∈ P, (p+1).factorization 65537) := by
      have h : ∀ p ∈ P, Even ((p+1).factorization 65537) := fun p mem => Nat.not_odd_iff_even.mp (all p mem)
      exact (Finset.even_sum_iff_even_card_odd (s:=P) (fun p => (p+1).factorization 65537)).mpr (by
        have e : P.filter (fun p => Odd ((p+1).factorization 65537)) = ∅ :=
          Finset.filter_eq_empty_iff.mpr all
        rw [e]; decide)
    obtain ⟨a,ea⟩ := evenF
    obtain ⟨b,eb⟩ := evenSum
    clear * - summed ea eb
    omega
  obtain ⟨p,mp,odd⟩ := someOdd
  have fd : 65537 ∣ p+1 := by
    by_contra bad
    rw [Nat.factorization_eq_zero_of_not_dvd bad] at odd
    exact (by decide : ¬ Odd (0:ℕ)) odd
  exact ⟨simple,summed,p,mp,odd,fd⟩

end Pair1052

namespace Pair1052
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

-- The initial exponent sieve is from the accepted sibling H3.R1.H1.R1.
theorem successor_factor {e k q : ℕ} (hc : e % (2*k) = k) (hd : q ∣ 65537^k+1) :
    q ∣ 1 + 65537^e := by
  have he : e = k * (2*(e / (2*k))+1) := by
    calc
      e = (e % (2*k)) + (2*k)*(e/(2*k)) := (Nat.mod_add_div ..).symm
      _ = _ := by rw [hc]; ring
  rw [he, pow_mul, Nat.add_comm]
  have ho : Odd (2*(e / (2*k))+1) := ⟨e/(2*k), by ring⟩
  simpa only [one_pow] using hd.trans (ho.nat_add_dvd_pow_add_pow (65537^k) 1)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8000 in
theorem sieve {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hbig : ∀ p ∈ S, 128 ≤ p)
    (h19 : 19 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (hF : 65537 ^ 2 ∣ n) :
    n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537 := by
  let e := n.factorization 65537
  have hn : n ≠ 0 := h.2.ne'
  have hFmem : 65537 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by norm_num, dvd_trans (by norm_num : 65537 ∣ 65537^2) hF, hn⟩
  have noSq (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hlt : q < 128) : ¬ q ^ 2 ∣ n := by
    intro hd
    exact (Nat.not_le_of_lt hlt) (hbig q ((hS q).mpr ⟨hq,hq2,hd⟩))
  have nosrc (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hnq : ¬q ∣ n) :
      ¬ q ∣ 1 + 65537^e := by
    intro hd
    have h2n : q ∣ 2*n := by
      rw [← prod_eq_two_mul h]
      exact hd.trans (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hFmem)
    exact hnq (((Nat.coprime_primes hq Nat.prime_two).mpr hq2).dvd_of_dvd_mul_left h2n)
  have h19mem := Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 19),h19,hn⟩
  have e19 : n.factorization 19 = 1 := by
    have h1 := (Nat.Prime.pow_dvd_iff_le_factorization (p := 19) (by norm_num) hn).mp
      (show 19^1 ∣ n by simpa using h19)
    have h2 := mt ((Nat.Prime.pow_dvd_iff_le_factorization (p := 19) (by norm_num) hn).mpr)
      (noSq 19 (by norm_num) (by norm_num) (by norm_num))
    omega
  have n5 : ¬ 5 ∣ 1 + 65537^e := by
    intro hd
    have h2n : 5*5 ∣ 2*n := by
      rw [← prod_eq_two_mul h, ← Finset.mul_prod_erase _ _ hFmem,
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨(by decide : (19 : ℕ) ≠ 65537), h19mem⟩), ← mul_assoc]
      exact Dvd.dvd.mul_right (mul_dvd_mul hd (show 5 ∣ 1+19^n.factorization 19 by rw [e19]; decide)) _
    exact noSq 5 (by norm_num) (by norm_num) (by norm_num)
      ((by decide : Nat.Coprime 25 2).dvd_of_dvd_mul_left h2n)
  have omitClass (p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hlt : p < 1899)
      (hb : p ∉ ([2,3,5,7,19,31,223,991,1783] : List ℕ))
      (hd : p ∣ 65537^k+1) : e % (2*k) ≠ k := by
    intro hc
    refine nosrc p hp hp2 ?_ (successor_factor hc hd)
    intro hpn
    have hlo := hsmall p hp hpn hlt
    exact hb (by simpa using hlo)
  have h1 := omitClass 11 1 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have h2 : e % 4 ≠ 2 := fun hc => n5 (successor_factor (k:=2) hc (by decide))
  have h4 := omitClass 17 4 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have h8 := omitClass 257 8 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have h32 := omitClass 1409 32 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have h64 := omitClass 641 64 (by norm_num) (by decide) (by decide) (by decide) (by decide)
  change e % 32 = 16 ∨ 128 ∣ e
  have t2 : 2 ∣ e := by omega
  have t4 : 4 ∣ e := by omega
  have t8 : 8 ∣ e := by omega
  have t16 : 16 ∣ e := by omega
  by_cases hm : e % 32 = 16
  · exact Or.inl hm
  · have t32 : 32 ∣ e := by omega
    have t64 : 64 ∣ e := by omega
    exact Or.inr (by omega)



theorem large_supplier {p : ℕ} (hp : p.Prime) (d : 65537 ∣ p+1) : 262147 ≤ p := by
  by_contra! lt
  obtain ⟨k,eq⟩ := d
  have kmax : k ≤ 3 := by omega
  have val : p=65537*k-1 := by omega
  rw [val] at hp
  interval_cases k <;> norm_num at hp

set_option maxHeartbeats 1200000 in
theorem simple_source_total {n z : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (shape : S={z,65537}) (values : z ∈ survivors true true) (rz : z%3=1)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (phase : padicValNat 2 n %32=16)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783) :
    let P := ((n.primeFactors.erase 2).erase 65537).erase z
    let m := ∑ p ∈ P, (p+1).factorization 65537
    n.factorization 65537 = m+1 ∧ 127 ≤ m ∧ m%128=127 ∧
    ∃ p ∈ P, p.Prime ∧ n.factorization p=1 ∧ 262147 ≤ p ∧ Odd ((p+1).factorization 65537) ∧ 65537 ∣ p+1 := by
  intro P m
  have finiteBounds : (survivors true true).all (fun v => decide (2626 ≤ v ∧ v < 9000)) = true := by decide +kernel
  obtain ⟨lb,ub⟩ := of_decide_eq_true (List.all_eq_true.mp finiteBounds z values)
  have zn : z≠65537 := by omega
  obtain ⟨simple,account,p,inP,odd,multiple⟩ :=
    fermat_account hn hS shape (by omega) zn rz values h5 phase
  have min (r : ℕ) (mem : r ∈ S) : 128 ≤ r := by
    simp only [shape,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl <;> clear * - lb <;> omega
  have fInfo := (hS 65537).mp (by simp [shape])
  have hd : 128 ∣ n.factorization 65537 := by
    rcases sieve hn hS min h19 small fInfo.2.2 with excluded|ok
    · exfalso
      have primeFactor : Nat.Prime 4365089 := by
        apply No73Arithmetic.prime_of_cert 4365089 12 [2,2,2,2,2,7,13,1499] (by decide)
        intro q hq
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        rcases hq with h|h|h|h|h|h|h|h <;> subst q <;> norm_num
      have block := successor_factor (k:=16) excluded (by decide : 4365089 ∣ 65537^16+1)
      have cd := component_divides_double hn fInfo.1 ((dvd_pow_self _ (by decide : 2≠0)).trans fInfo.2.2)
      have pn := (primeFactor.dvd_mul.mp ((by simpa [add_comm] using block : 4365089 ∣ 65537^n.factorization 65537+1).trans cd)).resolve_left (by decide)
      have pSimple : n.factorization 4365089 = 1 :=
        (simple 4365089 (by
          apply mem_erase.mpr
          refine ⟨by clear * - ub; omega,mem_erase.mpr ⟨by decide,mem_erase.mpr ⟨by decide,?_⟩⟩⟩
          exact Nat.mem_primeFactors.mpr ⟨primeFactor,pn,hn.2.ne'⟩)).2
      have dc := component_divides_double hn primeFactor pn
      rw [pSimple,pow_one] at dc
      have d17 := (show Nat.Prime 17 by norm_num).dvd_mul.mp ((by decide : 17 ∣ 4365089+1).trans dc)
      have bad := small 17 (by norm_num) (d17.resolve_left (by decide)) (by decide)
      norm_num at bad
    · exact ok
  have pos : 0 < n.factorization 65537 :=
    fInfo.1.factorization_pos_of_dvd hn.2.ne' ((dvd_pow_self _ (by decide : 2≠0)).trans fInfo.2.2)
  change n.factorization 65537=1+m at account
  have bounds : 127 ≤ m ∧ m % 128 = 127 := by clear * - hd pos account; omega
  exact ⟨account.trans (Nat.add_comm ..),bounds.1,bounds.2,p,inP,(simple p inP).1,(simple p inP).2,
    large_supplier (simple p inP).1 multiple,odd,multiple⟩

end Pair1052
