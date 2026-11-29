import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H1_R1_H4_R2

/-!
# Possible binary suppliers below two million in the 607 family

For the high binary supplier in reduction #86713, the phase condition
is a ≡ 16 (mod 32), and 64 divides p-1. The earlier exclusions 3 and 7
leave 800 entries. The theorem Fermat607.exponent_coprime adds the
exclusions 17, 31 and 73, leaving 720 entries. The list and both counts
are evaluated by the Lean kernel. Membership is a necessary condition.
-/
namespace Fermat607Sieve

def kernelMod (m : ℕ) : ℕ := 2^21 * m^16
def exponentProbe (m p : ℕ) := (p-1)/(Nat.gcd (p-1) (kernelMod m))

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

def wheel : ℕ := 234557980113179085436275137081484342411764457054977003809596433288745224553619967192296775308204347420686029851364069288861589640001536927621431967230185999430033029702007393978659078558205152170198713092853410826825335962454437028131192648473178920856375715066237191717730840098202433061077621677282063343639492837390610264413870721015201153535504400091515712259158833371350326958098051364641400474137770449068676809090353794872805217888434388131185224703576082463827170228159824441158973810988871110917641239744795184136997041072909298892351383483898992739497799399689667285315184330

set_option maxRecDepth 32000 in
theorem wheel_dvd : wheel ∣ Nat.factorial 1415 := by decide +kernel

def eligible (m p : ℕ) : Bool :=
  decide (6000 ≤ p ∧ p < 2000000 ∧ p ≠ 65537) && (Nat.gcd p wheel == 1) &&
    (exponentProbe m p % 2 == 0 || powerResidue 2 p (16*exponentProbe m p) == p-1)

set_option maxHeartbeats 1000000 in
theorem passes {m a p : ℕ} (hp : p.Prime) (lo : 6000 ≤ p) (hi : p < 2000000)
    (ne : p ≠ 65537) (phase : a%32=16) (clean : m.Coprime a) (root : p ∣ 2^a+1) :
    eligible m p = true := by
  letI : Fact p.Prime := ⟨hp⟩
  have copWheel : Nat.gcd p wheel = 1 := hp.coprime_iff_not_dvd.mpr (fun d =>
    (not_le_of_gt (by omega : 1415 < p)) (hp.dvd_factorial.mp (d.trans wheel_dvd)))
  simp only [eligible,decide_eq_true (show 6000 ≤ p ∧ p < 2000000 ∧ p ≠ 65537 from ⟨lo,hi,ne⟩),
    copWheel,beq_self_eq_true,Bool.true_and]
  by_cases even : exponentProbe m p%2=0
  · simp [even]
  · suffices val : powerResidue 2 p (16*exponentProbe m p) = p-1 by simp [val]
    let t := a/16
    let u := exponentProbe m p
    have split : a=16*t := by dsimp [t]; omega
    have ot : Odd t := ⟨a/32,by dsimp [t]; omega⟩
    have ou : Odd u := by apply Nat.odd_iff.mpr; change exponentProbe m p%2=1; omega
    have cp (d : ℕ) (prime : d.Prime) (nd : ¬ d∣t) : t.Coprime d := (prime.coprime_iff_not_dvd.mpr nd).symm
    have c2 := cp 2 Nat.prime_two (by clear * - ot; obtain ⟨v,h⟩ := ot; omega)
    have tdiv : t ∣ a := split ▸ dvd_mul_left t 16
    have cm : t.Coprime m := Nat.Coprime.of_dvd_left tdiv clean.symm
    have cop : t.Coprime (kernelMod m) := (c2.pow_right 21).mul_right (cm.pow_right 16)
    have peq : p-1 = Nat.gcd (p-1) (kernelMod m) * u := by
      dsimp [u,exponentProbe]
      exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left (p-1) (kernelMod m))).symm
    obtain ⟨j,jh⟩ := Nat.gcd_dvd_right (p-1) (kernelMod m)
    have E : 16*u*(kernelMod m)=(p-1)*(16*j) := by
      calc 16*u*(kernelMod m) = 16*u*(Nat.gcd (p-1) (kernelMod m)*j) := congrArg (16*u*·) jh
           _ = (Nat.gcd (p-1) (kernelMod m)*u)*(16*j) := by ring
           _ = _ := by rw [←peq]
    let x : ZMod p := (2:ZMod p)^(16*u)
    have nz := High607.two_nonzero (p:=p) (by omega)
    have full : x^(kernelMod m)=1 := by
      dsimp [x]; rw [←pow_mul,E,pow_mul,ZMod.pow_card_sub_one_eq_one nz,one_pow]
    have et : 16*u*t=a*u := by rw [split]; ring
    have neg : x^t = -1 := by
      dsimp [x]; rw [←pow_mul,et,pow_mul,High607.root_power root,ou.neg_one_pow]
    have Ym : (-x)^t=1 := by rw [ot.neg_pow,neg]; simp
    have YC : (-x)^(kernelMod m)=1 := by rw [(by exact Even.mul_right (by decide : Even (2^21:ℕ)) _ : Even (kernelMod m)).neg_pow,full]
    have d := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one Ym) (orderOf_dvd_of_pow_eq_one YC)
    rw [show t.gcd (kernelMod m)=1 from cop] at d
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

def block (m b : ℕ) : List ℕ :=
  (((List.range' (b*100) 100).map (fun j => 64*j+1)).filter (eligible m))

def candidates (m : ℕ) : List ℕ := (List.range 313).flatMap (block m)

theorem member {m a p : ℕ} (hp : p.Prime) (lo : 6000 ≤ p) (hi : p < 2000000)
    (ne : p ≠ 65537) (mod : 64 ∣ p-1) (phase : a%32=16) (clean : m.Coprime a)
    (root : p ∣ 2^a+1) : p ∈ candidates m := by
  obtain ⟨j,eq⟩ := mod
  have repr : p=64*j+1 := by omega
  apply List.mem_flatMap.mpr
  refine ⟨j/100,List.mem_range.mpr (by omega),List.mem_filter.mpr ⟨?_,passes hp lo hi ne phase clean root⟩⟩
  exact List.mem_map.mpr ⟨j,List.mem_range'.mpr ⟨j%100,by omega,by omega⟩,repr.symm⟩

set_option maxRecDepth 64000 in
set_option maxHeartbeats 100000000 in
theorem old_count : (candidates (3*7)).length = 800 := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 100000000 in
theorem new_count : (candidates (3*7*17*31*73)).length = 720 := by decide +kernel

end Fermat607Sieve
