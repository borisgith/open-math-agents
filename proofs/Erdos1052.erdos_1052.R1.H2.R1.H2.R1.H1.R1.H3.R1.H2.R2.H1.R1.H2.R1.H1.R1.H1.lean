import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1

/-!
# Exclusion of the 49 possible seven-prime supports in the 607 family

For each support, a finite certificate bounds the product over every admissible
set of simple primes. Closure under odd factors covers all vertices below the
cutoff. The path inequality charges each simple divisor to its unique successor.
Above the cutoff a geometric bound applies to each fixed odd part of q+1,
and an Euler product bounds the sum over the remaining smooth odd parts.

The finite arithmetic is checked by kernel reduction. The exceptional case
p=6841 uses cutoff 128000000. The other 48 use cutoff 2000000.
The result proves H1 of reduction 95383. The final corollary gives the
eight-to-fourteen interval under the hypotheses of this family.
-/

namespace SevenProof
open Finset

def core : Finset ℕ := {3,5,7,19,31,223,607}
def fixed (p : ℕ) : List ℕ := [p,65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657]
def lock (c : ℕ) : ℕ := if c=3 then 5 else if c=5 then 19 else if c=7 then 223 else if c=19 then 607 else 0
def W : ℕ := 20832554441869718052627855920402874457268652856889007473404900784018145718728624430191587286316088572148631389379309284743016940885980871887083026597753881317772605885038331625282052311121306792193540483321703645630071776168885357126715023250865563442766366180331200980711247645589424056809053468323906745795726223468483433625259000887411959197323973613488345031913058775358684690576146066276875058596100236112260054944287636530
def unit : ℕ := 1000000000000000
def keys (t : List (ℕ × ℕ)) : List ℕ := t.map Prod.fst
def val (t : List (ℕ × ℕ)) (x : ℕ) : ℚ := ((t.lookup x).getD 0 : ℕ)/(unit:ℚ)
def f (x : ℕ) : ℚ := ((x:ℚ)+1)/(x-1)
def a (x : ℕ) : ℚ := 1+1/(x:ℚ)
def tiny (S : Finset ℕ) (L : ℕ) : ℚ :=
  (S.card+1:ℚ)*(4/(L:ℚ)) + 2*((∏ z∈S,(z:ℚ)/(z-1))-1-∑ z∈S,1/(z:ℚ))

set_option maxRecDepth 32000 in
theorem wheel_dvd : W ∣ Nat.factorial 1021 := by decide +kernel

def powers (lim d : ℕ) (check : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, b => if lim<b then true else check b && powers lim d check n (b*d)

theorem powers_ok {lim d : ℕ} {check : ℕ → Bool} (n b e : ℕ)
    (test : powers lim d check n b=true) (he : e<n) (hd : 1≤d)
    (inside : b*d^e≤lim) : check (b*d^e)=true := by
  induction n generalizing b e with
  | zero => omega
  | succ n ih =>
    have bound : b ≤ lim := (Nat.le_mul_of_pos_right b (pow_pos (by omega : 0<d) _)).trans inside
    simp only [powers,if_neg (not_lt_of_ge bound),Bool.and_eq_true] at test
    cases e with
    | zero => simpa using test.1
    | succ e =>
      rw [pow_succ',←Nat.mul_assoc] at inside ⊢
      exact ih (b*d) e test.2 (by omega) inside

def scan (lim : ℕ) (check : ℕ → Bool) : List ℕ → ℕ → Bool
  | [], b => check b
  | d::ds, b => powers lim d (scan lim check ds) 32 b

theorem scan_ok {lim : ℕ} {check : ℕ → Bool} (bound : lim<2^32) (ds : List ℕ)
    (b x : ℕ) (hb : 0<b) (hx : 0<x) (box : b*x≤lim)
    (smooth : ∀r : ℕ,r.Prime → r∣x → r∈ds) (test : scan lim check ds b=true) :
    check (b*x)=true := by
  induction ds generalizing b x with
  | nil =>
    have eq : x=1 := by
      by_contra ne
      exact List.not_mem_nil (smooth _ (Nat.minFac_prime ne) (Nat.minFac_dvd x))
    simpa [eq,scan] using test
  | cons d ds ih =>
    by_cases prime : d.Prime
    · let e := x.factorization d
      let y := x/d^e
      have split : d^e*y=x := Nat.ordProj_mul_ordCompl_eq_self x d
      have pos : 0<y := Nat.ordCompl_pos d hx.ne'
      have powle : b*d^e≤lim := by
        calc b*d^e ≤ (b*d^e)*y := Nat.le_mul_of_pos_right _ pos
             _ = b*x := by rw [Nat.mul_assoc,split]
             _ ≤ lim := box
      have el : e<32 := by
        by_contra! big
        have z : 2^32 ≤ d^e := (Nat.pow_le_pow_left prime.two_le 32).trans
          (Nat.pow_le_pow_right prime.pos big)
        have ge := Nat.le_mul_of_pos_left (d^e) hb
        omega
      have nextCheck := powers_ok 32 b e test el prime.pos powle
      have rest (r : ℕ) (rp : r.Prime) (rd : r∣y) : r∈ds := by
        have h := List.mem_cons.mp (smooth r rp (rd.trans (Nat.ordCompl_dvd x d)))
        apply h.resolve_left
        rintro rfl
        exact Nat.not_dvd_ordCompl prime hx.ne' rd
      rw [←split,←Nat.mul_assoc]
      exact ih _ y (Nat.mul_pos hb (pow_pos prime.pos _)) pos (by simpa [Nat.mul_assoc,split] using box) rest nextCheck
    · have base : scan lim check ds b=true := by
        have small := (Nat.le_mul_of_pos_right b hx).trans box
        change powers lim d (scan lim check ds) 32 b=true at test
        change (if lim<b then true else scan lim check ds b && powers lim d (scan lim check ds) 31 (b*d))=true at test
        simp only [if_neg (not_lt_of_ge small),Bool.and_eq_true] at test
        exact test.1
      exact ih b x hb hx box (fun r rp rd => (List.mem_cons.mp (smooth r rp rd)).resolve_left (fun eq => prime (eq ▸ rp))) base

end SevenProof

namespace SevenProof
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main

structure Law (S P : Finset ℕ) : Prop where
  base : core⊆P
  absent : 3967∉P
  info : ∀q∈P,q.Prime ∧ q≠2 ∧ q∉S ∧ (q<2100 → q∈core)
  close : ∀c : ℕ,c.Prime → c≠2 → c∉S → ∀q∈P,c∣q+1 → c∈P
  unique : ∀c : ℕ,c.Prime → c≠2 → c∉S → ∀q∈P,∀r∈P,c∣q+1 → c∣r+1 → q=r
  sq : ∀c : ℕ,c.Prime → c≠2 → c∉S → ∀q∈P,¬c*c∣q+1

theorem locked {S P : Finset ℕ} (law : Law S P) {c q : ℕ} (out : c∉S)
    (mq : q∈P) (div : c∣q+1) (busy : lock c≠0) :
    q=lock c ∧ q∈core := by
  have member : lock c∈core := by unfold lock at busy ⊢; split_ifs at busy ⊢ <;> first | contradiction | decide
  have prop : c.Prime ∧ c≠2 ∧ c∣lock c+1 := by
    unfold lock at busy ⊢
    split_ifs at busy ⊢ <;> first | contradiction | subst c; decide
  have eq := law.unique c prop.1 prop.2.1 out q mq (lock c) (law.base member) div prop.2.2
  exact ⟨eq,eq.symm ▸ member⟩

def accept (ss vs : List ℕ) (x : ℕ) : Bool :=
  let q:=x-1
  vs.contains q || decide (q<2100 ∧ q∉core) || (q==3967) || ss.contains q ||
    (x%961==0) || (decide (1021<q) && !(Nat.gcd q W==1))

theorem accepted {ss vs : List ℕ} {P : Finset ℕ} (law : Law ss.toFinset P)
    (no31 : 31∉ss.toFinset) {q : ℕ} (mq : q∈P) (ok : accept ss vs (q+1)=true) : q∈vs := by
  obtain ⟨pr,_,outside,small⟩ := law.info q mq
  have a1 : ¬(q<2100 ∧ q∉core) := fun h => h.2 (small h.1)
  have a2 : q≠3967 := fun e => law.absent (e ▸ mq)
  have a3 : q∉ss := fun m => outside (List.mem_toFinset.mpr m)
  have a4 : (q+1)%961≠0 := fun h => law.sq 31 (by decide) (by decide) no31 q mq (Nat.dvd_of_mod_eq_zero h)
  have bad : (decide (1021<q) && !(Nat.gcd q W==1))=false := by
    by_cases lt : 1021<q
    · have cp : Nat.gcd q W=1 := pr.coprime_iff_not_dvd.mpr
        (fun d => lt.not_ge (pr.dvd_factorial.mp (d.trans wheel_dvd)))
      simp [cp]
    · simp [lt]
  simpa [accept,a1,a2,a3,a4,bad] using ok

def factors (ss vs : List ℕ) : List ℕ := 2::(ss ++ vs.filter (fun c => lock c==0))

theorem cover {ss vs : List ℕ} {L : ℕ} {P : Finset ℕ} (law : Law ss.toFinset P)
    (no31 : 31∉ss.toFinset) (lim : L+1<2^32) (coreOK : ∀q∈core,q∈vs)
    (test : scan (L+1) (accept ss vs) (factors ss vs) 1=true) :
    ∀ q∈P,q≤L → q∈vs := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro mq inside
    by_cases mc : q∈core
    · exact coreOK q mc
    apply accepted law no31 mq
    have fs (r : ℕ) (rp : r.Prime) (rd : r∣q+1) : r∈factors ss vs := by
      by_cases r2 : r=2
      · simp [factors,r2]
      by_cases rs : r∈ss.toFinset
      · simp only [factors,List.mem_cons,List.mem_append]; exact Or.inr (Or.inl (List.mem_toFinset.mp rs))
      have mem := law.close r rp r2 rs q mq rd
      have less := two_mul_le rp r2 (law.info q mq).1 (law.info q mq).2.1 rd
      have lt : r<q := by have := rp.two_le; omega
      have key := ih r lt mem (lt.le.trans inside)
      have free : lock r=0 := by by_contra busy; exact mc (locked law rs mq rd busy).2
      simp only [factors,List.mem_cons,List.mem_append]
      exact Or.inr (Or.inr (List.mem_filter.mpr ⟨key,by simp [free]⟩))
    simpa only [one_mul] using scan_ok lim _ 1 (q+1) (by decide) (by omega) (by omega) fs test

theorem root_cover {ss rs : List ℕ} {L : ℕ} {P : Finset ℕ} (law : Law ss.toFinset P)
    (no31 : 31∉ss.toFinset) (lim : L+1<2^32)
    (test : scan (L+1) (accept ss rs) (2::ss) 1=true)
    {q : ℕ} (mq : q∈P) (inside : q≤L) (smooth : ∀r : ℕ,r.Prime → r≠2 → r∣q+1 → r∈ss.toFinset) : q∈rs := by
  apply accepted law no31 mq
  have fs (r : ℕ) (rp : r.Prime) (rd : r∣q+1) : r∈2::ss := by
    by_cases r2 : r=2
    · simp [r2]
    · exact List.mem_cons.mpr (Or.inr (List.mem_toFinset.mp (smooth r rp r2 rd)))
  simpa only [one_mul] using scan_ok lim _ 1 (q+1) (by decide) (by omega) (by omega) fs test

end SevenProof

namespace SevenProof
open Finset

def edgeCheck (L : ℕ) (t : List (ℕ×ℕ)) : Bool := (keys t).all (fun c =>
  decide (a c≤val t c) && (decide (lock c≠0) || decide (a c*f (max (L+1) (2*c-1))≤val t c)) &&
  (keys t).all (fun q => decide ((c∣q+1 ∧ (lock c=0 ∨ lock c=q)) → a c*val t q≤val t c)))

def coeff (ss : List ℕ) : ℚ := (1+1/(2:ℚ)^80)*(∏s∈ss.toFinset,(1+1/(s:ℚ)^2))

structure Cert (ss : List ℕ) (L : ℕ) (t : List (ℕ×ℕ)) (rs : List ℕ) : Prop where
  basic : 2100≤L ∧ L+1<2^32 ∧ 31∉ss.toFinset ∧ core⊆(keys t).toFinset ∧ rs.toFinset⊆(keys t).toFinset
  box : scan (L+1) (accept ss (keys t)) (factors ss (keys t)) 1 = true
  roots : scan (L+1) (accept ss rs) (2::ss) 1 = true
  edges : edgeCheck L t = true
  total : tiny ss.toFinset L<1 ∧ coeff ss*((∏q∈rs.toFinset,val t q)*(1/(1-tiny ss.toFinset L))) < 2

theorem edge_ok {L : ℕ} {t : List (ℕ×ℕ)} (ok : edgeCheck L t=true) {c : ℕ} (mem : c∈keys t) :
    a c≤val t c ∧ (lock c≠0 ∨ a c*f (max (L+1) (2*c-1)) ≤ val t c) ∧
    ∀ q∈keys t, (c∣q+1 ∧ (lock c=0 ∨ lock c=q)) → a c*val t q≤val t c := by
  have h := List.all_eq_true.mp ok c mem
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,fun q mq => of_decide_eq_true (List.all_eq_true.mp h.2 q mq)⟩

end SevenProof

namespace SevenProof
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2 (fiber3)

def oddPart (q : ℕ) := (q+1)/2^(q+1).factorization 2

theorem far_fiber {u L : ℕ} (hL : 8≤L) (hu : 0<u) (Q : Finset ℕ)
    (data : ∀q∈Q, L<q ∧ (q+1)%3=2 ∧ ∃ k : ℕ,1≤k ∧ q+1=2^k*u) :
    ∏ q∈Q,f q ≤ 1+4/(L:ℚ) := by
  by_cases non : Q.Nonempty
  · let q0 := Q.min' non
    have m0 : q0∈Q := Q.min'_mem non
    obtain ⟨big0,mod0,k0,pos0,eq0⟩ := data q0 m0
    let v := 2^(k0-1)*u
    have pair : q0+1=2*v := by
      dsimp [v]; rw [←Nat.mul_assoc,←pow_succ']; simpa only [Nat.sub_add_cancel pos0] using eq0
    have vmod : v%3≠0 := by omega
    have fiberData (q : ℕ) (mq : q∈Q) : (q+1)%3=2 ∧ ∃ k : ℕ,1≤k ∧ q+1=2^k*v := by
      obtain ⟨_,res,k,_,eq⟩ := data q mq
      have ge := Q.min'_le q mq
      change q0≤q at ge
      have ord : k0≤k := by
        by_contra! lt
        have hh := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1<2) lt) hu
        omega
      refine ⟨res,k-(k0-1),by omega,?_⟩
      dsimp [v]; rw [←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel (by omega : k0-1≤k)]
      exact eq
    have bound := fiber3 (by omega : 3≤v) vmod Q fiberData
    have vq : (L:ℚ)+2 ≤ 2*v := by exact_mod_cast (show L+2≤2*v by omega)
    have lq : (8:ℚ)≤L := by exact_mod_cast hL
    apply bound.trans
    gcongr 1
    split_ifs <;> apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr <;> linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp non,Finset.prod_empty]
    linarith [show (0:ℚ)≤4/L by positivity]

theorem tail_sum {S U : Finset ℕ} {L : ℕ} (pr : ∀s∈S,s.Prime)
    (sm : ∀u∈U,u≠0 ∧ ∀r : ℕ,r.Prime → r∣u → r∈S) :
    ∑u∈U,(if u∈insert 1 S then 4/(L:ℚ) else 2/(u:ℚ)) ≤ tiny S L := by
  let V := insert 1 S
  let X := U\V
  have one : 1∉S := fun h => Nat.not_prime_one (pr 1 h)
  have dis : Disjoint V X := Finset.disjoint_left.mpr (fun i h hx => (Finset.mem_sdiff.mp hx).2 h)
  have recip := smooth_recip S pr (V∪X) (fun u mem => by
    rcases Finset.mem_union.mp mem with v|x
    · rcases Finset.mem_insert.mp v with rfl|m
      · exact ⟨one_ne_zero,fun r rp rd => (rp.not_dvd_one rd).elim⟩
      · exact ⟨(pr u m).ne_zero,fun r rp rd => ((Nat.prime_dvd_prime_iff_eq rp (pr u m)).mp rd) ▸ m⟩
    · exact sm u (Finset.mem_sdiff.mp x).1)
  rw [Finset.sum_union dis] at recip
  have vr : ∑ u∈V,1/(u:ℚ) = 1+∑u∈S,1/(u:ℚ) := by simp [V,one]
  rw [vr] at recip
  let w (u : ℕ) : ℚ := if u∈V then 4/(L:ℚ) else 2/(u:ℚ)
  change ∑ u∈U,w u ≤ _
  have sub : U⊆V∪X := by
    intro u h
    by_cases m : u∈V
    · exact Finset.mem_union_left _ m
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h,m⟩)
  have up := Finset.sum_le_sum_of_subset_of_nonneg (f:=w) sub (fun i _ _ => by dsimp [w]; split_ifs <;> positivity)
  rw [Finset.sum_union dis] at up
  have vcost : ∑ u∈V,w u=((S.card:ℚ)+1)*(4/L) := by
    calc _ = ∑_u∈V,(4/(L:ℚ)) := Finset.sum_congr rfl (fun u m => by simp [w,m])
         _ = _ := by simp [V,one,nsmul_eq_mul]
  have xcost : ∑u∈X,w u=2*(∑u∈X,1/(u:ℚ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun u m => by simp [w,(Finset.mem_sdiff.mp m).2,div_eq_mul_inv])
  rw [vcost,xcost] at up
  unfold tiny
  linarith only [recip,up]

theorem tail {S Q : Finset ℕ} {L : ℕ} (hL : 8≤L) (pr : ∀s∈S,s.Prime ∧ 5≤ s)
    (gap : tiny S L<1)
    (data : ∀q∈Q, L<q ∧ 2∣q+1 ∧ (q+1)%3=2 ∧ ∀r : ℕ,r.Prime → r≠2 → r∣q+1 → r∈S) :
    ∏ q∈Q,f q ≤ 1/(1-tiny S L) := by
  let U := Q.image oddPart
  have split (q : ℕ) : q+1=2^(q+1).factorization 2*oddPart q := (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm
  have smooth (u : ℕ) (mu : u∈U) : u≠0 ∧ ∀ r : ℕ,r.Prime → r∣u → r∈S := by
    obtain ⟨q,mq,rfl⟩ := Finset.mem_image.mp mu
    have nz : q+1≠0 := by omega
    refine ⟨(Nat.ordCompl_pos 2 nz).ne',fun r rp rd => (data q mq).2.2.2 r rp ?_ (rd.trans (Nat.ordCompl_dvd (q+1) 2))⟩
    rintro rfl
    exact Nat.not_dvd_ordCompl Nat.prime_two nz rd
  let w (u : ℕ) : ℚ := if u∈insert 1 S then 4/(L:ℚ) else 2/(u:ℚ)
  have pos (u : ℕ) : 0≤w u := by dsimp [w]; split_ifs <;> positivity
  have bound (u : ℕ) (mu : u∈U) :
      ∏ q∈Q.filter (fun q => oddPart q=u), f q ≤ 1+w u := by
    have dat (q : ℕ) (m : q∈Q.filter (fun q => oddPart q=u)) :
        L<q ∧ (q+1)%3=2 ∧ ∃ k : ℕ,1≤k ∧ q+1=2^k*u := by
      obtain ⟨mq,eq⟩ := Finset.mem_filter.mp m
      exact ⟨(data q mq).1,(data q mq).2.2.1,_,Nat.prime_two.factorization_pos_of_dvd (by omega) (data q mq).2.1,eq ▸ split q⟩
    dsimp only [w]; split_ifs with m
    · exact far_fiber hL (Nat.pos_of_ne_zero (smooth u mu).1) _ dat
    · have ne : u≠1 := fun eq => m (eq ▸ Finset.mem_insert_self _ _)
      have ge := (pr _ ((smooth u mu).2 _ (Nat.minFac_prime ne) (Nat.minFac_dvd u))).2.trans
        (Nat.minFac_le (Nat.pos_of_ne_zero (smooth u mu).1))
      have res : u%3≠0 := by
        intro mod
        have bad := (pr 3 ((smooth u mu).2 3 (by decide) (Nat.dvd_of_mod_eq_zero mod))).2
        omega
      have h := fiber3 (by omega : 3≤u) res _ (fun q mq => (dat q mq).2)
      apply h.trans
      have b : (5:ℚ)≤u := by exact_mod_cast ge
      gcongr 1
      split_ifs <;> apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr <;> linarith
  have sum := tail_sum (L:=L) (fun s ms => (pr s ms).1) smooth
  change ∑u∈U,w u ≤ tiny S L at sum
  rw [←Finset.prod_fiberwise_of_maps_to (g:=oddPart) (t:=U) (fun q m => Finset.mem_image_of_mem _ m)]
  apply (Finset.prod_le_prod (g:=fun u => 1+w u) (fun u _ => Finset.prod_nonneg (fun q mq => by
    have b := (data q (Finset.mem_filter.mp mq).1).1
    have q2 : (2:ℚ)≤q := by exact_mod_cast (show 2≤q by omega)
    exact div_nonneg (by positivity) (by linarith))) bound).trans
  have h := one_sub_sum_mul_prod_le U w (fun u _ => pos u)
  have pp : 0≤∏u∈U,(1+w u) := Finset.prod_nonneg (fun u _ => by linarith [pos u])
  rw [le_div_iff₀ (by linarith)]
  nlinarith only [h,mul_le_mul_of_nonneg_right (show 1-tiny S L≤1-∑u∈U,w u by linarith) pp]

end SevenProof

namespace SevenProof
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main

theorem core_small {q : ℕ} (m : q∈core) : q<2100 := by
  simp only [core,Finset.mem_insert,Finset.mem_singleton] at m
  omega

theorem f_mono {x y : ℕ} (big : 2≤x) (le : x≤y) : f y≤f x := by
  have bx : (2:ℚ)≤x := by exact_mod_cast big
  have byx : (x:ℚ)≤y := by exact_mod_cast le
  unfold f
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith only [byx]

set_option maxHeartbeats 800000 in
theorem verified {ss : List ℕ} {L : ℕ} {t : List (ℕ×ℕ)} {rs : List ℕ}
    (cert : Cert ss L t rs) (pr : ∀s∈ss.toFinset,s.Prime ∧ 5≤ s)
    {P : Finset ℕ} (law : Law ss.toFinset P) :
    coeff ss * (∏q∈P,a q) < 2 := by
  obtain ⟨hL,lim,no31,coreV,rootV⟩ := cert.basic
  have smallKey := cover law no31 lim (fun q mq => List.mem_toFinset.mp (coreV mq)) cert.box
  obtain ⟨g,hg⟩ := exists_child ss.toFinset
  let β (q : ℕ) : ℚ := if q≤L then val t q else f q
  have lb (q : ℕ) (mq : q∈P) : a q ≤ β q := by
    dsimp only [β]; split_ifs with le
    · exact (edge_ok cert.edges (smallKey q mq le)).1
    · exact one_add_le_B (law.info q mq).1.two_le
  have gp (q : ℕ) (mq : q∈P) (ne : g q≠1) : g q∈P := by
    obtain ⟨prime,odd,ns⟩ := (hg q).2.2.1 ne
    exact law.close _ prime odd ns q mq (hg q).1
  have gp1 (q : ℕ) (m : g q∈P) : g q≠1 := fun eq => Nat.not_prime_one (eq ▸ (law.info _ m).1)
  have dist (q : ℕ) (mq : q∈P) (mg : g q∈P) : 2*g q≤q+1 := by
    obtain ⟨prime,odd,_⟩ := (hg q).2.2.1 (gp1 q mg)
    exact two_mul_le prime odd (law.info q mq).1 (law.info q mq).2.1 (hg q).1
  have path := path_bound g β P.card P rfl (fun q mq => (law.info q mq).1.pos)
    (fun q mq mg => by
      have d := dist q mq mg
      have two := (law.info _ mg).1.two_le
      omega)
    (fun q mq r mr mg equal => by
      obtain ⟨prime,odd,ns⟩ := (hg q).2.2.1 (gp1 q mg)
      exact law.unique _ prime odd ns q mq r mr (hg q).1 (equal ▸ (hg r).1))
    lb (fun q mq mg => by
      have d := dist q mq mg
      have cg := (law.info _ mg).1.two_le
      change a (g q)*β q≤β (g q)
      by_cases low : q≤L
      · have lowG : g q≤L := by omega
        simp only [β,if_pos low,if_pos lowG]
        have edge := (edge_ok cert.edges (smallKey _ mg lowG)).2.2 q (smallKey _ mq low)
        refine edge ⟨(hg q).1,?_⟩
        by_cases idle : lock (g q)=0
        · exact Or.inl idle
        · exact Or.inr (locked law (law.info _ mg).2.2.1 mq (hg q).1 idle).1.symm
      · rw [show β q=f q by simp [β,low]]
        by_cases lowG : g q≤L
        · rw [show β (g q)=val t (g q) by simp [β,lowG]]
          have idle : lock (g q)=0 := by
            by_contra busy
            have h := core_small (locked law (law.info _ mg).2.2.1 mq (hg q).1 busy).2
            omega
          have far := (edge_ok cert.edges (smallKey _ mg lowG)).2.1.resolve_left (not_not.mpr idle)
          have ff := f_mono (x:=max (L+1) (2*g q-1)) (y:=q) (by omega) (by omega)
          exact (mul_le_mul_of_nonneg_left ff (by dsimp [a]; positivity)).trans far
        · rw [show β (g q)=f (g q) by simp [β,lowG]]
          exact B_step cg d)
  let R := P.filter (fun q => g q∉P)
  let A := R.filter (fun q => q≤L)
  let B := R.filter (fun q => ¬q≤L)
  have root (q : ℕ) (m : q∈R) : ∀r : ℕ, r.Prime → r≠2 → r∣q+1 → r∈ss.toFinset := by
    obtain ⟨mq,notm⟩ := Finset.mem_filter.mp m
    have eq : g q=1 := by by_contra ne; exact notm (gp q mq ne)
    exact (hg q).2.1 eq
  have smallBound : ∏q∈A,β q ≤ ∏q∈rs.toFinset,val t q := by
    have eq : ∏q∈A,β q=∏q∈A,val t q :=
      Finset.prod_congr rfl (fun q m => by simp [β,(Finset.mem_filter.mp m).2])
    rw [eq]
    have sub : A⊆rs.toFinset := by
      intro q m
      obtain ⟨mr,le⟩ := Finset.mem_filter.mp m
      exact List.mem_toFinset.mpr (root_cover law no31 lim cert.roots (Finset.mem_filter.mp mr).1 le (root q mr))
    apply Finset.prod_le_prod_of_subset_of_one_le sub (fun q _ => by unfold val; positivity)
    intro q mr _
    have h := (edge_ok cert.edges (List.mem_toFinset.mp (rootV mr))).1
    exact (le_add_of_nonneg_right (by positivity : (0:ℚ)≤1/(q:ℚ))).trans h
  have bigBound : ∏q∈B,β q ≤ 1/(1-tiny ss.toFinset L) := by
    rw [show ∏q∈B,β q=∏q∈B,f q from Finset.prod_congr rfl (fun q m => by simp [β,(Finset.mem_filter.mp m).2])]
    apply tail (by omega) pr cert.total.1
    intro q m
    obtain ⟨mr,hi⟩ := Finset.mem_filter.mp m
    have mq := (Finset.mem_filter.mp mr).1
    have info := law.info q mq
    have odd := info.1.eq_two_or_odd.resolve_left info.2.1
    have r0 : q%3≠0 := fun h => (by omega : 3≠q) ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) info.1).mp (Nat.dvd_of_mod_eq_zero h))
    have r2 : q%3≠2 := by
      intro eq
      have dvd : 3∣q+1 := Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod,eq])
      have ns : 3∉ss.toFinset := fun m3 => (by decide : ¬5≤3) (pr 3 m3).2
      have coreq := core_small (locked law ns mq dvd (by decide)).2
      omega
    have qr : q%3=1 := by omega
    exact ⟨by omega,by omega,by rw [Nat.add_mod,qr],root q mr⟩
  have split := Finset.prod_filter_mul_prod_filter_not R (fun q => q≤L) β
  change ∏q∈P,a q ≤ ∏q∈R,β q at path
  change (∏q∈A,β q)*(∏q∈B,β q)=_ at split
  rw [←split] at path
  have bound := path.trans (mul_le_mul smallBound bigBound
    (Finset.prod_nonneg fun q m => by
      have l := lb q (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).1
      exact (show 0≤a q by dsimp [a]; positivity).trans l)
    (Finset.prod_nonneg fun q _ => by dsimp [val]; positivity))
  have cn : 0≤coeff ss := by unfold coeff; positivity
  exact (mul_le_mul_of_nonneg_left bound cn).trans_lt cert.total.2

end SevenProof

namespace SevenProof
def vertices5749 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(11497,1000137270971541),(16381,1000062046395214),(19423,1000058921452154),(22993,1000050287385615),(37633,1000027572449712),(63487,1000016751271914),(131071,1000008629460369),(155383,1000007435716906),(183943,1000006795592652),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(735871,1000002358935194),(1048447,1000001907585131),(1048573,1000001907355909),(1471543,1000001359118531)]
def roots5749 : List ℕ := [3,7,31,8191,11497,131071,262147,524287,735871]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked5749 : Cert (fixed 5749) 2000000 vertices5749 roots5749 := by
  constructor <;> decide +kernel

def vertices5839 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(11677,1000088019906821),(16381,1000062046395214),(19423,1000058921452154),(37633,1000027572449712),(63487,1000016751271914),(131071,1000008629460369),(155383,1000007435716906),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(723973,1000002381268363),(747391,1000002675979074),(1048447,1000001907585131),(1048573,1000001907355909),(1494781,1000001337989537)]
def roots5839 : List ℕ := [3,7,31,8191,11677,131071,262147,524287,747391]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked5839 : Cert (fixed 5839) 2000000 vertices5839 roots5839 := by
  constructor <;> decide +kernel

def vertices5851 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(11701,1000097146751847),(16381,1000062046395214),(19423,1000058921452154),(37633,1000027572449712),(46807,1000022364347214),(63487,1000016751271914),(93607,1000011682972428),(131071,1000008629460369),(155383,1000007435716906),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(1048447,1000001907585131),(1048573,1000001907355909)]
def roots5851 : List ℕ := [3,7,31,8191,11701,46807,131071,262147,524287]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked5851 : Cert (fixed 5851) 2000000 vertices5851 roots5851 := by
  constructor <;> decide +kernel

def vertices6037 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(12073,1000084123773250),(16381,1000062046395214),(19423,1000058921452154),(37633,1000027572449712),(63487,1000016751271914),(131071,1000008629460369),(155383,1000007435716906),(193183,1000006176444098),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(374293,1000003671706391),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(1048447,1000001907585131),(1048573,1000001907355909),(1545343,1000001294211897)]
def roots6037 : List ℕ := [3,7,31,8191,12073,131071,193183,262147,524287]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked6037 : Cert (fixed 6037) 2000000 vertices6037 roots6037 := by
  constructor <;> decide +kernel

def vertices6079 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(12157,1000085827974183),(16381,1000062046395214),(19423,1000058921452154),(37633,1000027572449712),(63487,1000016751271914),(131071,1000008629460369),(155383,1000007435716906),(194527,1000006140679700),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(376897,1000004979876439),(389023,1000003570544673),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(753793,1000002326625480),(778111,1000002285164971),(1048447,1000001907585131),(1048573,1000001907355909),(1507591,1000001326620633)]
def roots6079 : List ℕ := [3,7,31,8191,12157,131071,194527,262147,524287,778111]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked6079 : Cert (fixed 6079) 2000000 vertices6079 roots6079 := by
  constructor <;> decide +kernel

def vertices6121 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(12241,1000123544136269),(16381,1000062046395214),(19423,1000058921452154),(24481,1000041848045423),(37633,1000027572449712),(63487,1000016751271914),(97927,1000011211698511),(131071,1000008629460369),(155383,1000007435716906),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(379501,1000005270092228),(391711,1000004829362503),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(758941,1000002635254434),(759001,1000002635046114),(783421,1000002276454168),(783487,1000002276346641),(1048447,1000001907585131),(1048573,1000001907355909),(1517881,1000001317627217),(1518001,1000001317523057),(1518007,1000001317517850),(1566847,1000001276449632)]
def roots6121 : List ℕ := [3,7,31,8191,12241,131071,262147,524287,783487]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked6121 : Cert (fixed 6121) 2000000 vertices6121 roots6121 := by
  constructor <;> decide +kernel

def vertices6151 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(12301,1000092457000012),(16381,1000062046395214),(19423,1000058921452154),(37633,1000027572449712),(49207,1000021592483784),(63487,1000016751271914),(98407,1000011161888891),(131071,1000008629460369),(155383,1000007435716906),(196831,1000006350633730),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(1048447,1000001907585131),(1048573,1000001907355909),(1574527,1000001270223547),(1574623,1000001270146105),(1574647,1000001270126746)]
def roots6151 : List ℕ := [3,7,31,8191,12301,49207,131071,196831,262147,524287]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked6151 : Cert (fixed 6151) 2000000 vertices6151 roots6151 := by
  constructor <;> decide +kernel

def vertices6211 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(12421,1000141899076107),(16381,1000062046395214),(19423,1000058921452154),(24841,1000061385318332),(37633,1000027572449712),(49681,1000021128439444),(63487,1000016751271914),(99367,1000016095645918),(131071,1000008629460369),(155383,1000007435716906),(198733,1000006031881973),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(385081,1000003596858843),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(770101,1000002298532271),(795007,1000002257851818),(1048447,1000001907585131),(1048573,1000001907355909),(1540141,1000001298583246)]
def roots6211 : List ℕ := [3,7,31,8191,12421,131071,262147,524287,795007]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked6211 : Cert (fixed 6211) 2000000 vertices6211 roots6211 := by
  constructor <;> decide +kernel

def vertices6217 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(12433,1000081431191185),(16381,1000062046395214),(19423,1000058921452154),(37633,1000027572449712),(63487,1000016751271914),(131071,1000008629460369),(155383,1000007435716906),(198943,1000006026570425),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(1048447,1000001907585131),(1048573,1000001907355909)]
def roots6217 : List ℕ := [3,7,31,8191,12433,131071,198943,262147,524287]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked6217 : Cert (fixed 6217) 2000000 vertices6217 roots6217 := by
  constructor <;> decide +kernel

def vertices6229 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(12457,1000082571113756),(16381,1000062046395214),(19423,1000058921452154),(37633,1000027572449712),(49831,1000036119264905),(63487,1000016751271914),(99661,1000016051113531),(131071,1000008629460369),(155383,1000007435716906),(199321,1000006017037844),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(772333,1000002294779584),(797287,1000002508510122),(797311,1000002254216987),(1048447,1000001907585131),(1048573,1000001907355909),(1594573,1000001254255061)]
def roots6229 : List ℕ := [3,7,31,8191,12457,49831,131071,262147,524287,797311]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked6229 : Cert (fixed 6229) 2000000 vertices6229 roots6229 := by
  constructor <;> decide +kernel

def vertices6271 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(12541,1000083230571802),(16381,1000062046395214),(19423,1000058921452154),(37633,1000027572449712),(63487,1000016751271914),(131071,1000008629460369),(155383,1000007435716906),(200671,1000008474947738),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(401311,1000003491835510),(401341,1000003491649246),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(777541,1000002286107100),(1048447,1000001907585131),(1048573,1000001907355909)]
def roots6271 : List ℕ := [3,7,31,8191,12541,131071,200671,262147,524287]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked6271 : Cert (fixed 6271) 2000000 vertices6271 roots6271 := by
  constructor <;> decide +kernel

def vertices6277 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(12553,1000080907055221),(16381,1000062046395214),(19423,1000058921452154),(37633,1000027572449712),(63487,1000016751271914),(131071,1000008629460369),(155383,1000007435716906),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(389173,1000003569553901),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(1048447,1000001907585131),(1048573,1000001907355909),(1606783,1000001244723927)]
def roots6277 : List ℕ := [3,7,31,8191,12553,131071,262147,524287]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked6277 : Cert (fixed 6277) 2000000 vertices6277 roots6277 := by
  constructor <;> decide +kernel

def vertices6301 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(12601,1000080598861945),(16381,1000062046395214),(19423,1000058921452154),(37633,1000027572449712),(63487,1000016751271914),(131071,1000008629460369),(155383,1000007435716906),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(1048447,1000001907585131),(1048573,1000001907355909),(1562647,1000001279880408),(1612927,1000001239982492)]
def roots6301 : List ℕ := [3,7,31,8191,12601,131071,262147,524287]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked6301 : Cert (fixed 6301) 2000000 vertices6301 roots6301 := by
  constructor <;> decide +kernel

def vertices6361 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(12721,1000080878259316),(16381,1000062046395214),(19423,1000058921452154),(37633,1000027572449712),(63487,1000016751271914),(131071,1000008629460369),(155383,1000007435716906),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(788701,1000002267908879),(1048447,1000001907585131),(1048573,1000001907355909)]
def roots6361 : List ℕ := [3,7,31,8191,12721,131071,262147,524287]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked6361 : Cert (fixed 6361) 2000000 vertices6361 roots6361 := by
  constructor <;> decide +kernel

def vertices6379 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(12757,1000081838250173),(16381,1000062046395214),(19423,1000058921452154),(37633,1000027572449712),(51031,1000030394215225),(63487,1000016751271914),(102061,1000010798071742),(131071,1000008629460369),(155383,1000007435716906),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(408223,1000003449643945),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(1048447,1000001907585131),(1048573,1000001907355909)]
def roots6379 : List ℕ := [3,7,31,8191,12757,51031,131071,262147,524287]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked6379 : Cert (fixed 6379) 2000000 vertices6379 roots6379 := by
  constructor <;> decide +kernel

def vertices6421 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(12841,1000080387871481),(16381,1000062046395214),(19423,1000058921452154),(37633,1000027572449712),(63487,1000016751271914),(131071,1000008629460369),(155383,1000007435716906),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(796141,1000002512120984),(1048447,1000001907585131),(1048573,1000001907355909),(1592281,1000001256060492)]
def roots6421 : List ℕ := [3,7,31,8191,12841,131071,262147,524287]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked6421 : Cert (fixed 6421) 2000000 vertices6421 roots6421 := by
  constructor <;> decide +kernel

def vertices6427 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(12853,1000079018613139),(16381,1000062046395214),(19423,1000058921452154),(37633,1000027572449712),(63487,1000016751271914),(131071,1000008629460369),(155383,1000007435716906),(205663,1000005862328178),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(398473,1000003509582833),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(1048447,1000001907585131),(1048573,1000001907355909),(1645183,1000001215670972)]
def roots6427 : List ℕ := [3,7,31,8191,12853,131071,205663,262147,524287]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked6427 : Cert (fixed 6427) 2000000 vertices6427 roots6427 := by
  constructor <;> decide +kernel

def vertices6547 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(13093,1000088118184651),(16381,1000062046395214),(19423,1000058921452154),(37633,1000027572449712),(63487,1000016751271914),(104743,1000011740598108),(131071,1000008629460369),(155383,1000007435716906),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(837943,1000002193399790),(1048447,1000001907585131),(1048573,1000001907355909)]
def roots6547 : List ℕ := [3,7,31,8191,13093,131071,262147,524287]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked6547 : Cert (fixed 6547) 2000000 vertices6547 roots6547 := by
  constructor <;> decide +kernel

def vertices6691 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(13381,1000075732904866),(16381,1000062046395214),(19423,1000058921452154),(37633,1000027572449712),(53527,1000029023530402),(63487,1000016751271914),(107053,1000010341176801),(131071,1000008629460369),(155383,1000007435716906),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(1048447,1000001907585131),(1048573,1000001907355909)]
def roots6691 : List ℕ := [3,7,31,8191,13381,53527,131071,262147,524287]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked6691 : Cert (fixed 6691) 2000000 vertices6691 roots6691 := by
  constructor <;> decide +kernel

def vertices6709 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(13417,1000117461733043),(16381,1000062046395214),(19423,1000058921452154),(26833,1000042926223896),(37633,1000027572449712),(63487,1000016751271914),(131071,1000008629460369),(155383,1000007435716906),(214663,1000005658469322),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(415957,1000004606149922),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(831913,1000002202049974),(1048447,1000001907585131),(1048573,1000001907355909)]
def roots6709 : List ℕ := [3,7,31,8191,13417,131071,262147,524287]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked6709 : Cert (fixed 6709) 2000000 vertices6709 roots6709 := by
  constructor <;> decide +kernel

def vertices6841 : List (ℕ×ℕ) := [(3,1687082911875820),(5,1265312183906865),(7,1147982351242098),(19,1054426819922387),(31,1032285539304208),(223,1004484557336835),(607,1001705478926267),(8191,1000183216180285),(13681,1000137299670840),(16381,1000061123502528),(19423,1000057937020138),(27361,1000064200906063),(37633,1000026616200951),(54721,1000027651523674),(54727,1000027461491407),(63487,1000016259116168),(109441,1000009376832479),(109453,1000009188807196),(131071,1000007913302930),(155383,1000006451335571),(218887,1000004726960820),(253951,1000005922288006),(262111,1000005842002448),(262147,1000003949487067),(507901,1000001984512669),(524221,1000002026817176),(524287,1000002876656180),(602143,1000001676360101),(875647,1000001802239995),(1048447,1000001446313189),(1048573,1000000969302060),(1751263,1000000586641470),(1751293,1000000660226534),(2031583,1000000507852006),(2096893,1000000492521063),(3393073,1000000310343097),(3502207,1000000301159241),(3936193,1000000301434171),(4063231,1000000261734566),(4194271,1000000283848025),(6365311,1000000251277295),(6785341,1000000239486881),(7004383,1000000158392753),(8125471,1000000138694791),(8126401,1000000200208571),(8126431,1000000200207890),(8304973,1000000136034786),(8388703,1000000134832942),(8662657,1000000188782048),(9943873,1000000116189440),(12730621,1000000094175765),(13570681,1000000092110339),(14010343,1000000089219803),(14157823,1000000086257330),(15744961,1000000079137385),(16249951,1000000077163649),(16252801,1000000077152857),(16252861,1000000077152630),(16608733,1000000075834290),(16775071,1000000119224540),(16775167,1000000075236927),(16777183,1000000075229763),(16777471,1000000075228740),(17325313,1000000073344016),(17326207,1000000102199060),(19886533,1000000065910287),(22179133,1000000060712426),(24406903,1000000056597016),(27142111,1000000052468119),(27144343,1000000052465090),(28020703,1000000051312899),(31489543,1000000047381575),(32505727,1000000046388811),(32505793,1000000046388748),(33548287,1000000045432782),(33550141,1000000059612270),(33554167,1000000045427559),(34652413,1000000044483020),(39778303,1000000040764334),(45686461,1000000043776648),(54286207,1000000034045886),(54290113,1000000034044561),(56041471,1000000033468929),(64999807,1000000030769323),(65003713,1000000030767474),(65011447,1000000030763814),(67100281,1000000029806135),(67108351,1000000029802551),(69304831,1000000028858018),(77070463,1000000025950280),(91372921,1000000021888324),(94318087,1000000021204841),(97622263,1000000020487131),(97632967,1000000020484885),(101844991,1000000019637687),(108565447,1000000018422068),(112082743,1000000017843961),(116916223,1000000017106267),(116917561,1000000017106071)]
def roots6841 : List ℕ := [3,7,31,8191,13681,54727,131071,262147,524287,875647,16777471,56041471]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked6841 : Cert (fixed 6841) 128000000 vertices6841 roots6841 := by
  constructor <;> decide +kernel

def vertices6961 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(13921,1000072833991811),(16381,1000062046395214),(19423,1000058921452154),(37633,1000027572449712),(63487,1000016751271914),(131071,1000008629460369),(155383,1000007435716906),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(431581,1000003317064468),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(1048447,1000001907585131),(1048573,1000001907355909),(1726327,1000001158529734)]
def roots6961 : List ℕ := [3,7,31,8191,13921,131071,262147,524287]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked6961 : Cert (fixed 6961) 2000000 vertices6961 roots6961 := by
  constructor <;> decide +kernel

def vertices6967 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(13933,1000072893572021),(16381,1000062046395214),(19423,1000058921452154),(37633,1000027572449712),(63487,1000016751271914),(131071,1000008629460369),(155383,1000007435716906),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(1048447,1000001907585131),(1048573,1000001907355909),(1783423,1000001121439570)]
def roots6967 : List ℕ := [3,7,31,8191,13933,131071,262147,524287]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked6967 : Cert (fixed 6967) 2000000 vertices6967 roots6967 := by
  constructor <;> decide +kernel

def vertices7219 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(14437,1000072431271282),(16381,1000062046395214),(19423,1000058921452154),(37633,1000027572449712),(57751,1000018397969731),(63487,1000016751271914),(131071,1000008629460369),(155383,1000007435716906),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(461983,1000003164583979),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(924031,1000002082215857),(1048447,1000001907585131),(1048573,1000001907355909),(1790311,1000001117124968),(1848031,1000001082233514)]
def roots7219 : List ℕ := [3,7,31,8191,14437,57751,131071,262147,524287,924031]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked7219 : Cert (fixed 7219) 2000000 vertices7219 roots7219 := by
  constructor <;> decide +kernel

def vertices7297 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(14593,1000069526074146),(16381,1000062046395214),(19423,1000058921452154),(37633,1000027572449712),(63487,1000016751271914),(131071,1000008629460369),(155383,1000007435716906),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(1048447,1000001907585131),(1048573,1000001907355909)]
def roots7297 : List ℕ := [3,7,31,8191,14593,131071,262147,524287]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked7297 : Cert (fixed 7297) 2000000 vertices7297 roots7297 := by
  constructor <;> decide +kernel

def vertices7369 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(14737,1000107029802829),(16381,1000062046395214),(19423,1000058921452154),(29473,1000039170729019),(37633,1000027572449712),(63487,1000016751271914),(131071,1000008629460369),(155383,1000007435716906),(235783,1000005241192114),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(456877,1000004283166240),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(913753,1000002094388747),(943231,1000002060186742),(1048447,1000001907585131),(1048573,1000001907355909)]
def roots7369 : List ℕ := [3,7,31,8191,14737,131071,262147,524287,943231]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked7369 : Cert (fixed 7369) 2000000 vertices7369 roots7369 := by
  constructor <;> decide +kernel

def vertices7411 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(14821,1000119136105094),(16381,1000062046395214),(19423,1000058921452154),(29641,1000051660788935),(37633,1000027572449712),(59281,1000017923130855),(63487,1000016751271914),(131071,1000008629460369),(155383,1000007435716906),(237151,1000005216726896),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(1048447,1000001907585131),(1048573,1000001907355909),(1837741,1000001088293230),(1896991,1000001054301815),(1897087,1000001054248464)]
def roots7411 : List ℕ := [3,7,31,8191,14821,131071,237151,262147,524287]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked7411 : Cert (fixed 7411) 2000000 vertices7411 roots7411 := by
  constructor <;> decide +kernel

def vertices7507 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(15013,1000075935755144),(16381,1000062046395214),(19423,1000058921452154),(37633,1000027572449712),(63487,1000016751271914),(120103,1000009326195016),(131071,1000008629460369),(155383,1000007435716906),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(465433,1000003148539103),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(1048447,1000001907585131),(1048573,1000001907355909)]
def roots7507 : List ℕ := [3,7,31,8191,15013,131071,262147,524287]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked7507 : Cert (fixed 7507) 2000000 vertices7507 roots7507 := by
  constructor <;> decide +kernel

def vertices7537 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(15073,1000067343859882),(16381,1000062046395214),(19423,1000058921452154),(37633,1000027572449712),(63487,1000016751271914),(131071,1000008629460369),(155383,1000007435716906),(241183,1000005146233359),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(467293,1000003139987118),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(1048447,1000001907585131),(1048573,1000001907355909)]
def roots7537 : List ℕ := [3,7,31,8191,15073,131071,241183,262147,524287]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked7537 : Cert (fixed 7537) 2000000 vertices7537 roots7537 := by
  constructor <;> decide +kernel

def vertices7561 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(15121,1000100269875304),(16381,1000062046395214),(19423,1000058921452154),(30241,1000034134425636),(37633,1000027572449712),(63487,1000016751271914),(131071,1000008629460369),(155383,1000007435716906),(241951,1000005133072399),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(468781,1000003133194392),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(937501,1000002066666596),(1048447,1000001907585131),(1048573,1000001907355909),(1874941,1000001066700802)]
def roots7561 : List ℕ := [3,7,31,8191,15121,131071,241951,262147,524287]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked7561 : Cert (fixed 7561) 2000000 vertices7561 roots7561 := by
  constructor <;> decide +kernel

def vertices7621 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(15241,1000066612558232),(16381,1000062046395214),(19423,1000058921452154),(37633,1000027572449712),(63487,1000016751271914),(131071,1000008629460369),(155383,1000007435716906),(243871,1000007150811599),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(487741,1000003050270533),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(1048447,1000001907585131),(1048573,1000001907355909)]
def roots7621 : List ℕ := [3,7,31,8191,15241,131071,243871,262147,524287]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked7621 : Cert (fixed 7621) 2000000 vertices7621 roots7621 := by
  constructor <;> decide +kernel

def vertices7639 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(15277,1000103281802450),(16381,1000062046395214),(19423,1000058921452154),(30553,1000037821448882),(37633,1000027572449712),(63487,1000016751271914),(131071,1000008629460369),(155383,1000007435716906),(244423,1000005091272098),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(473617,1000003111412809),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(977791,1000002022714466),(1048447,1000001907585131),(1048573,1000001907355909)]
def roots7639 : List ℕ := [3,7,31,8191,15277,131071,262147,524287,977791]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked7639 : Cert (fixed 7639) 2000000 vertices7639 roots7639 := by
  constructor <;> decide +kernel

def vertices7681 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(15361,1000074238088651),(16381,1000062046395214),(19423,1000058921452154),(37633,1000027572449712),(63487,1000016751271914),(122887,1000009137565406),(131071,1000008629460369),(155383,1000007435716906),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(952381,1000002100002102),(1048447,1000001907585131),(1048573,1000001907355909),(1904761,1000001050001051),(1966207,1000001017187416)]
def roots7681 : List ℕ := [3,7,31,8191,15361,131071,262147,524287]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked7681 : Cert (fixed 7681) 2000000 vertices7681 roots7681 := by
  constructor <;> decide +kernel

def vertices7687 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(15373,1000066049177129),(16381,1000062046395214),(19423,1000058921452154),(37633,1000027572449712),(63487,1000016751271914),(131071,1000008629460369),(155383,1000007435716906),(245983,1000005065325653),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(1048447,1000001907585131),(1048573,1000001907355909)]
def roots7687 : List ℕ := [3,7,31,8191,15373,131071,245983,262147,524287]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked7687 : Cert (fixed 7687) 2000000 vertices7687 roots7687 := by
  constructor <;> decide +kernel

def vertices7867 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(15733,1000072506391872),(16381,1000062046395214),(19423,1000058921452154),(37633,1000027572449712),(63487,1000016751271914),(125863,1000008945154653),(131071,1000008629460369),(155383,1000007435716906),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(1048447,1000001907585131),(1048573,1000001907355909)]
def roots7867 : List ℕ := [3,7,31,8191,15733,131071,262147,524287]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked7867 : Cert (fixed 7867) 2000000 vertices7867 roots7867 := by
  constructor <;> decide +kernel

def vertices7951 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(15901,1000075681792992),(16381,1000062046395214),(19423,1000058921452154),(37633,1000027572449712),(63487,1000016751271914),(63607,1000016721555804),(127207,1000012791862052),(131071,1000008629460369),(155383,1000007435716906),(253951,1000006906668820),(254413,1000004930620684),(262111,1000006722782950),(262147,1000004814657426),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(1048447,1000001907585131),(1048573,1000001907355909)]
def roots7951 : List ℕ := [3,7,31,8191,15901,63607,131071,262147,524287]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked7951 : Cert (fixed 7951) 2000000 vertices7951 roots7951 := by
  constructor <;> decide +kernel

def vertices8017 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(16033,1000063371421444),(16381,1000062046395214),(19423,1000058921452154),(37633,1000027572449712),(63487,1000016751271914),(131071,1000008629460369),(155383,1000007435716906),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(1048447,1000001907585131),(1048573,1000001907355909)]
def roots8017 : List ℕ := [3,7,31,8191,16033,131071,262147,524287]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked8017 : Cert (fixed 8017) 2000000 vertices8017 roots8017 := by
  constructor <;> decide +kernel

def vertices8167 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(16333,1000062225800527),(16381,1000062046395214),(19423,1000058921452154),(37633,1000027572449712),(63487,1000016751271914),(131071,1000008629460369),(155383,1000007435716906),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(1048447,1000001907585131),(1048573,1000001907355909)]
def roots8167 : List ℕ := [3,7,31,8191,16333,131071,262147,524287]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked8167 : Cert (fixed 8167) 2000000 vertices8167 roots8167 := by
  constructor <;> decide +kernel

def vertices8191 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(16381,1000062046395214),(19423,1000058921452154),(37633,1000027572449712),(63487,1000016751271914),(131071,1000008629460369),(155383,1000007435716906),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(1048447,1000001907585131),(1048573,1000001907355909)]
def roots8191 : List ℕ := [3,7,31,16381,131071,262111,262147,524287,1048447]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked8191 : Cert (fixed 8191) 2000000 vertices8191 roots8191 := by
  constructor <;> decide +kernel

def vertices8209 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(16381,1000062046395214),(16417,1000092371577377),(19423,1000058921452154),(32833,1000031457192459),(37633,1000027572449712),(63487,1000016751271914),(131071,1000008629460369),(155383,1000007435716906),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(507901,1000002968889607),(508957,1000002964804493),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(1048447,1000001907585131),(1048573,1000001907355909)]
def roots8209 : List ℕ := [3,7,31,8191,16417,131071,262147,524287]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked8209 : Cert (fixed 8209) 2000000 vertices8209 roots8209 := by
  constructor <;> decide +kernel

def vertices8329 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(16381,1000062046395214),(16657,1000061034880231),(19423,1000058921452154),(37633,1000027572449712),(63487,1000016751271914),(131071,1000008629460369),(155383,1000007435716906),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(1048447,1000001907585131),(1048573,1000001907355909),(1066111,1000001875979027)]
def roots8329 : List ℕ := [3,7,31,8191,16657,131071,262147,524287,1066111]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked8329 : Cert (fixed 8329) 2000000 vertices8329 roots8329 := by
  constructor <;> decide +kernel

def vertices8527 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(16381,1000062046395214),(17053,1000059640767021),(19423,1000058921452154),(37633,1000027572449712),(63487,1000016751271914),(131071,1000008629460369),(155383,1000007435716906),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(272863,1000004664846462),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(528673,1000002891530304),(602143,1000002660736736),(1048447,1000001907585131),(1048573,1000001907355909)]
def roots8527 : List ℕ := [3,7,31,8191,17053,131071,262147,272863,524287]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked8527 : Cert (fixed 8527) 2000000 vertices8527 roots8527 := by
  constructor <;> decide +kernel

def vertices8539 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(16381,1000062046395214),(17077,1000060447386218),(19423,1000058921452154),(37633,1000027572449712),(63487,1000016751271914),(68311,1000022958578843),(131071,1000008629460369),(136621,1000008319526281),(155383,1000007435716906),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(1048447,1000001907585131),(1048573,1000001907355909),(1058773,1000001888980820),(1092991,1000001829842908)]
def roots8539 : List ℕ := [3,7,31,8191,17077,68311,131071,262147,524287,1092991]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked8539 : Cert (fixed 8539) 2000000 vertices8539 roots8539 := by
  constructor <;> decide +kernel

def vertices8629 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(16381,1000062046395214),(17257,1000087923854780),(19423,1000058921452154),(34513,1000029974618260),(37633,1000027572449712),(63487,1000016751271914),(69031,1000015486259797),(131071,1000008629460369),(155383,1000007435716906),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(1048447,1000001907585131),(1048573,1000001907355909),(1069933,1000001869277674),(1104511,1000001810757712)]
def roots8629 : List ℕ := [3,7,31,8191,17257,69031,131071,262147,524287,1104511]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked8629 : Cert (fixed 8629) 2000000 vertices8629 roots8629 := by
  constructor <;> decide +kernel

def vertices8941 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(16381,1000062046395214),(17881,1000056925339747),(19423,1000058921452154),(37633,1000027572449712),(63487,1000016751271914),(71527,1000021971269390),(131071,1000008629460369),(143053,1000007990423130),(155383,1000007435716906),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(1048447,1000001907585131),(1048573,1000001907355909)]
def roots8941 : List ℕ := [3,7,31,8191,17881,71527,131071,262147,524287]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked8941 : Cert (fixed 8941) 2000000 vertices8941 roots8941 := by
  constructor <;> decide +kernel

def vertices9091 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(16381,1000062046395214),(18181,1000056776849240),(19423,1000058921452154),(37633,1000027572449712),(63487,1000016751271914),(72727,1000014750065313),(131071,1000008629460369),(155383,1000007435716906),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(1048447,1000001907585131),(1048573,1000001907355909),(1127221,1000001774276539)]
def roots9091 : List ℕ := [3,7,31,8191,18181,72727,131071,262147,524287]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked9091 : Cert (fixed 9091) 2000000 vertices9091 roots9091 := by
  constructor <;> decide +kernel

def vertices9109 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(16381,1000062046395214),(18217,1000083343013203),(19423,1000058921452154),(36433,1000028447671068),(37633,1000027572449712),(63487,1000016751271914),(72871,1000014722893881),(131071,1000008629460369),(155383,1000007435716906),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(1048447,1000001907585131),(1048573,1000001907355909),(1165951,1000001715339423)]
def roots9109 : List ℕ := [3,7,31,8191,18217,72871,131071,262147,524287,1165951]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked9109 : Cert (fixed 9109) 2000000 vertices9109 roots9109 := by
  constructor <;> decide +kernel

def vertices9319 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(16381,1000062046395214),(18637,1000081487296435),(19423,1000058921452154),(37273,1000027829098812),(37633,1000027572449712),(63487,1000016751271914),(74551,1000024474123161),(131071,1000008629460369),(149101,1000011060338498),(155383,1000007435716906),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(298201,1000004353446166),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(1048447,1000001907585131),(1048573,1000001907355909),(1192831,1000001676684859)]
def roots9319 : List ℕ := [3,7,31,8191,18637,74551,131071,262147,524287,1192831]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked9319 : Cert (fixed 9319) 2000000 vertices9319 roots9319 := by
  constructor <;> decide +kernel

def vertices10321 : List (ℕ×ℕ) := [(3,1687084572598035),(5,1265313429448526),(7,1147983210762333),(19,1054427857873771),(31,1032286526399703),(223,1004485309417041),(607,1001706464980082),(8191,1000184139185642),(16381,1000062046395214),(19423,1000058921452154),(20641,1000085785879532),(37633,1000027572449712),(41281,1000037336805514),(63487,1000016751271914),(82561,1000013112268505),(82567,1000019681135330),(131071,1000008629460369),(155383,1000007435716906),(165133,1000007569667435),(253951,1000006906668820),(262111,1000006722782950),(262147,1000004814657426),(330247,1000005542066306),(330271,1000004027819579),(507901,1000002968889607),(524221,1000002907594317),(524287,1000003814711818),(602143,1000002660736736),(660493,1000002514022102),(1048447,1000001907585131),(1048573,1000001907355909),(1321063,1000001513933487)]
def roots10321 : List ℕ := [3,7,31,8191,20641,82567,131071,262147,330271,524287]

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 64000 in
theorem checked10321 : Cert (fixed 10321) 2000000 vertices10321 roots10321 := by
  constructor <;> decide +kernel

end SevenProof

namespace SevenProof
open Finset

theorem fixed_primes {p : ℕ} (hp : p.Prime) (lo : 5≤p) :
    ∀s∈(fixed p).toFinset,s.Prime ∧ 5≤ s := by
  intro s m
  simp only [fixed,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨hp,lo⟩
  · exact ⟨by norm_num,by decide⟩
  · exact ⟨Force607.prime4365089,by decide⟩
  · exact ⟨Force607.prime58689313,by decide⟩
  · exact ⟨Force607.prime38899171806337,by decide⟩
  · exact ⟨Force607.prime731762088686190817,by decide⟩
  · exact ⟨Force607.prime7941317009635833532183463618657,by decide⟩

theorem finish (certs : ∀p∈([5749,5839,5851,6037,6079,6121,6151,6211,6217,6229,6271,6277,6301,6361,6379,6421,6427,6547,6691,6709,6841,6961,6967,7219,7297,7369,7411,7507,7537,7561,7621,7639,7681,7687,7867,7951,8017,8167,8191,8209,8329,8527,8539,8629,8941,9091,9109,9319,10321]:List ℕ),p.Prime ∧ 5≤p ∧
    ∃ L t rs,Cert (fixed p) L t rs) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro p listed S P base absent info close unique sq
  obtain ⟨hp,lo,L,t,rs,cert⟩ := certs p listed
  have same : (fixed p).toFinset=insert p ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) := by simp [fixed]
  have law : Law (fixed p).toFinset P := by
    rw [same]
    exact ⟨base,absent,info,close,unique,sq⟩
  simpa only [coeff,a,same] using verified cert (fixed_primes hp lo) law

end SevenProof

namespace SevenProof
set_option maxRecDepth 12000 in
theorem certificate_for_every_case : ∀p∈([5749,5839,5851,6037,6079,6121,6151,6211,6217,6229,6271,6277,6301,6361,6379,6421,6427,6547,6691,6709,6841,6961,6967,7219,7297,7369,7411,7507,7537,7561,7621,7639,7681,7687,7867,7951,8017,8167,8191,8209,8329,8527,8539,8629,8941,9091,9109,9319,10321]:List ℕ),p.Prime ∧ 5≤p ∧ ∃ L t rs, Cert (fixed p) L t rs := by
  intro p m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by norm_num,by decide,_,_,_,checked5749⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked5839⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked5851⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked6037⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked6079⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked6121⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked6151⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked6211⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked6217⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked6229⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked6271⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked6277⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked6301⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked6361⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked6379⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked6421⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked6427⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked6547⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked6691⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked6709⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked6841⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked6961⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked6967⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked7219⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked7297⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked7369⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked7411⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked7507⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked7537⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked7561⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked7621⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked7639⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked7681⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked7687⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked7867⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked7951⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked8017⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked8167⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked8191⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked8209⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked8329⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked8527⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked8539⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked8629⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked8941⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked9091⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked9109⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked9319⟩
  · exact ⟨by norm_num,by decide,_,_,_,checked10321⟩

end SevenProof

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1_H2_R1_H1_R1.H1 := SevenProof.finish SevenProof.certificate_for_every_case

namespace SevenProof
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2.Erdos1052H3R1H2


set_option maxRecDepth 10000 in
set_option maxHeartbeats 700000 in
theorem support_bounds {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (adm : ∀z∈S,128≤z ∧ S.card+3≤z)
    (prod : ∏z∈S,(((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (small : ∀q : ℕ,q.Prime → q∣n → q<2100 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607)
    (h607 : 607∣n) (h223 : 223∣n) (h3967 : ¬3967∣n) (h80 : 80≤padicValNat 2 n)
    (two : 2≤S.card) (fermat : 65537^2∣n) (fe : n.factorization 65537%32=16)
    (other : ∃ p∈S,p≠65537 ∧ p<2000000) : 8≤S.card ∧ S.card≤14 := by
  classical
  have h48 : 48≤padicValNat 2 n := le_trans (by decide : 48≤80) h80
  have known := Force607.six h hs adm prod h5 h19 small fermat fe
  have cap := Seven607.support_cap h hs adm prod h3 h5 h7 h19 h31 small h607 h223 h3967 h48 fermat two
  refine ⟨?_,cap⟩
  by_contra! eight
  have finite := finish certificate_for_every_case
  obtain ⟨p,mp,ne,lt⟩ := other
  have out : p∉({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    clear * - ne lt
    omega
  have sub := Finset.insert_subset mp known
  have count := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem out,show ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ).card=6 by decide] at count
  have seven : S.card=7 := by clear * - count eight; omega
  have shape : insert p ({65537,4365089,58689313,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ)=S := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_insert_of_notMem out,seven]; decide)
  have listed := Seven607.seventh h hs adm prod h3 h5 h7 h19 h31 small h607 h223 h3967 h48
    fermat seven known mp ne lt
  have h2 : 2∣n := dvd_of_one_le_padicValNat (le_trans (by decide : 1≤48) h48)
  have hN : ∀ z∈S,z.Prime ∧ 128≤z ∧ S.card+3≤z := fun z mz => ⟨((hs z).mp mz).1,adm z mz⟩
  have hNb := adm_ge_2100 hN prod
  obtain ⟨K,K',P,hP,hK,hKK,hKr,E,hmem⟩ := setup7 h hs h2
  obtain ⟨parent,_,unique,_,_,square,_,_⟩ := facts hP hK E
  have member (q : ℕ) (hq : q.Prime) (d : q∣n) (low : q<2100) (odd : q≠2) : q∈P :=
    (hmem q).mpr ⟨hq,odd,d,big_notMem hNb low⟩
  have core : ({3,5,7,19,31,223,607} : Finset ℕ)⊆P := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨member 3 (by decide) h3 (by decide) (by decide),
      member 5 (by decide) h5 (by decide) (by decide), member 7 (by decide) h7 (by decide) (by decide),
      member 19 (by decide) h19 (by decide) (by decide),member 31 (by decide) h31 (by decide) (by decide),
      member 223 (by norm_num) h223 (by decide) (by decide),member 607 (by norm_num) h607 (by decide) (by decide)⟩
  have cheap := finite p listed P core (fun mq => h3967 ((hmem 3967).mp mq).2.2.1)
  rw [shape] at cheap
  have inputs (q : ℕ) (mq : q∈P) : q.Prime ∧ q≠2 ∧ q∉S ∧ (q<2100 → q∈({3,5,7,19,31,223,607}:Finset ℕ)) := by
    obtain ⟨pr,odd,d,missing⟩ := (hmem q).mp mq
    refine ⟨pr,odd,missing,fun low => ?_⟩
    have inCore := small q pr d low
    simp only [Finset.mem_insert,Finset.mem_singleton]
    clear * - odd inCore
    tauto
  have strict := cheap inputs parent unique square
  have Kpos := K_pos hN hK
  have hpos (q : ℕ) (mq : q∈P) := (hP q mq).1.pos
  let m := padicValNat 2 n
  have hKq : (0 : ℚ) < K := by exact_mod_cast Kpos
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
  have seed : 1+1/(2:ℚ)^m ≤ 1+1/(2:ℚ)^80 := by
    have low : (2:ℚ)^80 ≤ (2:ℚ)^m := pow_le_pow_right₀ (by norm_num) h80
    have inv := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^80) low
    linarith only [inv]
  have ratio : (0:ℚ)≤(K':ℚ)/K := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have comparison := mul_le_mul_of_nonneg_right
    (mul_le_mul seed hKr ratio (by norm_num : (0:ℚ)≤1+1/(2:ℚ)^80)) (Finset.prod_nonneg (s:=P)
      (fun q _ => (add_nonneg zero_le_one (div_nonneg zero_le_one (Nat.cast_nonneg q)) : (0:ℚ)≤1+1/(q:ℚ))))
  rw [hEq] at comparison
  exact (not_lt_of_ge comparison) strict

end SevenProof
