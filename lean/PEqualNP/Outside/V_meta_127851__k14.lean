import PEqualNP.Defs
-- Generic level-certificate engine reused from BeatWolf (PR #143394, V_meta_127919__k14.lean, Apache-2.0).
namespace PEqualNP.Outside.V_meta_127851__k14_aux
set_option maxHeartbeats 0
set_option maxRecDepth 65536

open Nat (add mul div mod beq blt land lor xor)
open PEqualNP.CircuitLowerBounds
abbrev Sig:=BitVec 64
abbrev Row:=Fin 64
def zero : Sig:=0
def one : Sig:=BitVec.allOnes 64
def neg (a : Sig) : Sig:= ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop:=a≠zero∧a≠one
def allowed (u : Bool) (d : Nat) : Prop:=d < 2∨(u=true∧d < 4)
def flipOp (d : Nat) : Nat:=if d=2 then 3 else if d=3 then 2 else d
theorem z17 {u d} (h : allowed u d) : d=0∨d=1∨(u=true∧d=2)∨(u=true∧d=3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0∨d=1∨d=2∨d=3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem z136 {u d} (h : allowed u d) (a b : Sig) : bin d a b=bin (flipOp d) b a:=by
  rcases z17 h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bin,flipOp,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem z179 {u d} (h : allowed u d) : allowed u (flipOp d)∧flipOp (flipOp d)=d:=by
  rcases z17 h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def z26 (u : Bool) (target : Sig) : Nat→Finset Sig→Prop
  | 0,S => S={target}∧proper target
  | k + 1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat),allowed u d∧S=insert a (insert b U) ∧ proper a∧proper b∧a≠b ∧ bin d a b ∉ insert a (insert b U)∧z26 u target k (insert (bin d a b) U)
theorem z26.stop {u} {target : Sig} (hp : proper target) : z26 u target 0 {target}:=⟨rfl,hp⟩
theorem z26.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a≠b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : z26 u target k (insert (bin d a b) U)) :
    z26 u target (k + 1) (insert a (insert b U)) :=⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem z26.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig),z26 u target k S→Prop}
    (stop : ∀ (hp : proper target),motive 0 {target} (z26.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a≠b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : z26 u target k (insert (bin d a b) U)),motive k (insert (bin d a b) U) tail → motive (k + 1) (insert a (insert b U)) (z26.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : z26 u target k S) : motive k S h:=by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩:=h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : z26 u target k S) : ∀ a ∈ S,proper a:=by
  induction h using z26.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : z26 u target k S) : S.card≤k + 1:=by
  induction h using z26.ind with
  | stop hp => simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U:=fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
    have h2:=Finset.card_insert_le (a:=b) (s:=U)
    omega
def bit (i : Row) (a : Sig) : Bool:=a.getLsbD i.val
private lemma bit_zero (i) : bit i zero=false:=by simp only [bit,zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one=true:=by simp only [bit,one,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a)=!(bit i a):=by simp only [bit,neg,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =(if d=0 then bit i a&&bit i b else if d=1 then bit i a||bit i b else
      if d=2 then bit i a&&!(bit i b) else !(bit i a)&&bit i b):=by
  unfold bin
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem z32 {a b : Sig} (h : ∀ i,bit i a=bit i b) : a=b :=BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig:=if u&&bit 0 a then neg a else a
theorem z181 (a : Sig) : nrm false a=a:=rfl
theorem z197 (a : Sig) : bit 0 (nrm true a)=false:=by
  cases h : bit 0 a <;> simp only [nrm,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,bit_neg,Bool.not_true]
theorem z153 {u} {a : Sig} (h : bit 0 a=false) : nrm u a=a:=by simp only [nrm,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem neg_neg' (a : Sig) : neg (neg a)=a:=by simp only [neg,BitVec.not_not]
theorem z164 (a : Sig) : nrm true (neg a)=nrm true a:=by
  cases h : bit 0 a <;> simp only [nrm,bit_neg,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,neg_neg']
theorem z147 {a : Sig} (h : proper (neg a)) : proper a:=by
  refine ⟨?_,?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem z148 {u} {a : Sig} (h : proper (nrm u a)) : proper a:=by
  unfold nrm at h
  split at h
  · exact z147 h
  · exact h
def z50 (d : Bool) (a b : Sig):=if d then a ||| b else a &&& b
theorem z48 (i) (d : Bool) (a b : Sig) : bit i (z50 d a b) =(if d then bit i a||bit i b else bit i a&&bit i b):=by cases d <;> [simp only [z50,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and]; simp only [z50,bit,ite_true,BitVec.getLsbD_or]]
theorem z172 (d : Bool) (a b : Sig) :
    ∃ e,e < 4∧nrm true (z50 d a b)=bin e (nrm true a) (nrm true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply z32
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,z48,ha,hb,bit_bin,bit_neg,Bool.and_true,Bool.and_false,Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs:=g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (z50 false) one
  | .or => xs.foldr (z50 true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def z47 : List Gate→List Sig→List Sig
  | [],w => w
  | g::gs,w => z47 gs (w ++ [gv w g])
def z21 (w : List Sig) (v : Sig) : Prop:=v ∈ w∨¬proper v
def z69 (u : Bool) (w : List Sig) (v : Sig) : Prop:=z21 w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one=a∧bin 1 a zero=a ∧ bin 0 a zero=zero∧bin 1 a one=one ∧ bin 0 a a=a∧bin 1 a a=a∧bin 2 a a=zero∧bin 3 a a=zero∧bin 2 a zero=a ∧ bin 3 zero a=a∧bin 2 zero a=zero∧bin 3 a zero=zero∧bin 0 zero a=zero∧bin 1 zero a=a ∧ bin 0 one a=a∧bin 1 one a=one:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply z32 <;> intro i <;>
    simp only [bit_bin,bit_zero,bit_one,Nat.reduceEqDiff,ite_false,ite_true,Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma neg_laws : neg zero=one∧neg one=zero:=by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : z21 w a) :
    a=zero∨a=one∨a ∈ w∧proper a:=by
  by_cases hz : a=zero
  · exact Or.inl hz
  by_cases ho : a=one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)
def z65 (u : Bool) (w : List Sig) (z : Sig) : Prop :=∃ d a b,allowed u d∧a ∈ w∧b ∈ w∧proper a∧proper b∧a≠b∧z=bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : z21 w a) (hb : z21 w b)
    (no : u=true→a≠one∧b≠one) :
    z21 w (bin d a b)∨z65 u w (bin d a b):=by
  have rz : z21 w zero:=Or.inr (fun h => h.1 rfl)
  have ro : z21 w one:=Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases z17 hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases z17 hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases z17 hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases z17 hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases z17 hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem z90 (a : Sig) : nrm true a≠one:=by
  intro h
  have:=z197 a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem z119 {u w a b} (d : Bool) (ha : z69 u w a) (hb : z69 u w b) :
    z69 u w (z50 d a b)∨z65 u w (nrm u (z50 d a b)):=by
  cases u
  · have e : z50 d a b=bin (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold z69
    simp only [z181] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=z172 d a b
    unfold z69
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨z90 a,z90 b⟩)
theorem z51 {u w} {v : Sig} (h : v=zero∨v=one) : z69 u w v:=by
  refine Or.inr fun hp => ?_
  have:=z148 hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : z69 u (w.map (nrm u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact z51 (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem z187 {w a} (h : z69 true w a) : z69 true w (neg a):=by
  unfold z69
  rwa [z164]
def z23 (g : Gate) : Bool:=match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)∧g.inputs.length≤2)
    (mono : u=false→z23 g=false) :
    z69 u (w.map (nrm u)) (gv w g)∨(z23 g=false∧z65 u (w.map (nrm u)) (nrm u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d : Bool) : z69 u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (z50 d) (if d then zero else one)) ∨ z65 u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (z50 d) (if d then zero else one))):=by
    have unit (v : Sig) : z50 d v (if d then zero else one)=v:=by
      apply z32
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,z48,bit_one,Bool.and_true]; simp only [ite_true,z48,bit_zero,Bool.or_false]]
    cases l with
    | nil => exact Or.inl (z51 (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact z119 d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact z51 (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,neg_laws]))
    | cons i l => exact z187 (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : z26 u target k S)
    (hz : z21 w z∨(c=1∧z65 u w z)) (sub : ∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k'≤k + c∧z26 u target k' S'∧∀ a ∈ S',a ∈ w:=by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w∨a=z:=List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp:=live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U:=S.erase (bin d a b)
        have ht : z26 u target k (insert (bin d a b) U):=(Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U,v ∈ w:=by
          intro v hv
          obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U):=by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,z26.binary hd pa pb hab hf ht,fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a≠z:=fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)∧g.inputs.length≤2)
    (mono : u=false→∀ g ∈ gs,z23 g=false)
    (hp : proper target) (hout : target ∈ (z47 gs w).map (nrm u)) :
    ∃ k S,k≤gs.countP (fun g => !z23 g)∧z26 u target k S∧∀ a ∈ S,a ∈ w.map (nrm u):=by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},Nat.zero_le _,z26.stop hp,fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : z21 (w.map (nrm u)) (nrm u (gv w g)) ∨ ((if z23 g then 0 else 1)=1∧z65 u (w.map (nrm u)) (nrm u (gv w g))) :=rep.imp id (fun h => ⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : z23 g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false=bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g)=g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (z50 false _ _)=(_&&_)
      rw [z48]; exact congrArg (fun x => bit i (w.getD a zero)&&x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (z50 true _ _)=(_||_)
      rw [z48]; exact congrArg (fun x => bit i (w.getD a zero)||x) ih
  · cases l with
    | nil =>
      change bit i (neg zero)=!false
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (z47 gs w).map (bit i) =gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (z47 gs (w ++ [gv w g])).map _=_
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type):=R→Bool
def inv {R} (a : Wire R) : Wire R:=fun r => !(a r)
def z15 {R} (isOr : Bool) (a b : Wire R) : Wire R :=if isOr then fun r => a r||b r else fun r => a r&&b r
def z89 {R} (d : Nat) (a b : Wire R) : Wire R :=if d=0 then z15 false a b else if d=1 then z15 true a b else
    if d=2 then z15 false a (inv b) else z15 false (inv a) b
def z8 {R} (a : Wire R) : Prop:=∃ b : Bool,a=fun _ => b
noncomputable def z46 {R} (a : Wire R) : Nat:=by
  classical exact if z8 a then 1 else 0
noncomputable def z98 {R} (xs : List (Wire R)) : Nat:=(xs.map z46).sum
def z4 {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=v ∈ pool∨z8 v∨(u=true∧inv v ∈ pool)
def z106 {R} (u : Bool) (pool xs : List (Wire R)):=∀ a ∈ xs,z4 u pool a
def z13 {R} (u : Bool) (roots : List (Wire R)) : Nat→List (Wire R)→Prop
  | 0,b => b=roots
  | p + 1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R),z13 u roots p bank∧z4 u bank a ∧ z4 u bank b∧c=z15 op a b::bank
theorem z13.start {R u} {roots : List (Wire R)} : z13 u roots 0 roots:=rfl
theorem z13.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : z13 u roots p bank)
    (ha : z4 u bank a) (hb : z4 u bank b) : z13 u roots (p + 1) (z15 op a b::bank) :=⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem z13.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank,z13 u roots p bank→Prop}
    (start : motive 0 roots z13.start)
    (two : ∀ {p bank a b} (op : Bool) (h : z13 u roots p bank) (ha : z4 u bank a)
      (hb : z4 u bank b),motive p bank h → motive (p + 1) (z15 op a b::bank) (z13.two op h ha hb))
    {p bank} (h : z13 u roots p bank) : motive p bank h:=by
  induction p generalizing bank with
  | zero => obtain rfl:=h; exact start
  | succ p ih => obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩:=h; exact two op h ha hb (ih h)
def z14 {α : Type} (save : Bool) (x : α) (xs : List α):=if save then x::xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat→List (Wire R)→Prop
  | 0,zs => List.Perm [goal] zs
  | s + 1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)),allowed u op∧(a::b::rest).Perm zs ∧ Run u goal s (z89 op a b::z14 ka a (z14 kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal]:=List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs:=by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩:=h; exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (z89 op a b::z14 ka a (z14 kb b rest))) : Run u goal (s + 1) (a::b::rest) :=⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws,Run u goal s ws→Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs),motive s xs h→motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (z89 op a b::z14 ka a (z14 kb b rest))),motive s _ h→motive (s + 1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h:=by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩:=h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem z59 {R} (a : Wire R) (xs) : z98 (a::xs)=z46 a + z98 xs:=by simp only [z98,List.map_cons,List.sum_cons]
theorem z116 {R} (a : Wire R) (xs) (k : Bool) : z98 xs≤z98 (z14 k a xs):=by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem z33 {R} {a : Wire R} (h : z8 a) : z8 (inv a):=by obtain ⟨v,rfl⟩:=h; exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a:=by funext r; simp only [inv,Bool.not_not]
theorem z139 {R} (a : Wire R) : z46 (inv a)=z46 a:=by
  have : z8 (inv a) ↔ z8 a:=⟨fun h => inv_inv' a ▸ z33 h,z33⟩
  by_cases h : z8 a
  · simp only [z46,h,this.mpr h,ite_true]
  · simp only [z46,h,show ¬z8 (inv a) from fun x => h (this.mp x),ite_false]
theorem z58 {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : z4 u bank a) : z4 u bank (inv a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (z33 h))
  · exact Or.inl h
theorem z112 {R} {a b : Wire R} (op) (h : z8 a) (g : z8 b) : z8 (z15 op a b):=by
  obtain ⟨v,rfl⟩:=h; obtain ⟨w,rfl⟩:=g; cases op <;> exact ⟨_,rfl⟩
theorem z110 {R u} (op) {a b : Wire R} {bank}
    (h : z8 a∨z8 b) (ha : z4 u bank a) (hb : z4 u bank b) : z4 u bank (z15 op a b):=by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x; simp only [z15,Bool.false_eq_true,ite_false,Bool.false_and]⟩)
    · simpa only [z15,Bool.false_eq_true,ite_false,Bool.true_and] using hb
    · simpa only [z15,ite_true,Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true,by funext x; simp only [z15,ite_true,Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x; simp only [z15,Bool.false_eq_true,ite_false,Bool.and_false]⟩)
    · simpa only [z15,Bool.false_eq_true,ite_false,Bool.and_true] using ha
    · simpa only [z15,ite_true,Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true,by funext x; simp only [z15,ite_true,Bool.or_true]⟩)
theorem z37 {R u} {bank v} (w : Wire R) (h : z4 u bank v) : z4 u (w::bank) v :=h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem z154 {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : z13 u roots p bank)
    (ha : z4 u bank a) (hb : z4 u bank b) :
    ∃ q next,z13 u roots q next∧z4 u next (z15 op a b) ∧ (∀ v,z4 u bank v→z4 u next v)∧q + z46 a + z46 b≤p + 1 + z46 (z15 op a b):=by
  classical
  by_cases c : z8 a∨z8 b
  · refine ⟨p,bank,hp,z110 op c ha hb,fun _ h => h,?_⟩
    by_cases ca : z8 a <;> by_cases cb : z8 b
    · simp only [z46,ca,cb,z112 op ca cb,ite_true]; omega
    · simp only [z46,ca,cb,ite_true,ite_false]; omega
    · simp only [z46,ca,cb,ite_true,ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬z8 a:=fun h => c (Or.inl h)
    have cb : ¬z8 b:=fun h => c (Or.inr h)
    refine ⟨p + 1,_,z13.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h => z37 _ h,?_⟩
    simp only [z46,ca,cb,ite_false]; omega
theorem z100 {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : z4 u bank a) (hb : z4 u bank b) :
    ∃ op x y,z89 d a b=z15 op x y∧z4 u bank x∧z4 u bank y∧z46 x=z46 a∧z46 y=z46 b:=by
  rcases z17 hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,z58 hu hb,rfl,z139 b⟩
  · exact ⟨false,inv a,b,rfl,z58 hu ha,hb,z139 a,rfl⟩
theorem z142 {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : z13 u roots p bank)
    (ha : z4 u bank a) (hb : z4 u bank b) :
    ∃ q next,z13 u roots q next∧z4 u next (z89 d a b) ∧ (∀ v,z4 u bank v→z4 u next v)∧q + z46 a + z46 b≤p + 1 + z46 (z89 d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=z100 hd ha hb
  rw [e,← cx,← cy]
  exact z154 roots op hp hx hy
theorem z78 {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ z14 k a xs) : x=a∨x ∈ xs:=by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem z96 {R u} {goal : Wire R} (nc : ¬z8 goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : z13 u roots p bank) (hs : z106 u bank ws) :
    ∃ q next,z13 u roots q next∧z4 u next goal∧q + z98 ws≤p + s:=by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p,bank,hp,hs _ (List.mem_cons_self ..),by simp only [z98,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z46,nc,ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : z106 u bank _:=fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [z98,← (eq.map z46).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=z142 roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : z106 u T (z89 op a b::z14 ka a (z14 kb b rest)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases z78 hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (z78 hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have hlen:=z116 a (z14 kb b rest) ka
    have hlen':=z116 b rest kb
    rw [z59] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [z59,z59]
    omega
def z6 (a : Sig) : Wire Row:=fun r => bit r a
def z49 (f : Wire Row) : Sig:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem z41 (f : Wire Row) (r : Row) : bit r (z49 f)=f r:=by
  simp only [bit,z49,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem z57 (v : Sig) : z49 (z6 v)=v:=by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact z41 (z6 v) ⟨j,hj⟩
theorem z109 (f : Wire Row) : z6 (z49 f)=f:=by funext r; exact z41 f r
theorem z202 (a : Sig) : z6 (neg a)=inv (z6 a):=by funext r; exact bit_neg _ _
theorem z159 (d : Nat) (a b : Sig) : z6 (bin d a b)=z89 d (z6 a) (z6 b):=by
  funext r; simp only [z6,bit_bin,z89]; split_ifs <;> rfl
theorem z138 {α β : Type} (f : α→β) (d : Bool) (a : α) (l : List α) :
    (z14 d a l).map f=z14 d (f a) (l.map f):=by cases d <;> rfl
theorem z66 {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (z14 k a l).Nodup:=by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem z85 (k : Bool) (a : Sig) (l : List Sig) :
    (z14 k a l).toFinset=if k then insert a l.toFinset else l.toFinset:=by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)=U:=by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa,decide_eq_true bb,ite_true,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),fun hj => if ha : j=a then Or.inl ha else if hb : j=b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb,ha,hj⟩)⟩
  · simp only [decide_eq_true aa,decide_eq_false bb,ite_true,Bool.false_eq_true,ite_false,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),fun hj => if ha : j=a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj),ha,hj⟩⟩
  · simp only [decide_eq_false aa,decide_eq_true bb,Bool.false_eq_true,ite_false,ite_true,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),fun hj => if hb : j=b then Or.inl hb else Or.inr ⟨hb,fun ha => aa (ha ▸ hj),hj⟩⟩
  · simp only [decide_eq_false aa,decide_eq_false bb,Bool.false_eq_true,ite_false,Finset.mem_erase]
    exact ⟨fun ⟨_,_,hj⟩ => hj,fun hj => ⟨fun hb => bb (hb ▸ hj),fun ha => aa (ha ▸ hj),hj⟩⟩
theorem z141 {u} {T : Sig} {k S} (h : z26 u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset=S) : Run u (z6 T) k (v.map z6):=by
  classical
  induction h using z26.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v:=by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset,List.mem_singleton,Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest:=((U.erase a).erase b).toList
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let mid:=z14 kb b rest
    let tail:=z14 ka a mid
    have er : rest.toFinset=(U.erase a).erase b:=Finset.toList_toFinset _
    have ar : a ∉ rest:=fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest:=fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup:=Finset.nodup_toList _
    have bm:=z66 kb b rest hr br
    have am : a ∉ mid:=by
      cases h : kb
      · dsimp only [mid,z14]; rw [h]; exact ar
      · dsimp only [mid,z14]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd:=z66 ka a mid bm am
    have ht : tail.toFinset=U:=by
      change (z14 ka a (z14 kb b rest)).toFinset=U
      rw [z85,z85,er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bin d a b::z14 ka a (z14 kb b rest)).map z6) at progress
    rw [List.map_cons,z138,z138,z159] at progress
    have perm : (a::b::rest).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j=a then Or.inl ha' else if hb' : j=b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem z178 (f : Wire Row) : z49 (inv f)=neg (z49 f):=by
  rw [← z57 (neg (z49 f)),z202,z109]
theorem z133 (d : Bool) (f g : Wire Row) : z49 (z15 d f g)=z50 d (z49 f) (z49 g):=by
  apply z32; intro r; rw [z41,z48,z41,z41]; cases d <;> rfl
theorem z56 {u} {bank : List (Wire Row)} {a} (h : z4 u bank a) :
    z69 u ((bank.map z49).map (nrm u)) (z49 a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply z51
    cases b
    · exact Or.inl (z32 fun i => (z41 _ i).trans (bit_zero i).symm)
    · exact Or.inr (z32 fun i => (z41 _ i).trans (bit_one i).symm)
  · have:=z178 a
    refine Or.inl ?_
    rw [← z164,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem z101 {u} {roots : List (Wire Row)} {p bank}
    (h : z13 u roots p bank) {T k S} (run : z26 u T k S)
    (sub : ∀ a ∈ S,a ∈ (bank.map z49).map (nrm u)) :
    ∃ l V,l≤p + k∧z26 u T l V∧∀ a ∈ V,a ∈ (roots.map z49).map (nrm u):=by
  induction h using z13.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,z133] at sub
    have rep:=z119 d (z56 ha) (z56 hb)
    obtain ⟨k',S',hk,run',sub'⟩:=pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def z22 (a : Sig) : Bool:=!(bit 0 a)
theorem z163 {u} {w : List Sig} (h : w.all z22=true) : w.map (nrm u)=w:=by
  have e : w.map (nrm u)=w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact z153 (by have hw:=List.all_eq_true.mp h a ha; simp only [z22,Bool.not_eq_true'] at hw; exact hw)
  rw [e,List.map_id]
theorem z150 {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : z22 T=true) (nR : roots.all z22=true)
    (h : z13 u (roots.map z6) p bank) (hit : z4 u bank (z6 T)) :
    ∃ k S,k≤p∧z26 u T k S∧∀ a ∈ S,a ∈ roots:=by
  have hm:=z56 hit
  rw [z57] at hm
  unfold z69 at hm
  rw [z153 (by simp only [z22,Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem:=hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=z101 h (z26.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map z6).map z49=roots:=by simp only [List.map_map,Function.comp_def,z57,List.map_id']
  rw [e,z163 nR] at hs
  exact hs
theorem z45 {u T k S} (h : z26 u T k S) {r s : Row}
    (diff : bit r T≠bit s T) : ∃ a ∈ S,bit r a≠bit s a:=by
  induction h using z26.ind with
  | stop hp => exact ⟨_,Finset.mem_singleton_self _,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a=bit s a
      · refine ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,Finset.mem_insert_self ..,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem z76 {u T k S} (h : z26 u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S,v ∈ roots) (r s : Row) (diff : bit r T≠bit s T)
    (isolated : ∀ v ∈ roots,v≠a→bit r v=bit s v) : a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=z45 h diff
  by_cases veq : v=a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem z68 {u T k S} (h : z26 u T k S) (none : u=false) {r s : Row}
    (pos : bit r T=true) (negRow : bit s T=false) : ∃ a ∈ S,bit r a=true∧bit s a=false:=by
  induction h using z26.ind with
  | stop hp => exact ⟨_,Finset.mem_singleton_self _,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases z17 hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · simp only [ite_true,Bool.and_eq_true,Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a,Finset.mem_insert_self ..,hp.1,hn⟩
        · exact ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),hp.2,hn⟩
      · simp only [Nat.reduceEqDiff,ite_false,ite_true,Bool.or_eq_true,Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a,Finset.mem_insert_self ..,hp,hn.1⟩
        · exact ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),hp,hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=∀ p bank,z13 u (roots.map z6) p bank→z4 u bank (z6 T)→L≤p
def z7 (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop:=∀ k,k≤cap→¬z26 u T k S
def z87 (T : Sig) (roots : List Sig) (a : Sig) : Prop :=∃ r s : Row,bit r T≠bit s T∧∀ v ∈ roots,v≠a→bit r v=bit s v
theorem z86 {u roots T L} (hp : proper T) (nT : z22 T=true) (nR : roots.all z22=true)
    (essential : ∀ a ∈ roots,z87 T roots a)
    (noRun : z7 u T L roots.toFinset) : Lower u roots T (L + 1):=by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩:=z150 hp nT nR h ha
  have he : roots.toFinset=S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact z76 run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem z28 {v : Sig} (hv : proper v) : ¬z8 (z6 v):=by
  rintro ⟨b,h⟩
  have hr : z69 false [] v:=by
    apply z51
    cases b
    · exact Or.inl (z32 fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (z32 fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig:=BitVec.ofNat 64 a
def z39 : Nat:=18446744073709551615
def tbF (w p : Nat) : Bool:=beq (mod (div w (Nat.pow 2 p)) 2) 1
theorem z151 (w p : Nat) : tbF w p=w.testBit p:=by
  unfold tbF
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2==1)=(w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem z149 (r : Nat) : beq (mod r 2) 1=r.testBit 0:=by
  change (r % 2==1)=r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def z121 (w m : Nat) : Bool:=!(beq (land w m) 0)
def xN : Nat→Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=bif beq o 0 then land a b else bif beq o 1 then lor a b else
    bif beq o 2 then xor a (land a b) else xor b (land a b)
theorem z10 (r : Row) (a : Nat) : bit r (W a)=a.testBit r.val:=by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt,decide_true,Bool.true_and]
theorem z16 (a b i : Nat) : (land a b).testBit i=(a.testBit i&&b.testBit i):=Nat.testBit_and ..
theorem z34 (a b i : Nat) : (lor a b).testBit i=(a.testBit i||b.testBit i):=Nat.testBit_or ..
theorem z64 (a b i : Nat) : (xor a b).testBit i=(a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a≠b) : beq a b=false:=by
  cases e : beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem z53 (w p : Nat) : z121 w (Nat.pow 2 p)=w.testBit p:=by
  unfold z121
  cases hw : w.testBit p
  · have hz : land w (Nat.pow 2 p)=0:=Nat.eq_of_testBit_eq fun i => by
      rw [z16,show Nat.pow 2 p=2 ^ p from rfl,Nat.testBit_two_pow,Nat.zero_testBit]
      by_cases hi : p=i
      · subst hi; rw [hw]; rfl
      · simp only [hi,decide_false,Bool.and_false]
    rw [hz]; rfl
  · have hnz : land w (Nat.pow 2 p)≠0:=by
      intro hz
      have htb:=congrArg (fun z => z.testBit p) hz
      rw [z16,show Nat.pow 2 p=2 ^ p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,Bool.and_true,hw,Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b)=bin o (W a) (W b):=by
  apply z32; intro r; rw [bit_bin,z10,z10,z10]
  by_cases h0 : o=0
  · subst h0; exact z16 a b _
  by_cases h1 : o=1
  · subst h1; exact z34 a b _
  by_cases h2 : o=2
  · subst h2
    change (xor a (land a b)).testBit r.val=_
    rw [z64,z16]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0,nbeq h1,nbeq h2]; simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [z64,z16]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem z189 (u : Bool) (o : Nat) (h : (u||blt o 2)=true) : ∃ e,allowed u e∧∀ a b,bin o a b=bin e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩; simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o≠0:=by omega
      have h1 : o≠1:=by omega
      have h2 : o≠2:=by omega
      simp only [bin,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem W_full : W z39=one:=by
  apply z32; intro r; rw [z10,bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a=W b) : a=b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def z25 (R : List Nat) : List Sig:=R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop:=Lower u (z25 R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64)&&!(T.testBit 0)&&(E.map Prod.fst==R)&&!R.isEmpty&&decide (z25 R).Nodup &&R.all (fun i => !((xN i).testBit 0)) &&E.all (fun e => decide (e.2.1 < 64)&&decide (e.2.2 < 64)&&(T.testBit e.2.1 != T.testBit e.2.2) &&R.all (fun i => i==e.1||(xN i).testBit e.2.1==(xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=T < 2 ^ 64∧z22 (W T)=true∧(z25 R).Nodup∧(z25 R).all z22=true ∧ (∀ a ∈ z25 R,z87 (W T) (z25 R) a)∧proper (W T)
theorem z31 {T R E} (h : baseOK T R E=true) : BaseP T R:=by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess : ∀ a ∈ z25 R,z87 (W T) (z25 R) a:=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e,hem,rfl⟩:=List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [z10,z10]; intro eq; simp only [eq,bne_self_eq_false,Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv
      rw [z10,z10]
      have:=h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T)=false:=(z10 0 T).trans h0; simp only [z22,this,Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have : bit 0 (W (xN i))=false:=(z10 0 _).trans (by have hp:=pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [z22,this,Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh,bit_zero,bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh,bit_one,bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E=true) (h : z7 u (W T) K (z25 R).toFinset) :
    LowN u R T (K + 1):=by
  have b:=z31 hB
  exact z86 b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : baseOK T R E=true) (h : K + 2≤R.length) : LowN u R T (K + 1):=by
  apply lowOf hB
  intro k hk run
  have b:=z31 hB
  have:=live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1,z25,List.length_map] at this
  omega
theorem z52 : ∀ (i : Fin 6) (q : Fin 64),(xN i.val).testBit q.val=q.val.testBit i.val:=by
  intro i; fin_cases i <;> decide +kernel
def z29 (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=bin d a b::z14 ka a (z14 kb b ((ws.erase a).erase b))
theorem z118 {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset=l.toFinset.erase a:=by
  ext x; simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem z180 {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws,∀ b ∈ ws,∀ d,allowed u d→∀ ka kb,a≠b→bin d a b ∉ ws → proper (bin d a b)→(z29 ws a b d ka kb).length≤cap → z7 u T (cap - 1) (z29 ws a b d ka kb).toFinset) :
    z7 u T cap ws.toFinset:=by
  classical
  intro k hk h
  generalize he : ws.toFinset=S at h
  induction h using z26.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws:=fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz:=live_proper tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let rest:=(ws.erase a).erase b
    have er : rest.toFinset=(ws.toFinset.erase a).erase b:=by
      rw [show rest=(ws.erase a).erase b by rfl,z118 (hn.erase _) b,z118 hn a]
    have her : ((insert a (insert b U)).erase a).erase b=(U.erase a).erase b:=by
      ext j; simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩ => ⟨hbj,haj,hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,fun ⟨hbj,haj,hj⟩ => ⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke : (z14 ka a (z14 kb b rest)).toFinset=U:=by
      rw [z85,z85,er,he,her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup:=(hn.erase _).erase _
    have ar : a ∉ rest:=fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest:=(hn.erase a).not_mem_erase
    have nk:=z66 kb b rest rn br
    have ax : a ∉ z14 kb b rest:=by cases hkb : kb; exact ar; simp only [z14,ite_true,List.mem_cons,not_or]; exact ⟨hab,ar⟩
    have nd : (z29 ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,z66 ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (z29 ws a b d ka kb).toFinset=insert (bin d a b) U:=by
      change (bin d a b::z14 ka a (z14 kb b rest)).toFinset=_; rw [List.toFinset_cons,ke]
    have sc:=live_size tail
    have len : (z29 ws a b d ka kb).length≤cap:=by rw [← List.toFinset_card_of_nodup nd,eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool:=u||blt o 2
def bl (b : Bool) : Nat:=bif b then 1 else 0
def z40 (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig:=W z::z14 ka (W a) (z14 kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool:=l.any fun x => beq x z
def z27 (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=z::(bif ka then a::(bif kb then b::rest else rest) else bif kb then b::rest else rest)
theorem z73 (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((z27 rest a b z ka kb).map W).toFinset=(z40 rest a b z ka kb).toFinset:=by
  ext v; cases ka <;> cases kb <;> simp only [z27,z40,z14,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem z104 (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (z27 rest a b z ka kb).length=(z40 rest a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [z27,z40,z14,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem z157 {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ z27 rest a b z ka kb) :
    x=z∨(ka=true∧x=a)∨(kb=true∧x=b)∨x ∈ rest:=by
  cases ka <;> cases kb <;> simp only [z27,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl,h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl,h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem z113 {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (z40 rest a b z ka kb).Nodup) :
    ((z27 rest a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((z27 rest a b z ka kb).map W).toFinset.card=(z40 rest a b z ka kb).length:=by
    rw [z73,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1,List.length_map,z104]
def nth : List α→Nat→Option α
  | [],_ => none
  | x::_,0 => some x
  | _::xs,n + 1 => nth xs n
theorem z99 : ∀ {l : List α} {n : Nat} {x : α},nth l n=some x→x ∈ l
  | [],_,_,h => by cases h
  | _::_,0,_,h => by cases h; exact List.mem_cons_self ..
  | _::_,_ + 1,_,h => List.mem_cons_of_mem _ (z99 h)
def asc : List Nat→Bool
  | [] => true
  | [x] => blt x (2 ^ 64)
  | x::y::l => blt x y&&asc (y::l)
theorem z188 {l : List Nat} (h : asc l=true) : l.Pairwise (· < ·)∧∀ x ∈ l,x < 2 ^ 64:=by
  induction l with
  | nil => exact ⟨List.Pairwise.nil,fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc,Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _,fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩:=ih h.2
      have hy:=List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_,i1⟩,fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem z171 {l : List Nat} (h : asc l=true) : l.Nodup∧(l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=z188 h
  have nd : l.Nodup:=h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=∀ s ∈ Ws,z7 u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k []:=fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2):=by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z≠zero) (hnot1 : W z≠one) (hfresh : W z ∉ s.map W) :
    (beq z 0||beq z z39||mem1 z s)=false:=by
  cases h : beq z 0||beq z z39||mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E=true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN)=true) : LowN u R T (K + 1):=by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [z25,List.map_map,Function.comp_def] using this
def z5 {R S : Type} (rows : S→R) (a : Wire R) : Wire S:=fun r => a (rows r)
theorem z111 {R S : Type} (rows : S→R) (k : Bool) (a : Wire R) (ws) :
    (z14 k a ws).map (z5 rows)=z14 k (z5 rows a) (ws.map (z5 rows)):=by cases k <;> rfl
theorem z71 {R S : Type} (rows : S→R) (d) (a b : Wire R) :
    z5 rows (z89 d a b)=z89 d (z5 rows a) (z5 rows b):=by unfold z89; split_ifs <;> rfl
theorem z124 {R S : Type} {u} (rows : S→R) {goal s ws} (h : Run u goal s ws) :
    Run u (z5 rows goal) s (ws.map (z5 rows)):=by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons,z111,z71] at ih ⊢; exact Run.two op hd ka kb ih
theorem z97 {R S : Type} {u} (rows : S→R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬z8 (z5 rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : z13 u roots p bank) (hs : z106 u bank (ws.map (z5 rows)))
    (hl : ∀ q bs,z13 u roots q bs→z4 u bs (z5 rows goal)→L≤q) :
    L + z98 (ws.map (z5 rows))≤p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=z96 nc (z124 rows h) roots hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev SliceD:=Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=(∃ (f : Row→Row) (roots : List Sig),(∀ r,bit (f r) (W s.1)=true) ∧ (∀ a ∈ z25 R,z4 u (roots.map z6) (z5 f (z6 a))) ∧ ¬z8 (z5 f (z6 (W T))) ∧ ∀ p bank,z13 u (roots.map z6) p bank→z4 u bank (z5 f (z6 (W T)))→s.2.1≤p) ∧ ∀ v ∈ s.2.2.1,v ∈ R
def z126 : List Nat→Bool
  | [] => true
  | x::xs => !(xs.contains x)&&z126 xs
theorem z174 {l : List Nat} (h : z126 l=true) : l.Nodup:=by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [z126,Bool.and_eq_true,Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1,ih h.2⟩
def z83 : List Nat→Nat→Nat→Nat
  | [],w,_ => w
  | v::vs,w,r => z83 vs (lor w (if beq (mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem z75 (v i : Nat) (b : Bool) :
    (if b=true then Nat.pow 2 v else 0 : Nat).testBit i=(b&&decide (i=v)):=by
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte,Nat.zero_testBit,Bool.false_and]
  · simp only [↓reduceIte,Bool.true_and,show Nat.pow 2 v=2 ^ v from rfl]
    by_cases h : i=v
    · subst h; rw [Nat.testBit_two_pow_self,decide_eq_true rfl]
    · rw [Nat.testBit_two_pow,decide_eq_false (Ne.symm h),decide_eq_false h]
theorem z184 (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs,v < 6) :
    z83 vs w r < 64:=by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6:=hv v (List.mem_cons_self ..)
    change lor w (if beq (mod r 2) 1=true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem z60 (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (z83 vs w r).testBit i=w.testBit i:=by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i≠v:=fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs:=fun h => hi (List.mem_cons_of_mem v h)
    rw [z83,ih _ _ hni,z34,z75,decide_eq_false hne,Bool.and_false,Bool.or_false]
theorem z120 (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs,w.testBit v=false) :
    (z83 vs w r).testBit vs[j]=r.testBit j:=by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not,nd_vs⟩:=List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [z83,List.getElem_cons_zero]
      rw [z60 vs _ _ v hv_not,z34,z75,hw v (List.mem_cons_self ..),z149,decide_eq_true rfl,Bool.and_true,Bool.false_or]
    | succ j =>
      simp only [z83,List.getElem_cons_succ]
      have hj' : j < vs.length:=by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs,(lor w (if beq (mod r 2) 1=true then Nat.pow 2 v else 0)).testBit x=false:=by
        intro x hx
        have hxv : x≠v:=fun h => hv_not (h ▸ hx)
        rw [z34,z75,hw x (List.mem_cons_of_mem v hx),decide_eq_false hxv,Bool.and_false,Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw',← Nat.pow_one 2,← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=(!flip||u) &&blt w 64 &&R.all (fun i => blt i 6) &&vs.all (fun v => R.contains v&&!(tbF w v)) &&z126 vs &&(List.range vs.length).all (fun j => blt j 6&&R'.contains j) &&(List.range 64).all (fun r => let q:=z83 vs w r; tbF d q&&((tbF T q ^^ flip)==tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E=true) (hB' : baseOK G R' E'=true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip=true) : SliceProp u R T (d,L,vs,flip):=by
  have b':=z31 hB'
  simp only [sliceChk,z151,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true',Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu,hw64⟩,hR6⟩,hvs⟩,hnd⟩,hR'⟩,hr⟩:=h
  have hv6 : ∀ v ∈ vs,v < 6:=fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup:=z174 hnd
  let f : Row→Row:=fun r => ⟨z83 vs w r.val,z184 vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a)=a.testBit (f r).val:=z10 _ _
  have hdom : ∀ r,bit (f r) (W d)=true:=fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ z25 R,z4 u ((z25 R').map z6) (z5 f (z6 a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have hi6 : i < 6:=hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j,hj,rfl⟩:=List.mem_iff_getElem.mp hiv
      obtain ⟨hj6,hjR'⟩:=hR' j hj
      have e : z5 f (z6 (W (xN vs[j])))=z6 (W (xN j)):=by
        funext r
        change bit (f r) (W (xN vs[j]))=bit r (W (xN j))
        rw [fe,z10,z52 ⟨vs[j],hi6⟩ (f r),z52 ⟨j,hj6⟩ r]
        exact z120 vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : z5 f (z6 (W (xN i)))=fun _ => w.testBit i:=by
        funext r
        change bit (f r) (W (xN i))=w.testBit i
        rw [fe,z52 ⟨i,hi6⟩ (f r)]
        exact z60 vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i,e⟩)
  refine ⟨⟨f,z25 R',hdom,hav,?_,?_⟩,fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : z5 f (z6 (W T))=z6 (W G):=by
        funext r; change bit (f r) (W T)=bit r (W G); rw [fe,z10]
        have hq:=(hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact z28 b'.2.2.2.2.2
    · have hu : u=true:=hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : z5 f (z6 (W T))=inv (z6 (W G)):=by
        funext r; change bit (f r) (W T)=!(bit r (W G)); rw [fe,z10]
        have hq:=(hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq,Bool.not_not]
      rw [obs]; exact fun hc => z28 b'.2.2.2.2.2 (by rw [← inv_inv' (z6 (W G))]; exact z33 hc)
  · cases flip
    · have obs : z5 f (z6 (W T))=z6 (W G):=by
        funext r; change bit (f r) (W T)=bit r (W G); rw [fe,z10]
        have hq:=(hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u=true:=hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : z5 f (z6 (W T))=inv (z6 (W G)):=by
        funext r; change bit (f r) (W T)=!(bit r (W G)); rw [fe,z10]
        have hq:=(hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq,Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha':=z58 hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def mapRowChk (u : Bool) (R' : List Nat) (fTab : List Nat) (i : Nat) : Bool :=(List.range 64).all (fun r => tbF (fTab.getD r 0) i==tbF (fTab.getD 0 0) i) ||R'.any (fun j => blt j 6 &&((List.range 64).all (fun r => tbF (fTab.getD r 0) i==tbF r j) ||(u&&(List.range 64).all (fun r => (!tbF (fTab.getD r 0) i)==tbF r j))))
def mapSliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs fTab : List Nat) (flip : Bool) : Bool :=(!flip||u) &&beq fTab.length 64 &&fTab.all (fun q => blt q 64) &&R.all (fun i => blt i 6&&mapRowChk u R' fTab i) &&vs.all (fun v => R.contains v) &&(List.range 64).all (fun r => let q:=fTab.getD r 0; tbF d q&&((tbF T q ^^ flip)==tbF G r))
theorem mkMapSlice {u R T E R' E' G d L vs fTab flip} (_hB : baseOK T R E=true) (hB' : baseOK G R' E'=true)
    (hL : LowN u R' G L) (h : mapSliceChk u R T R' G d vs fTab flip=true) : SliceProp u R T (d,L,vs,flip):=by
  have b':=z31 hB'
  simp only [mapSliceChk,mapRowChk,z151,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true',Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hfu,hlen⟩,hf64⟩,hR⟩,hvs⟩,hr⟩:=h
  have hlen' : fTab.length=64:=Nat.eq_of_beq_eq_true hlen
  have hf_lt : ∀ r : Fin 64,fTab.getD r.val 0 < 64:=by
    intro r
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega)]
    exact hf64 _ (List.getElem_mem (by omega))
  let f : Row→Row:=fun r => ⟨fTab.getD r.val 0,hf_lt r⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a)=a.testBit (f r).val:=z10 _ _
  have hdom : ∀ r,bit (f r) (W d)=true:=fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ z25 R,z4 u ((z25 R').map z6) (z5 f (z6 a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hi6,hrow⟩:=hR i hi
    rcases hrow with hconst | ⟨j,hjR',hj6,hpos | ⟨hu,hneg⟩⟩
    · have e : z5 f (z6 (W (xN i)))=fun _ => (fTab.getD 0 0).testBit i:=by
        funext r
        change bit (f r) (W (xN i))=(fTab.getD 0 0).testBit i
        rw [fe,z52 ⟨i,hi6⟩ (f r)]
        exact hconst r.val r.isLt
      exact Or.inr (Or.inl ⟨(fTab.getD 0 0).testBit i,e⟩)
    · have e : z5 f (z6 (W (xN i)))=z6 (W (xN j)):=by
        funext r
        change bit (f r) (W (xN i))=bit r (W (xN j))
        rw [fe,z10,z52 ⟨i,hi6⟩ (f r),z52 ⟨j,hj6⟩ r]
        exact hpos r.val r.isLt
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : inv (z5 f (z6 (W (xN i))))=z6 (W (xN j)):=by
        funext r
        change (!bit (f r) (W (xN i)))=bit r (W (xN j))
        rw [fe,z10,z52 ⟨i,hi6⟩ (f r),z52 ⟨j,hj6⟩ r]
        exact hneg r.val r.isLt
      exact Or.inr (Or.inr ⟨hu,e ▸ List.mem_map_of_mem (List.mem_map_of_mem hjR')⟩)
  refine ⟨⟨f,z25 R',hdom,hav,?_,?_⟩,fun v hv' => hvs v hv'⟩
  · cases flip
    · have obs : z5 f (z6 (W T))=z6 (W G):=by
        funext r; change bit (f r) (W T)=bit r (W G); rw [fe,z10]
        have hq:=(hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact z28 b'.2.2.2.2.2
    · have hu : u=true:=hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : z5 f (z6 (W T))=inv (z6 (W G)):=by
        funext r; change bit (f r) (W T)=!(bit r (W G)); rw [fe,z10]
        have hq:=(hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq,Bool.not_not]
      rw [obs]; exact fun hc => z28 b'.2.2.2.2.2 (by rw [← inv_inv' (z6 (W G))]; exact z33 hc)
  · cases flip
    · have obs : z5 f (z6 (W T))=z6 (W G):=by
        funext r; change bit (f r) (W T)=bit r (W G); rw [fe,z10]
        have hq:=(hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u=true:=hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : z5 f (z6 (W T))=inv (z6 (W G)):=by
        funext r; change bit (f r) (W T)=!(bit r (W G)); rw [fe,z10]
        have hq:=(hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq,Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha':=z58 hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m:=land v d
  beq m 0||beq m d||P.any (fun x => beq x m||(u&&beq x (xor d m)))
def cn (d v : Nat) : Nat :=
  let m:=land v d
  bif beq m 0||beq m d then 1 else 0
def sumc (d : Nat) : List Nat→Nat
  | [] => 0
  | v::l => add (cn d v) (sumc d l)
def z146 (u : Bool) (P : List Nat) : List (Nat × Nat × Nat)→List Nat
  | [] => P
  | c::cs => z146 u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def z135 (d : Nat) (vs : List Nat) : List Nat:=vs.map fun v => land (xN v) d
abbrev RF (f : Row→Row) (v : Nat) : Wire Row:=z5 f (z6 (W v))
def PS (u : Bool) (f : Row→Row) (bank : List (Wire Row)) (P : List Nat) : Prop:=∀ v ∈ P,z4 u bank (RF f v)
theorem z63 (f : Row→Row) (v : Nat) (r : Row) : RF f v r=v.testBit (f r).val:=z10 _ _
theorem z129 {f : Row→Row} {d : Nat} (dom : ∀ r,bit (f r) (W d)=true) (v : Nat) : RF f (land v d)=RF f v:=by
  funext r; have h:=dom r; rw [z10] at h; rw [z63,z63]
  have : (land v d).testBit (f r).val=(v.testBit (f r).val&&d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem z131 {f : Row→Row} : RF f 0=fun _ => false:=by funext r; rw [z63]; exact Nat.zero_testBit _
theorem z182 {f : Row→Row} {d : Nat} (dom : ∀ r,bit (f r) (W d)=true) : RF f d=fun _ => true:=by funext r; exact dom r
theorem rf_xor {f : Row→Row} {d : Nat} (dom : ∀ r,bit (f r) (W d)=true) (m : Nat) : RF f (xor d m)=inv (RF f m):=by
  funext r; have h:=dom r; rw [z10] at h; change RF f (xor d m) r=!(RF f m r); rw [z63,z63]
  have : (xor d m).testBit (f r).val=((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row→Row} {d : Nat} (dom : ∀ r,bit (f r) (W d)=true) (v : Nat) : cn d v≤z46 (RF f v):=by
  change (bif (beq (land v d) 0||beq (land v d) d) then 1 else 0)≤_
  cases h : (beq (land v d) 0||beq (land v d) d)
  · exact Nat.zero_le _
  · have c : z8 (RF f v):=by
      rw [← z129 dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,z131]; exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,z182 dom]; exact ⟨true,rfl⟩
    simp only [z46,c,↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row→Row} {d : Nat} (dom : ∀ r,bit (f r) (W d)=true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v=true) : z4 u bank (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← z129 dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,z131]; exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,z182 dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e:=hP x hx; rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e':=z58 hu e; rwa [inv_inv'] at e'
theorem z192 {u} {f : Row→Row} {roots bank p P} (o a b : Nat) (ho : opOK u o=true) (hr : z13 u roots p bank) (hP : PS u f bank P)
    (ha : z4 u bank (RF f a)) (hb : z4 u bank (RF f b)) :
    ∃ next,z13 u roots (p + 1) next∧PS u f next P∧z4 u next (RF f (nb o a b))∧∀ v,z4 u bank v→z4 u next v:=by
  obtain ⟨e,he,heq⟩:=z189 u o ho
  have hn : RF f (nb o a b)=z89 e (RF f a) (RF f b):=by unfold RF; rw [W_nb,heq,z159,z71]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=z100 (d:=e) he ha hb
  refine ⟨_,z13.two op hr hx hy,fun v hv => z37 _ (hP v hv),?_,fun v hv => z37 _ hv⟩
  rw [hn,e1]; exact Or.inl (List.mem_cons_self ..)
theorem z166 {u} {f : Row→Row} {bank P} (hP : PS u f bank P) (i : Nat) : z4 u bank (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,z131⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem z169 {u} {f : Row→Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : z13 u roots p bank)
    (hP : PS u f bank P) : ∃ next,z13 u roots (p + cs.length) next∧PS u f next (z146 u P cs):=by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next,z13 u roots (p + 1) next∧PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho : opOK u c.1
      · refine ⟨_,z13.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => z37 _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩:=z192 c.1 _ _ ho hr hP (z166 hP c.2.1) (z166 hP c.2.2)
        refine ⟨next,h1,fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next,h1,this⟩:=big
    obtain ⟨out,o1,o2⟩:=ih h1 this
    exact ⟨out,by rw [List.length_cons,show p + (cs.length + 1)=p + 1 + cs.length by omega]; exact o1,o2⟩
abbrev CutV:=Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm:=xor d m
  P.any (fun x => beq x m||(u&&beq x dm))
def z61 (u : Bool) (d : Nat) (P : List Nat) : List Nat→Nat→Option Nat
  | [],acc => some acc
  | v::vs,acc =>
    let m:=land v d
    if beq m 0||beq m d then z61 u d P vs (add acc 1)
    else if avD u d P m then z61 u d P vs acc
    else none
def z91 (d : Nat) (ka : Bool) (a : Nat) : Nat:=bif ka then cn d a else 0
def z122 (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match z61 u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma:=land a c.1
    let ca:=beq ma 0||beq ma c.1
    if ka&&!(ca||avD u c.1 c.2.2.2 ma) then false else
    let mb:=land b c.1
    let cb:=beq mb 0||beq mb c.1
    if kb&&!(cb||avD u c.1 c.2.2.2 mb) then false else
    let mz:=land z c.1
    let cz:=beq mz 0||beq mz c.1
    let sum:=add s0 (add (bif cz then 1 else 0) (add (bif ka&&ca then 1 else 0) (bif kb&&cb then 1 else 0)))
    if cz||avD u c.1 c.2.2.2 mz then blt (add k c.2.2.1) (add c.2.1 sum)
    else (ca||avD u c.1 c.2.2.2 ma)&&(cb||avD u c.1 c.2.2.2 mb) &&blt (add (add k c.2.2.1) 1) (add c.2.1 sum)
theorem z72 {u} {f : Row→Row} {d : Nat} (dom : ∀ r,bit (f r) (W d)=true) {bank P} (hP : PS u f bank P) {v}
    (h : (beq (land v d) 0||beq (land v d) d||avD u d P (land v d))=true) :
    z4 u bank (RF f v) :=av_ok dom hP (by simpa only [av,avD] using h)
theorem z74 {u} {f : Row→Row} {d : Nat} (dom : ∀ r,bit (f r) (W d)=true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat),z61 u d P l acc=some s0 → (∀ v ∈ l,z4 u bank (RF f v))∧acc + sumc d l=s0
  | [],acc,s0,h => by
    simp only [z61,Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv),by rw [sumc,Nat.add_zero]; exact h⟩
  | v::vs,acc,s0,h => by
    unfold z61 at h; dsimp only at h
    cases hc : beq (land v d) 0||beq (land v d) d
    · simp only [hc,Bool.false_eq_true,↓reduceIte] at h
      cases ha : avD u d P (land v d)
      · simp only [ha,Bool.false_eq_true,↓reduceIte] at h; cases h
      · simp only [ha,↓reduceIte] at h
        obtain ⟨ih1,ih2⟩:=z74 dom hP vs acc s0 h
        refine ⟨fun x hx => ?_,?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact z72 dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (add (bif beq (land v d) 0||beq (land v d) d then 1 else 0) (sumc d vs))=s0
          rw [hc]; simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add]; exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=z74 dom hP vs (add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact z72 dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (add (bif beq (land v d) 0||beq (land v d) d then 1 else 0) (sumc d vs))=s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem z203 {f : Row→Row} {d : Nat} (dom : ∀ r,bit (f r) (W d)=true) (l : List Nat) :
    sumc d l≤z98 (l.map (RF f)):=by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons,z59]; exact Nat.add_le_add (cn_ok dom v) ih
theorem z114 {f : Row→Row} {d : Nat} (dom : ∀ r,bit (f r) (W d)=true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    z91 d ka a + z98 l≤z98 (z14 ka (RF f a) l):=by
  cases ka
  · simp only [z91,z14,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem z161 (f : Row→Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((z40 rest a b z ka kb).map z6).map (z5 f) =RF f z::z14 ka (RF f a) (z14 kb (RF f b) (rest.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [z40,z14,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=∃ (f : Row→Row) (roots : List Sig) (bank : List (Wire Row)),(∀ r,bit (f r) (W c.1)=true) ∧ ¬z8 (z5 f (z6 (W T)))∧z13 u (roots.map z6) c.2.2.1 bank∧PS u f bank c.2.2.2 ∧ ∀ p bank,z13 u (roots.map z6) p bank→z4 u bank (z5 f (z6 (W T)))→c.2.1≤p
theorem z177 {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o=true)
    (nd : (z40 rest a b (nb o a b) ka kb).Nodup)
    (h : z122 u k rest a b (nb o a b) ka kb c=true) :
    z7 u (W T) k (z40 rest a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩:=hc
  unfold z122 at h
  cases hr0 : z61 u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1,hs0⟩:=z74 dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma:=land a c.1
    set ca:=beq ma 0||beq ma c.1
    set mb:=land b c.1
    set cb:=beq mb 0||beq mb c.1
    set mz:=land (nb o a b) c.1
    set cz:=beq mz 0||beq mz c.1
    have hka : ka=true→(ca||avD u c.1 c.2.2.2 ma)=true:=by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca||avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka&&!(ca||avD u c.1 c.2.2.2 ma))=false by cases ka; rfl; simp only [Bool.true_and,hka rfl,Bool.not_true],Bool.false_eq_true,↓reduceIte] at h
    have hkb : kb=true→(cb||avD u c.1 c.2.2.2 mb)=true:=by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb||avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb&&!(cb||avD u c.1 c.2.2.2 mb))=false by cases kb; rfl; simp only [Bool.true_and,hkb rfl,Bool.not_true],Bool.false_eq_true,↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka&&ca then 1 else 0) + (bif kb&&cb then 1 else 0))) =(sumc c.1 rest + cn c.1 (nb o a b)) + (z91 c.1 ka a + z91 c.1 kb b):=by
      have e1 : (bif cz then 1 else 0)=cn c.1 (nb o a b):=rfl
      have e2 : (bif ka&&ca then 1 else 0)=z91 c.1 ka a:=by cases ka <;> rfl
      have e3 : (bif kb&&cb then 1 else 0)=z91 c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3]; omega
    have key : ∃ q bank',z13 u (roots.map z6) q bank'∧PS u f bank' c.2.2.2∧z4 u bank' (RF f (nb o a b)) ∧ (∀ v,z4 u bank v→z4 u bank' v) ∧ k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (z91 c.1 ka a + z91 c.1 kb b)):=by
      cases hz : cz||avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨next,n1,n2,n3,n4⟩:=z192 o a b ho hr hP (z72 dom hP ha') (z72 dom hP hb')
        refine ⟨_,next,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,↓reduceIte,Nat.blt_eq] at h
        refine ⟨_,bank,hr,hP,z72 dom hP hz,fun _ h => h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp : z106 u bank' (((z40 rest a b (nb o a b) ka kb).map z6).map (z5 f)):=by
      rw [z161]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ z14 kb (RF f b) (rest.map (RF f)),z4 u bank' v:=by
        intro v hv
        cases kb
        · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact z72 dom r2 (hkb rfl)
          · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact z72 dom r2 (hka rfl)
        · exact kb' v hv
    have bound:=z97 f (z141 run _ nd rfl) nc r1 supp lo
    rw [z161,z59] at bound
    have m1:=z114 dom ka a (z14 kb (RF f b) (rest.map (RF f)))
    have m2:=z114 dom kb b (rest.map (RF f))
    have m3:=z203 dom rest
    have m4:=cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,z146 u (z135 s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,SliceProp u R T s)
    (hC : C.all (fun c => blt c.1 Z.length)=true) : ∀ c ∈ C.map (mkCut u Z),CutP u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi : q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps : PS u f (roots.map z6) (z135 (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [z129 dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩:=z169 q.2 (z13.start (u:=u) (roots:=roots.map z6)) ps
  exact ⟨f,roots,bank,dom,nc,by simpa only [mkCut,Nat.zero_add] using b1,b2,lo⟩
def z70 (_l : List Nat) (v : Nat) : Nat:=v
theorem z167 : ∀ (l : List Nat) (_hl : ∀ i ∈ l,i < 5) {a b : Nat},W (z70 l a)=W (z70 l b)→W a=W b:=by
  intro l hl a b h
  exact h
def z160 (_T : Nat) (l : List Nat) : Bool:=l.all (fun i => blt i 5)&&l.isEmpty
theorem z156 {u T k} (l : List Nat) (hT : z160 T l=true) (s : List Nat)
    (h : z7 u (W T) k ((s.map (z70 l)).map W).toFinset) : z7 u (W T) k (s.map W).toFinset:=by
  rw [show (s.map (z70 l))=s from List.map_id s] at h
  exact h
def only (l : List Nat) (p n a : Nat) : Bool :=blt p 64&&blt n 64&&l.all (fun x => !(Nat.testBit x p)||Nat.testBit x n||beq x a)
abbrev KwD:=Empty
abbrev KwM:=Empty
def mkKwM (q : KwD) : KwM:=q
def kwOK (_T : Nat) (_q : KwD) : Bool:=false
def z190 (_l : List Nat) (_q : KwM) : Bool:=false
theorem z194 {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length=k + 1) (lt : ∀ x ∈ l,x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q=true) (h : z190 l (mkKwM q)=true) : z7 false (W T) k (l.map W).toFinset:=by
  cases q
def ofL : List Nat→Nat
  | [] => 0
  | x::xs => add x (mul (ofL xs) 1152921504606846976)
theorem z67 (x y : Nat) (h : x &&& y=0) : x + y=x ^^^ y:=by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x=0
    · subst hx; simp only [Nat.zero_add,Nat.zero_xor]
    · have h0 : x.testBit 0=false∨y.testBit 0=false:=by
        have hb:=congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and,Nat.zero_testBit,Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2=(x / 2) &&& (y / 2):=by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two,Nat.testBit_and]
      have ih':=ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv,h])
      have hdiv : (x ^^^ y) / 2=x / 2 ^^^ y / 2:=by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two,Nat.testBit_xor]
      have hmod_x : x % 2=0∨x % 2=1:=Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2=0∨y % 2=1:=Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2=(x + y) % 2:=by
        have hb : (x ^^^ y).testBit 0=(x + y).testBit 0:=by
          rw [Nat.testBit_xor,Nat.testBit_zero,Nat.testBit_zero,Nat.testBit_zero,Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1,h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero,Nat.testBit_zero,h1,h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero,decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2:=Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2:=Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2=x / 2 + y / 2:=by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero,Nat.testBit_zero,h1,h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1:=Nat.div_add_mod (x ^^^ y) 2
      have hd2:=Nat.div_add_mod (x + y) 2
      omega
theorem z108 (a b : Nat) : b - (a &&& b)=(a &&& b) ^^^ b:=by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b)=0:=by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b)=b:=by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor,Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd:=z67 (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem z54 {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (land a b) < 2 ^ K :=Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem z42 (a b i : Nat) : (Nat.sub a (land a b)).testBit i=(a.testBit i&&!(b.testBit i)):=by
  change (a - (a &&& b)).testBit i=_
  rw [Nat.and_comm a b]
  have he:=z108 b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem z92 {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem z132 {K v : Nat} (hv : v < 2 ^ K) : land (2 ^ K - 1) v=v:=by
  apply Nat.eq_of_testBit_eq; intro i
  rw [z16,Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0 : v.testBit i=false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem z93 {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i=!(v.testBit i):=by
  conv_lhs => rw [← z132 hv]
  rw [z42,Nat.testBit_two_pow_sub_one]
  simp only [hi,decide_true,Bool.true_and]
theorem z44 {K m : Nat} (hm : m < 2 ^ K) (hne : beq m (2 ^ K - 1)=false) :
    ∃ idx < K,m.testBit idx=false:=by
  by_contra h
  have hm_eq : m=2 ^ K - 1:=by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt,decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx,hlt,hb⟩)
      · rfl
    · simp only [hlt,decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq,Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def z24 (N : Nat) : Nat→Nat
  | 0 => 0
  | m + 1 => add 1 (mul (z24 N m) (Nat.pow 2 N))
theorem z77 (N : Nat) : ∀ (m x : Nat),x < 2 ^ N→mul x (z24 N m) < 2 ^ (m * N)
  | 0,x,_ => by simp only [z24,Nat.zero_mul,Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1,x,hx => by
    have ih:=z77 N m x hx
    change x * (1 + z24 N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (z24 N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * z24 N m + 1≤2 ^ (m * N):=ih
    calc x + z24 N m * x * 2 ^ N < 2 ^ N + z24 N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _=z24 N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _=(x * z24 N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (z24 N m) x,Nat.add_mul,Nat.one_mul]
      _≤2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _=2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem z80 (N : Nat) : ∀ (m x : Nat),x < 2 ^ N→∀ i j,i < m→j < N → (mul x (z24 N m)).testBit (i * N + j)=x.testBit j
  | 0,_,_,i,_,hi,_ => by omega
  | m + 1,x,hx,i,j,hi,hj => by
    have e : mul x (z24 N (m + 1))=2 ^ N * mul x (z24 N m) + x:=by
      change x * (1 + z24 N m * 2 ^ N)=_
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,← Nat.mul_assoc,Nat.mul_comm x (z24 N m)]
      rw [Nat.mul_comm (z24 N m) x,Nat.mul_comm (x * z24 N m) (2 ^ N)]
      rfl
    rw [e,Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul,Nat.zero_add,hj,ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N):=by
        have h1 : N≤Nat.succ i' * N:=Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge,↓reduceIte]
      rw [Nat.succ_mul,Nat.add_assoc,Nat.add_comm N j,← Nat.add_assoc,Nat.add_sub_cancel]
      exact z80 N m x hx i' j (by omega) hj
def z35 (blkM pow2N : Nat) (w : Nat) : List Nat→Nat
  | [] => 0
  | m::ms => lor (bif z121 w m then blkM else 0) (mul (z35 blkM pow2N w ms) pow2N)
theorem z134 (N w : Nat) : ∀ P : List Nat,z35 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil,z35,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p::ps => by
    have ih:=z134 N w ps
    simp only [List.map_cons,z35,List.length_cons,Nat.succ_mul,z53]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change z35 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem z144 (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),(z35 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j)=w.testBit P[i]
  | [],_,_,hi,_ => by simp only [List.length_nil,Nat.not_lt_zero] at hi
  | p::ps,i,j,hi,hj => by
    simp only [List.map_cons,z35,z34,z53]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
      have h2 : (mul (z35 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j=false:=by
        change (z35 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j=false
        rw [show z35 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =z35 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega,decide_false,Bool.false_and]
      rw [h2,Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false,Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j=true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj,decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j)=false:=by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1,Bool.false_or]
      change (z35 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j)=_
      rw [show z35 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =z35 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft,Nat.succ_mul]
      have hge : i' * N + N + j ≥ N:=by omega
      rw [decide_eq_true hge,Bool.true_and]
      have hsub : i' * N + N + j - N=i' * N + j:=by omega
      rw [hsub]
      exact z144 N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi; exact hi) hj
def z12 (w : Nat) : List Nat→Nat
  | [] => 0
  | m::ms => lor (bif z121 w m then 1 else 0) (mul (z12 w ms) 2)
theorem z62 (w : Nat) : ∀ Q : List Nat,z12 w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil,z12,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q::qs => by
    have ih:=z62 w qs
    simp only [List.map_cons,z12,List.length_cons,Nat.pow_succ,z53]
    change ((bif w.testBit q then 1 else 0) ||| (z12 w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2=2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem z94 (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),(z12 w (Q.map (Nat.pow 2))).testBit j=w.testBit Q[j]
  | [],_,hj => by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q::qs,j,hj => by
    simp only [List.map_cons,z12,z34,z53]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (mul (z12 w (qs.map (Nat.pow 2))) 2).testBit 0=false:=by
        change (z12 w (qs.map (Nat.pow 2)) * 2).testBit 0=false
        rw [show z12 w (qs.map (Nat.pow 2)) * 2=z12 w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one,decide_false,Bool.false_and]
      rw [h2,Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1)=false:=by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1,Bool.false_or]
      change (z12 w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1)=_
      rw [show z12 w (qs.map (Nat.pow 2)) * 2=z12 w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1)=true by simp,Bool.true_and,Nat.add_sub_cancel]
      exact z94 w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj; exact hj)
theorem z107 {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => blt p 64&&T.testBit p)=true)
    (hQ : Q.all (fun q => blt q 64&&!(T.testBit q))=true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : beq mask (2 ^ (P.length * Q.length) - 1)=false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),∀ w ∈ l,mask.testBit (i * Q.length + j)=false → if uB=true then w.testBit P[i]=w.testBit Q[j] else (!(w.testBit P[i])||w.testBit Q[j])=true) :
    z7 uB (W T) k (l.map W).toFinset:=by
  obtain ⟨idx,hidx,htb⟩:=z44 hlt hne
  have hQpos : 0 < Q.length:=by
    by_contra hq0
    have he0 : Q.length=0:=by omega
    rw [he0,Nat.mul_zero] at hidx; omega
  let i:=idx / Q.length
  let j:=idx % Q.length
  have hi : i < P.length:=Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length:=Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j=idx:=by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi:=List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj:=List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l,if uB=true then w.testBit P[i]=w.testBit Q[j] else (!(w.testBit P[i])||w.testBit Q[j])=true :=fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v,hv,hvp,hvq⟩:=z68 run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [z10]; exact hpi.2) (by rw [z10]; exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [z10] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=z45 run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [z10,z10,hpi.2,hqj.2]; decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [z10,z10]; exact hw0 x hx
def z103 : Nat→List α→List α→List (List α)
  | _,acc,[] => bif acc.isEmpty then [] else [acc.reverse]
  | 0,acc,x::xs => acc.reverse::z103 15 [x] xs
  | n + 1,acc,x::xs => z103 n (x::acc) xs
def toC16 (l : List α) : List (List α):=z103 16 [] l
theorem z176 {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},b ∈ z103 k acc l→x ∈ b→x ∈ acc∨x ∈ l:=by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold z103 at hb
    cases he : acc.isEmpty
    · rw [he,Bool.cond_false,List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he,Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold z103 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold z103 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem z175 {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l:=by
  rcases z176 hb hx with h | h
  · cases h
  · exact h
def z95 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (div i 16) with
  | some blk => nth blk (mod i 16)
  | none => none
theorem z88 {l : List α} {i : Nat} {x : α} (h : z95 (toC16 l) i=some x) : x ∈ l:=by
  unfold z95 at h
  cases hb : nth (toC16 l) (div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact z175 (z99 hb) (z99 h)
abbrev Tabs:=List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV:=t.1
def Tabs.kws (t : Tabs) : List KwD:=t.2.1
def Tabs.perms (t : Tabs) : List (List Nat):=t.2.2.1
def Tabs.mts (t : Tabs) : List Nat:=t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat:=t.2.2.2.2
def z127 (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=bif blt i n0 then (match z95 cuts i with
    | some c => z122 u k rest a b z ka kb c
    | none => false)
  else bif blt i n1 then
    if !u&&beq (add rest.length (add (bl ka) (bl kb))) k then
      match z95 kwms (Nat.sub i n0) with
      | some q => z190 (z27 rest a b z ka kb) q
      | none => false
    else false
  else
    let d:=Nat.sub i n1
    match nth perms (div d nl),z95 nx (mod d nl) with
    | some l,some s =>
      let kd:=z27 rest a b z ka kb
      beq kd.length s.length &&(bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (z70 l w) s))
    | _,_ => false
def z19 : List (Nat × Nat × Nat × Nat)→List Nat
  | [] => [0]
  | (_,_,_,kw)::ws => match z19 ws with | [] => [kw] | sf::sfs => lor kw sf::sf::sfs
def z81 (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=if blt k (add rlen (add (bl ka) (bl kb)))||!(beq m allM) then some hs
  else match hs with
    | h::hs' => if z127 u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def z20 (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0:=lor kRest kz
  match z81 u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (lor m0 (lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match z81 u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match z81 u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  z81 u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def z43 (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=bif u then
    let z0:=land a b
    match (if beq z0 0||beq z0 z39||mem1 z0 s then some hs
      else z20 true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (xor (land ua ub) (land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1:=lor a b
    match (if beq z1 0||beq z1 z39||mem1 z1 s then some hs1
      else z20 true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (xor (lor ua ub) (lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2:=xor a (land a b)
    match (if beq z2 0||beq z2 z39||mem1 z2 s then some hs2
      else z20 true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (xor (Nat.sub ua (land ua ub)) (Nat.sub va (land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3:=xor b (land a b)
    if beq z3 0||beq z3 z39||mem1 z3 s then some hs3
    else z20 true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (xor (Nat.sub ub (land ub ua)) (Nat.sub vb (land vb va))) prefWs bsWs hs3
  else
    let z0:=land a b
    match (if beq z0 0||beq z0 z39||mem1 z0 s then some hs
      else z20 false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (land (land ua ub) (lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1:=lor a b
    if beq z1 0||beq z1 z39||mem1 z1 s then some hs1
    else z20 false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (land (lor ua ub) (land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat)→List Nat→List Nat→Nat→List Nat→Option (List Nat)
  | [],_,_,_,hs => some hs
  | (b,ub,vb,kbM)::bs,_::bsWs,_::sfs,prefK,hs =>
    let sfAfter:=match sfs with | x::_ => x | [] => 0
    let kRest:=lor prefK sfAfter
    match z43 u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b::prefWs) bs bsWs sfs (lor prefK kbM) hs'
  | _,_,_,_,hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat)→List Nat→List Nat→Nat→List Nat→Option (List Nat)
  | [],_,_,_,hs => some hs
  | (a,ua,va,kaM)::as,_::asWs,_::sfs,prefK,hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a::prefWs) as asWs sfs (lor prefK kaM) hs'
  | _,_,_,_,hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw:=z35 blkM pow2N w PM
  let vw:=mul (z12 w QM) repM
  let vw':=bif u then vw else Nat.sub allM vw
  (w,uw,vw',bif u then xor uw vw' else land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=if !(asc s&&!(mem1 T s)) then none
  else
    let winfo:=s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (z19 winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat)→List Nat→Bool
  | [],_ => true
  | s::ss,hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=(∀ c ∈ t.cuts,CutP u R T c)∧t.kws.all (kwOK T)=true∧t.perms.all (z160 T)=true ∧ t.mts.all (fun p => blt p 64&&T.testBit p)=true ∧ t.xts.all (fun n => blt n 64&&!(T.testBit n))=true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=t.kws.all (kwOK T)&&t.perms.all (z160 T) &&t.mts.all (fun p => blt p 64&&tbF T p) &&t.xts.all (fun n => blt n 64&&!(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts,CutP u R T c) (h : tabsRestOK T t=true) : TabsP u R T t:=by
  simp only [tabsRestOK,z151,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem z152 {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next,z7 u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o=true) (nk : (z40 rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ z27 rest a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi : z127 u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i=true) :
    z7 u (W T) k (z40 rest a b (nb o a b) ja jb).toFinset:=by
  unfold z127 at hi
  dsimp only at hi
  cases h1 : blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases h2 : blt i (t.cuts.length + t.kws.length)
    · rw [h2,Bool.cond_false] at hi
      cases hp1 : nth t.perms (div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : z95 (toC16 next) (mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1,hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1,hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen,hall0⟩:=hi
          have hall : ∀ x ∈ z27 rest a b (nb o a b) ja jb,mem1 (z70 l x) s=true:=by
            cases hel : l.isEmpty
            · rw [hel,Bool.cond_false,List.all_eq_true] at hall0; exact hall0
            · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
              have hl0 : l=[]:=by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym:=List.all_eq_true.mp ht.2.2.1 l (z99 hp1)
          have hlt5 : ∀ j ∈ l,j < 5:=by
            simp only [z160,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym; exact hsym.1
          rw [← z73]
          apply z156 l hsym
          have hsub : (((z27 rest a b (nb o a b) ja jb).map (z70 l)).map W).toFinset ⊆ (s.map W).toFinset:=by
            intro v hv
            rw [List.mem_toFinset,List.mem_map] at hv
            obtain ⟨y,hy,rfl⟩:=hv
            rw [List.mem_map] at hy
            obtain ⟨x,hx,rfl⟩:=hy
            have hm:=hall x hx
            obtain ⟨y,hy,he⟩:=List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y,hy,by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((z27 rest a b (nb o a b) ja jb).map (z70 l)).map W).Nodup:=by
            have hgen : ∀ kr : List Nat,(kr.map W).Nodup→((kr.map (z70 l)).map W).Nodup:=by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
                refine ⟨?_,ih hd.2⟩
                rintro ⟨_,⟨y,hy,rfl⟩,he⟩
                exact hd.1 ⟨y,hy,z167 l hlt5 he⟩
            exact hgen _ (z113 nk)
          have hcard : (s.map W).toFinset.card≤(((z27 rest a b (nb o a b) ja jb).map (z70 l)).map W).toFinset.card:=by
            rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true hlen]
            have hle:=List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (z88 hn1)
    · rw [h2,Bool.cond_true] at hi
      by_cases hkwu : (!u&&beq (add rest.length (add (bl ja) (bl jb))) k)=true
      · simp only [hkwu,ite_true] at hi
        cases hg : z95 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← z73]
          obtain ⟨q,hq,rfl⟩:=List.mem_map.mp (z88 hg)
          have hqok : kwOK T q=true:=List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true,Bool.not_eq_true'] at hkwu
          obtain ⟨hu,hlen⟩:=hkwu
          have hlen' : (z27 rest a b (nb o a b) ja jb).length=k + 1:=by
            rw [z104]
            have e:=Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [z40,z14,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map,bl,Bool.cond_true,Bool.cond_false,Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact z194 (z113 nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1,Bool.cond_true] at hi
    cases hg : z95 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact z177 (ht.1 q (z88 hg)) ho4 nk hi
def z84 (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=x.2.1 < 2 ^ (P.length * Q.length) ∧ x.2.2.1 < 2 ^ (P.length * Q.length) ∧ x.2.2.2 < 2 ^ (P.length * Q.length) ∧ x.1 < 2 ^ 64 ∧ ∀ i j (_hi : i < P.length) (_hj : j < Q.length),x.2.1.testBit (i * Q.length + j)=x.1.testBit P[i] ∧ x.2.2.1.testBit (i * Q.length + j)=(if u=true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧ x.2.2.2.testBit (i * Q.length + j)=(if u=true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i]&&!(x.1.testBit Q[j])))
def z9 (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=mask < 2 ^ (P.length * Q.length) ∧ ∀ i j (_hi : i < P.length) (_hj : j < Q.length),∀ w ∈ l,mask.testBit (i * Q.length + j)=false → if u=true then w.testBit P[i]=w.testBit Q[j] else (!(w.testBit P[i])||w.testBit Q[j])=true
theorem z102 (u : Bool) (P Q : List Nat) : z9 u P Q 0 [] :=⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw => by cases hw⟩
theorem z18 {u P Q m1 m2 l1 l2} (h1 : z9 u P Q m1 l1) (h2 : z9 u P Q m2 l2) :
    z9 u P Q (lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [z34,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem z36 {u P Q x} (hx : z84 u P Q x) : z9 u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb; exact htb))
theorem z198 (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw:=mul (z12 w (Q.map (Nat.pow 2))) (z24 Q.length P.length)
    let vw':=bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (mul P.length Q.length)) 1) vw
    z84 u P Q (w,z35 (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),vw',bif u then xor (z35 (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else land (z35 (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length; set N:=Q.length
  set uw:=z35 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=mul (z12 w (Q.map (Nat.pow 2))) (z24 N M)
  set vw':=bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N):=z134 N w P
  have hvw : vw < 2 ^ (M * N):=z77 N M (z12 w (Q.map (Nat.pow 2))) (z62 w Q)
  have hall : Nat.sub (Nat.pow 2 (mul M N)) 1=2 ^ (M * N) - 1:=rfl
  have hvw' : vw' < 2 ^ (M * N):=by
    cases hu : u
    · simp only [vw',hu,Bool.cond_false,hall]; exact z92
    · simp only [vw',hu,Bool.cond_true]; exact hvw
  have hkw : (bif u then xor uw vw' else land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=z144 N w P i j hi hj
  have etv : vw.testBit (i * N + j)=w.testBit Q[j]:=by
    rw [z80 N M (z12 w (Q.map (Nat.pow 2))) (z62 w Q) i j hi hj,z94 w Q j hj]
  have hlt_idx : i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _=(i + 1) * N:=by rw [Nat.succ_mul]
      _≤M * N:=Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j)=(if u=true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu : u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,z93 hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte]; exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,z16,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,z64,etu,etv']
    simp only [↓reduceIte]
theorem z117 (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),(∀ x ∈ ws,z84 u P Q x) → z9 u P Q ((z19 ws).headD 0) (ws.map Prod.fst)
  | [],_ => z102 u P Q
  | x::xs,hxs => by
    have ih:=z117 u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx:=z36 (hxs x (List.mem_cons_self ..))
    unfold z19
    cases hs : z19 xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : lor x.2.2.2 0=x.2.2.2:=Nat.eq_of_testBit_eq fun i => by rw [z34,Nat.zero_testBit,Bool.or_false]
      rw [List.headD_cons,List.map_cons,← hlz,← List.singleton_append]
      exact z18 hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons,List.singleton_append] using z18 hx ih
theorem z105 {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),kz.testBit (i * Q.length + j) =(if u=true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i]&&!(z.testBit Q[j])))) :
    z9 u P Q kz [z]:=by
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb:=hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu,ite_true,ite_false,Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb; exact eb))
theorem z123 {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),uz.testBit (i * Q.length + j)=z.testBit P[i]∧vz.testBit (i * Q.length + j)=z.testBit Q[j]) :
    z9 u P Q (bif u then xor uz vz else land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
  set K:=P.length * Q.length
  have hk_lt : (bif u then xor uz vz else land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K:=by
    cases u
    · exact Nat.and_lt_two_pow _ z92
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _=(i + 1) * Q.length:=by rw [Nat.succ_mul]
      _≤P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [z16,z93 hv_lt hlt_idx,eu,ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm; exact hm))
  · rw [z64,eu,ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm; exact hm))
theorem z30 (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z::z14 ja a (z14 jb b [])).map W).toFinset=(z40 rest a b z ja jb).toFinset:=by
  ext v; cases ja <;> cases jb <;> simp only [z40,z14,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem z82 {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next,z7 u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o=true) (nk : (z40 (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ z27 (prefWs ++ bsWs) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq : s.length - 2=(prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb)≤k)
    (hmc : z9 u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset=(z40 (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : z81 u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs=some hs') :
    z7 u (W T0) k (z40 (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
  unfold z81 at hbr
  cases hc : blt k (add (s.length - 2) (add (bl ja) (bl jb)))||!(beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : z127 u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact z152 ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact z107 ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem z125 {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next,z7 u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a::b::(prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb)≤k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : z9 u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : z9 u t.mts t.xts kaM [a]) (hkb : z9 u t.mts t.xts kbM [b])
    (hkz : z9 u t.mts t.xts kz [nb o a b])
    (hchk : z20 u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs=some hs') :
    z7 u (W T0) k (z40 (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk : opOK u o=true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a::b::(prefWs ++ bsWs)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk : (z40 (prefWs ++ bsWs) a b z ja jb).Nodup:=by
    have n1:=z66 jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ z14 jb (W b) ((prefWs ++ bsWs).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [z14,ite_true,List.mem_cons,not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,z66 ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a::b::(prefWs ++ bsWs)).map W:=by
      rcases z78 hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases z78 h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ z27 (prefWs ++ bsWs) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases z157 hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la : land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases beq o 0 <;> cases beq o 1 <;> cases beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold z20 at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2=(prefWs ++ bsWs).length:=by
    have hp:=hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM:=2 ^ (t.mts.length * t.xts.length) - 1
  set n0:=t.cuts.length
  set n1:=t.cuts.length + t.kws.length
  set nl:=next.length
  set cuts:=toC16 t.cuts
  set kwms:=toC16 (t.kws.map mkKwM)
  set nx:=toC16 next
  set m0:=lor kRest kz
  cases h1 : z81 u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (lor m0 (lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : z81 u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : z81 u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact z82 ht hn opk nk sub rlen_eq hfit (z18 hkR hkz) (z30 (prefWs ++ bsWs) a b z false false) hchk
        · exact z82 ht hn opk nk sub rlen_eq hfit (by have h:=z18 (z18 hkR hkz) hkb; rwa [List.append_assoc] at h) (z30 (prefWs ++ bsWs) a b z false true) h3
        · exact z82 ht hn opk nk sub rlen_eq hfit (by have h:=z18 (z18 hkR hkz) hka; rwa [List.append_assoc] at h) (z30 (prefWs ++ bsWs) a b z true false) h2
        · exact z82 ht hn opk nk sub rlen_eq hfit (by have h:=z18 (z18 hkR hkz) (z18 hka hkb); rwa [List.append_assoc] at h) (z30 (prefWs ++ bsWs) a b z true true) h1
theorem z143 {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next,z7 u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a::b::(prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb)≤k)
    (ha : z84 u t.mts t.xts (a,ua,va,kaM)) (hb : z84 u t.mts t.xts (b,ub,vb,kbM))
    (hkR : z9 u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b)≠zero) (hnot1 : W (nb o a b)≠one)
    (hpk : z43 u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs=some hs_out) :
    z7 u (W T) k (z40 (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    z125 ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (z36 ha) (z36 hb) (kz:=kz) hkz (hs:=hs1) (hs':=hs2) hchk
  have ha_u:=fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v:=fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u:=fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v:=fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold z43 at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true,↓reduceIte] at ha_v hb_v
    cases hr0 : (if beq (land a b) 0||beq (land a b) z39||mem1 (land a b) s then some hs
        else z20 false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (land a b) kaM kbM kRest (land (land ua ub) (lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01 : o=0∨o=1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=not_skip_of hnot0 hnot1 hfresh
          change (beq (land a b) 0||beq (land a b) z39||mem1 (land a b) s)=false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=z105 (u:=false) (z:=nb 0 a b) (kz:=land (land ua ub) (lor va vb))
            (Nat.and_lt_two_pow (land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [z16,z16,z34,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _=(if false=true then _ else ((land a b).testBit _&&!((land a b).testBit _)))
            rw [z16,z16]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=not_skip_of hnot0 hnot1 hfresh
          change (beq (lor a b) 0||beq (lor a b) z39||mem1 (lor a b) s)=false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=z105 (u:=false) (z:=nb 1 a b) (kz:=land (lor ua ub) (land va vb))
            (Nat.and_lt_two_pow (lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [z16,z34,z16,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _=(if false=true then _ else ((lor a b).testBit _&&!((lor a b).testBit _)))
            rw [z34,z34]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if beq (land a b) 0||beq (land a b) z39||mem1 (land a b) s then some hs
        else z20 true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (land a b) kaM kbM kRest (xor (land ua ub) (land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if beq (lor a b) 0||beq (lor a b) z39||mem1 (lor a b) s then some hs1
          else z20 true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (lor a b) kaM kbM kRest (xor (lor ua ub) (lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if beq (xor a (land a b)) 0||beq (xor a (land a b)) z39||mem1 (xor a (land a b)) s then some hs2
            else z20 true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (xor a (land a b)) kaM kbM kRest (xor (Nat.sub ua (land ua ub)) (Nat.sub va (land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o=0∨o=1∨o=2∨o=3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=not_skip_of hnot0 hnot1 hfresh
            change (beq (land a b) 0||beq (land a b) z39||mem1 (land a b) s)=false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=z123 (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _=(land a b).testBit _∧_=(land a b).testBit _
              rw [z16,z16]; exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=not_skip_of hnot0 hnot1 hfresh
            change (beq (lor a b) 0||beq (lor a b) z39||mem1 (lor a b) s)=false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=z123 (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _=(lor a b).testBit _∧_=(lor a b).testBit _
              rw [z34,z34]; exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=not_skip_of hnot0 hnot1 hfresh
            change (beq (xor a (land a b)) 0||beq (xor a (land a b)) z39||mem1 (xor a (land a b)) s)=false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=z123 (u:=true) (z:=nb 2 a b) (@z54 ua ub _ ha.1) (@z54 va vb _ ha.2.1) (fun i j hi hj => by
              rw [z42,z42,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _=(xor a (land a b)).testBit _∧_=(xor a (land a b)).testBit _
              rw [z64,z16,z64,z16]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=not_skip_of hnot0 hnot1 hfresh
            change (beq (xor b (land a b)) 0||beq (xor b (land a b)) z39||mem1 (xor b (land a b)) s)=false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=z123 (u:=true) (z:=nb 3 a b) (@z54 ub ua _ hb.1) (@z54 vb va _ hb.2.1) (fun i j hi hj => by
              rw [z42,z42,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _=(xor b (land a b)).testBit _∧_=(xor b (land a b)).testBit _
              rw [z64,z16,z64,z16]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem z162 {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),wsWs=ws.map Prod.fst → (∀ x ∈ ws,z84 u P Q x)→z9 u P Q prefK prefWs → goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (z19 ws) prefK hs=some hs_out → ∀ w ∈ ws,∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),(w.1::(pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧ z9 u P Q kRest (pW ++ bW) ∧ z43 u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs'=some hs_r:=by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs=tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd : z84 u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl,z84 u P Q x:=fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=z117 u P Q tl htl
      unfold goBK at hgo
      cases hst : z19 tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat),z19 l≠[]:=fun l => by
          cases l with | nil => decide | cons hd tl => unfold z19; cases z19 tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : z19 (hd::tl)=(lor hd.2.2.2 sf)::sf::sfs:=by
          unfold z19; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : z9 u P Q sf (tl.map Prod.fst):=by simp only [hst,List.headD_cons] at hsuf; exact hsuf
        have hkR:=z18 hkP hsf_cov
        cases hpk_eq : z43 u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs,tlWs,lor prefK sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : z9 u P Q (lor prefK hd.2.2.2) (hd.1::prefWs):=by
              have hc:=z18 (z36 hhd) hkP
              rwa [show lor hd.2.2.2 prefK=lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1::prefWs) tl tlWs (z19 tl) (lor prefK hd.2.2.2) hs1=some hs_out:=by
              rw [hst]; exact hgo
            obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1::prefWs) (lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,kRest,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem z200 {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),wsWs=ws.map Prod.fst → (∀ x ∈ ws,z84 u P Q x)→z9 u P Q prefK prefWs → goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (z19 ws) prefK hs=some hs_out → ∀ x ∈ ws,∀ y ∈ ws,x.1≠y.1 → (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),(x.1::y.1::(pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧ z9 u P Q kRest (pW ++ bW) ∧ z43 u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs'=some hs_r) ∨ (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),(y.1::x.1::(pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧ z9 u P Q kRest (pW ++ bW) ∧ z43 u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs'=some hs_r):=by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs=tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd : z84 u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl,z84 u P Q z:=fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : z19 tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat),z19 l≠[]:=fun l => by
          cases l with | nil => decide | cons hd tl => unfold z19; cases z19 tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : z19 (hd::tl)=(lor hd.2.2.2 sf)::sf::sfs:=by
          unfold z19; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf::sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (z19 tl) prefK hs=some hs1:=by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩:=z162 tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,kRest,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩:=z162 tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,kRest,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : z9 u P Q (lor prefK hd.2.2.2) (hd.1::prefWs):=by
              have hc:=z18 (z36 hhd) hkP
              rwa [show lor hd.2.2.2 prefK=lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1::prefWs) tl tlWs (z19 tl) (lor prefK hd.2.2.2) hs1=some hs_out:=by rw [hst]; exact hgo
            have res:=ih tlWs (hd.1::prefWs) (lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1::prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd::tl).map Prod.fst):=by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,kRest,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,kRest,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E=true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next,z7 u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z24 t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs=some hs_out) :
    z7 u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=z31 hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s&&!(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h; cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=z171 ha
    have lt:=(z188 ha).2
    have hTm : W T ∉ s.map W:=by
      intro hm; obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s=true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo:=s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (z24 t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst=s:=by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo,z84 u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact z198 u t.mts t.xts (lt w hw)
    apply z180 ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a,ham,rfl⟩:=List.mem_map.mp ha'
    obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp hb'
    have hac : a≠c:=fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo,xa.1=a:=by
      rw [← hfst] at ham
      obtain ⟨xa,hxa,e⟩:=List.mem_map.mp ham
      exact ⟨xa,hxa,e⟩
    have hc_ex : ∃ xc ∈ winfo,xc.1=c:=by
      rw [← hfst] at hcm
      obtain ⟨xc,hxc,e⟩:=List.mem_map.mp hcm
      exact ⟨xc,hxc,e⟩
    obtain ⟨xa,hxa,exa⟩:=ha_ex
    obtain ⟨xc,hxc,exc⟩:=hc_ex
    have hne_xc : xa.1≠xc.1:=by rw [exa,exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (mul t.mts.length t.xts.length)) 1=2 ^ (t.mts.length * t.xts.length) - 1:=rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (z19 winfo) 0 hs=some hs_out:=by rw [← allM_eq]; exact h
    have hpairs:=z200 winfo s [] 0 hs hs_out hfst.symm hwinfo (z102 u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},z84 u t.mts t.xts (p1,u1,v1,k1)→z84 u t.mts t.xts (p2,u2,v2,k2) → (p1::p2::(pW ++ bW)).Perm s → z9 u t.mts t.xts kRest (pW ++ bW) → z43 u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs'=some hs_r → allowed u o→W (nb o p1 p2)=bin d (W a) (W c) → ((pW ++ bW).length + (bl ja + bl jb)≤k) → z7 u (W T) k (z40 (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact z143 ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,kRest,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,kRest,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e1:=(hperm.map W).erase (W a); simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length=(pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb)≤k:=by
        have h:=hlen; unfold z29 at h
        cases ka <;> cases kb <;> simp only [z14,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (z29 (s.map W) (W a) (W c) d ka kb).toFinset=(z40 (pW ++ bW) a c (nb d a c) ka kb).toFinset:=by
        unfold z29 z40; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [z14,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e]; exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a); simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length=(pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka)≤k:=by
        have h:=hlen; unfold z29 at h
        cases ka <;> cases kb <;> simp only [z14,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=z179 hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (z136 hd _ _).symm) fits
      have e : (z29 (s.map W) (W a) (W c) d ka kb).toFinset=(z40 (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset:=by
        unfold z29 z40; rw [W_nb,z136 hd]; ext v; cases ka <;> cases kb <;> simp only [z14,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e]; exact r
theorem z79 {u R T E t k next} (hB : baseOK T R E=true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next,z7 u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z24 t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs=true → LevelN u T (k + 1) Ws
  | [],_,_,_,h => by cases h
  | s::ss,hs,hl,st,hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z24 t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact z79 hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=beq n0 t.cuts.length&&beq n1 (add t.cuts.length t.kws.length) &&beq M t.mts.length&&beq N t.xts.length &&beq pow2N (Nat.pow 2 t.xts.length) &&beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&beq repM (z24 t.xts.length t.mts.length) &&beq allM (Nat.sub (Nat.pow 2 (mul t.mts.length t.xts.length)) 1) &&(PM==t.mts.map (Nat.pow 2))&&(QM==t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=baseOK T R E=true∧TabsP u R T t ∧ n0=t.cuts.length∧n1=t.cuts.length + t.kws.length ∧ M=t.mts.length∧N=t.xts.length ∧ pow2N=Nat.pow 2 t.xts.length ∧ blkM=Nat.sub (Nat.pow 2 t.xts.length) 1 ∧ repM=z24 t.xts.length t.mts.length ∧ allM=Nat.sub (Nat.pow 2 (mul t.mts.length t.xts.length)) 1 ∧ PM=t.mts.map (Nat.pow 2)∧QM=t.xts.map (Nat.pow 2) ∧ cuts=toC16 t.cuts∧kwms=toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E=true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM=true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)):=by
  simp only [cfgChk,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,hPM,hQM,rfl,rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl=next.length) (hnx : nx=toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs=true) :
    LevelN u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact z79 hB ht hI Wpart hs h
def fOf (T : Nat) (x : Fin 6→Bool) : Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat:=if T.testBit 0 then T ^^^ z39 else T
def z11 : List Sig:=z25 [0,1,2,3,4,5]
def z55 (r : Row) (i : Fin 6) : Bool:=bit r (z11.getD i.val zero)
theorem z199 : List.ofFn (fun i : Fin 6 => z11.getD i.val zero)=z11:=rfl
theorem z204 (r : Row) : List.ofFn (z55 r)=z11.map (bit r):=by rw [← z199,List.map_ofFn]; rfl
theorem z193 : ∀ p : Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i)=p:=by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0=true then 2 ^ 0 else 0) + (if p.val.testBit 1=true then 2 ^ 1 else 0) + (if p.val.testBit 2=true then 2 ^ 2 else 0) + (if p.val.testBit 3=true then 2 ^ 3 else 0) + (if p.val.testBit 4=true then 2 ^ 4 else 0) + (if p.val.testBit 5=true then 2 ^ 5 else 0)=p.val
  have hp:=p.isLt
  have hb : ∀ (k : Nat),(if p.val.testBit k=true then 2 ^ k else 0)=(p.val / 2 ^ k % 2) * 2 ^ k:=by
    intro k; rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem z115 (r : Row) (i : Fin 6) : z55 r i=r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩ => exact (z10 r (xN 0)).trans (z52 0 r)
  | ⟨1,_⟩ => exact (z10 r (xN 1)).trans (z52 1 r)
  | ⟨2,_⟩ => exact (z10 r (xN 2)).trans (z52 2 r)
  | ⟨3,_⟩ => exact (z10 r (xN 3)).trans (z52 3 r)
  | ⟨4,_⟩ => exact (z10 r (xN 4)).trans (z52 4 r)
  | ⟨5,_⟩ => exact (z10 r (xN 5)).trans (z52 5 r)
theorem z168 (r : Row) : PEqualNP.MetaComplexity.tableIndex (z55 r)=r.val:=by
  have he : z55 r=fun i : Fin 6 => r.val.testBit i.val:=funext (z115 r)
  rw [he]; exact z193 r
theorem z137 (T : Nat) : ∀ r : Row,bit r (W T)=fOf T (z55 r):=by
  intro r; rw [z10]; simp only [fOf,z168]
theorem z165 (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((z47 C.gates z11).getD i zero)=(C.wires (List.ofFn (z55 r))).getD i false:=by
  rw [← b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),z204]; rfl
def z158 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) + (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem z128 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    z55 (z158 b0 b1 b2 b3 b4 b5) i =(match i with | ⟨0,_⟩ => b0 | ⟨1,_⟩ => b1 | ⟨2,_⟩ => b2 | ⟨3,_⟩ => b3 | ⟨4,_⟩ => b4 | ⟨5,_⟩ => b5):=by
  rw [z115]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) + (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val=_
  set a0:=bif b0 then 1 else 0
  set a1:=bif b1 then 1 else 0
  set a2:=bif b2 then 1 else 0
  set a3:=bif b3 then 1 else 0
  set a4:=bif b4 then 1 else 0
  set a5:=bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0)=2 * a1:=by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0)=4 * a2:=by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0)=8 * a3:=by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0)=16 * a4:=by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0)=32 * a5:=by cases b5 <;> rfl
  have c0 : a0≤1:=by cases b0 <;> decide
  have c1 : a1≤1:=by cases b1 <;> decide
  have c2 : a2≤1:=by cases b2 <;> decide
  have c3 : a3≤1:=by cases b3 <;> decide
  have c4 : a4≤1:=by cases b4 <;> decide
  have c5 : a5≤1:=by cases b5 <;> decide
  rw [h1,h2,h3,h4,h5,Nat.mod_eq_of_lt (by omega),Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  match i with
  | ⟨0,_⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0)=b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2=a0 by omega]; cases b0 <;> rfl
  | ⟨1,_⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0)=b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2=a1 by omega]; cases b1 <;> rfl
  | ⟨2,_⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0)=b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2=a2 by omega]; cases b2 <;> rfl
  | ⟨3,_⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0)=b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2=a3 by omega]; cases b3 <;> rfl
  | ⟨4,_⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0)=b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2=a4 by omega]; cases b4 <;> rfl
  | ⟨5,_⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0)=b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2=a5 by omega]; cases b5 <;> rfl
theorem z140 (x : Fin 6→Bool) :
    z55 (z158 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))=x:=by
  funext i; rw [z128]
  match i with
  | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((z47 C.gates z11).getD C.output zero==W T)=true) :
    ∀ x : Fin 6→Bool,C.eval (List.ofFn x)=fOf T x:=by
  have heq' : (z47 C.gates z11).getD C.output zero=W T:=eq_of_beq heq
  intro x
  rw [← z140 x]
  change (C.wires (List.ofFn (z55 (z158 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false=_
  rw [← z165 C h C.output (z158 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',z137]
theorem z186 {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ z39 else T_raw) [0,1,2,3,4,5] E=true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u=false→∀ g ∈ C.gates,z23 g=false)
    (h0 : T_raw.testBit 0=false∨u=true)
    (computes : ∀ x : Fin 6→Bool,C.eval (List.ofFn x)=fOf T_raw x) :
    ∃ k,k≤C.gates.countP (fun g => !z23 g)∧z26 u (W (if T_raw.testBit 0 then T_raw ^^^ z39 else T_raw)) k z11.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ z39 else T_raw
  have b:=z31 hB
  have goalEq : (z47 C.gates z11).getD C.output zero=W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row:=⟨j,hj⟩
    exact (z165 C legal C.output r).trans ((computes (z55 r)).trans (z137 T_raw r).symm)
  have hnorm : nrm u (W T_raw)=W Tp:=by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp=T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw : bit 0 (W T_raw)=false:=(z10 0 T_raw).trans hb0
      rw [ht,z153 hbw]
    · have hu : u=true:=h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp=T_raw ^^^ z39:=by simp only [Tp,hb0,ite_true]
      have hbw : bit 0 (W T_raw)=true:=(z10 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw,Bool.true_and,ite_true]
      apply z32; intro r; rw [bit_neg,z10,z10]
      have hfr : z39.testBit r.val=true:=by have:=r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor,hfr]; cases T_raw.testBit r.val <;> rfl
  have out:=get_rep (u:=u) (z47 C.gates z11) C.output
  unfold z69 at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=extract (u:=u) C.gates z11 legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold z11 at sub
  rw [z163 b.2.2.2.1] at sub
  have eq : S=z11.toFinset:=by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact z76 run z11 a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem z183 {u : Bool} {T L : Nat} {E} (hB : baseOK T [0,1,2,3,4,5] E=true) (low : LowN u [0,1,2,3,4,5] T L) :
    ∀ k,k < L→¬z26 u (W T) k z11.toFinset:=by
  intro k small run
  have nd : z11.Nodup:=(z31 hB).2.2.1
  have steps:=z141 run z11 nd rfl
  obtain ⟨q,bank,built,hit,_⟩:=z96 (z28 (z31 hB).2.2.2.2.2) steps (z11.map z6) z13.start (fun _ h => Or.inl h)
  have bound:=low q bank built hit
  omega
theorem z173 (g : Gate) (hg : g.op=GateOp.and∨g.op=GateOp.or) (a b : List Bool)
    (hle : ∀ i,a.getD i false=true→b.getD i false=true) :
    g.op.eval (g.inputs.map fun i => a.getD i false)=true → g.op.eval (g.inputs.map fun i => b.getD i false)=true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq]; rintro h1 _ ⟨i,hi,rfl⟩; exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq]; rintro ⟨_,⟨i,hi,rfl⟩,h1⟩; exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem z38 (gs : List Gate) (hgs : ∀ g ∈ gs,g.op=GateOp.and∨g.op=GateOp.or)
    (a b : List Bool) (hlen : a.length=b.length) (hle : ∀ i,a.getD i false=true→b.getD i false=true) :
    ∀ i,(gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false=true → (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false=true:=by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length:=hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega),List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j=a.length:=by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hj ⊢
      exact z173 g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)∧g.inputs.length≤2)
    (hno : ∀ g ∈ gs,z23 g=false) :
    ∀ g ∈ gs,g.op=GateOp.and∨g.op=GateOp.or:=by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have:=hno g hg
    simp only [z23,h,Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP z23=1) :
    ∃ pre g post,gs=pre ++ g::post∧z23 g=true ∧ (∀ x ∈ pre,z23 x=false)∧(∀ x ∈ post,z23 x=false):=by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : z23 g
    · simp only [hg,Bool.false_eq_true,↓reduceIte] at h
      obtain ⟨pre,g',post,eq,hg',hp,hq⟩:=ih h
      refine ⟨g::pre,g',post,by rw [eq]; rfl,hg',?_,hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg,↓reduceIte] at h
      refine ⟨[],g,gs,rfl,hg,fun _ h' => False.elim (List.not_mem_nil h'),?_⟩
      intro x hx
      have hz0 : gs.countP z23=0:=by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : z23 x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length=a.length + gs.length:=by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q=p) :
    ∀ i,(List.ofFn fun j : Fin 6 => p.testBit j).getD i false=true → (List.ofFn fun j : Fin 6 => q.testBit j).getD i false=true:=by
  intro i hi
  have hi6 : i < 6:=by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn,hi6]),List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn,hi6]),List.getElem_ofFn]
  have he : (p &&& q).testBit i=p.testBit i:=congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and,hi,Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length=wb.length)
    (hle : ∀ i,wa.getD i false=true→wb.getD i false=true) (hveq : va=vb) :
    ∀ i,(wa ++ [va]).getD i false=true→(wb ++ [vb]).getD i false=true:=by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length:=hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega),List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i=wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op=GateOp.not) {wa wb : List Bool}
    (hle : ∀ i,wa.getD i false=true→wb.getD i false=true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false)=true → g.op.eval (g.inputs.map fun j => wa.getD j false)=true:=by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil,List.headD_nil,GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin,List.map_cons,List.headD_cons,GateOp.eval,Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false=true:=by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma countP_split (gs : List Gate) :
    gs.countP z23 + gs.countP (fun q => !z23 q)=gs.length:=by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases z23 g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=blt p0 64&&blt p1 64&&blt p2 64&&blt p3 64 &&beq (land p0 p1) p0&&beq (land p1 p2) p1&&beq (land p2 p3) p2 &&T.testBit p0&&!(T.testBit p1)&&T.testBit p2&&!(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : beq (plainOf T) Tp=true)
    (hnm : nm2OK T p0 p1 p2 p3=true)
    (hB : baseOK Tp [0,1,2,3,4,5] E=true)
    (hf : LowN true [0,1,2,3,4,5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False:=by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ z39 else T)=Tp:=Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ z39 else T) [0,1,2,3,4,5] E=true:=hTpEq.symm ▸ hB
  simp only [nm2OK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01'⟩,h12'⟩,h23'⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
  have h01 : p0 &&& p1=p0:=Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2=p1:=Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3=p2:=Nat.eq_of_beq_eq_true h23'
  obtain ⟨C,legal,hs,correct⟩:=h
  change C.gates.length≤t at hs
  have twoNots : 2≤C.gates.countP z23:=by
    by_contra hlt2
    have hle1 : C.gates.countP z23≤1:=by omega
    let x:=fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64),C.eval (x p)=T.testBit p:=by
      intro p hp
      rw [correct]; unfold fOf; have:=z193 ⟨p,hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP z23) with h0 | hpos
    · have hno : ∀ g ∈ C.gates,z23 g=false:=fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false=true :=z38 C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1)=false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP z23=1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)∧q.inputs.length≤2 :=fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)∧q.inputs.length≤2 :=fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op=GateOp.not:=by cases hgo : g.op <;> simp only [z23,hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW:=fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW:=fun p : Nat => pre.foldl stepW (x p)
      let gval:=fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat,C.wires (x p)=post.foldl stepW (preW p ++ [gval p]):=by
        intro p; unfold Circuit.wires; rw [eqg,List.foldl_append,List.foldl_cons]
      have hpre01 : ∀ i,(preW p0).getD i false=true→(preW p1).getD i false=true :=z38 pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false=true→(preW p2).getD i false=true :=z38 pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false=true→(preW p3).getD i false=true :=z38 pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length=(preW p1).length:=by
        dsimp only [preW,stepW]; rw [wires_len,wires_len]; simp only [x,List.length_ofFn]
      have l23 : (preW p2).length=(preW p3).length:=by
        dsimp only [preW,stepW]; rw [wires_len,wires_len]; simp only [x,List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2=false:=by
          by_contra hv2t
          have h2t : gval p2=true:=by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have:=not_eval_anti g hgop hpre12 h2t
          change gval p1=true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3=false:=by
          by_contra hv3t
          have h3t : gval p3=true:=by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have:=not_eval_anti g hgop hpre23 h3t
          change gval p2=true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23:=le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false=true:=by
          rw [wsplit p3]
          apply z38 post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3)=false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0=true:=not_eval_anti g hgop hpre01 hv1
        have hstep01:=le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false=true:=by
          rw [wsplit p1]
          apply z38 post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1)=false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum:=countP_split C.gates
  have lt : C.gates.countP (fun q => !z23 q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=z186 hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact z183 hB hf k (by omega) (hTpEq ▸ run)

def tabG (t : List (List Nat)) (i : Nat) : Nat :=
  match nth t (Nat.div i 64) with
  | some c => (match nth c (Nat.mod i 64) with | some v => v | none => 0)
  | none => 0
def insA (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => bif Nat.blt x y then x :: y :: ys else y :: insA x ys
def rdK : List Nat → Nat → List Nat × Nat
  | [], x => ([], x)
  | y :: ys, x =>
    let r := rdK ys (Nat.div x 2)
    (bif Nat.beq (Nat.mod x 2) 1 then y :: r.1 else r.1, r.2)
def rdAdd (t : List (List Nat)) (p2b : Nat) : Nat → Nat → List Nat → List Nat × Nat
  | 0, x, acc => (acc, x)
  | n + 1, x, acc =>
    let r :=
      bif Nat.beq (Nat.mod x 2) 0 then
        (tabG t (Nat.mod (Nat.div x 2) 16), Nat.div x 32)
      else bif Nat.beq (Nat.mod x 4) 1 then
        (tabG t (Nat.add 16 (Nat.mod (Nat.div x 4) 64)), Nat.div x 256)
      else
        (tabG t (Nat.mod (Nat.div x 4) p2b), Nat.div (Nat.div x 4) p2b)
    rdAdd t p2b n r.2 (insA r.1 acc)
def rdLv (t : List (List Nat)) (p2b : Nat) : Nat → List Nat → Nat → List (List Nat)
  | 0, _, _ => []
  | n + 1, prev, x =>
    let k := rdK prev x
    let a := rdAdd t p2b (Nat.mod k.2 16) (Nat.div k.2 16) k.1
    a.1 :: rdLv t p2b n a.1 a.2
def rdH (n1 p2c p2r : Nat) : Nat → Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, _, _ => []
  | f + 1, c, lc, lc2, x =>
    bif Nat.beq (Nat.mod x 2) 0 then lc :: rdH n1 p2c p2r f c lc lc2 (Nat.div x 2)
    else bif Nat.beq (Nat.mod x 8) 1 then lc2 :: rdH n1 p2c p2r f c lc2 lc (Nat.div x 8)
    else bif Nat.beq (Nat.mod x 8) 5 then
      let v := Nat.mod (Nat.div x 8) 2
      v :: rdH n1 p2c p2r f c v lc (Nat.div x 16)
    else bif Nat.beq (Nat.mod x 8) 3 then
      let v := Nat.add 2 (Nat.mod (Nat.div x 8) 8)
      v :: rdH n1 p2c p2r f c v lc (Nat.div x 64)
    else bif Nat.beq (Nat.mod x 16) 7 then
      Nat.add n1 c :: rdH n1 p2c p2r f (Nat.add c 1) lc lc2 (Nat.div x 16)
    else bif Nat.beq (Nat.mod x 32) 15 then
      let v := Nat.add 10 (Nat.mod (Nat.div x 32) 16)
      v :: rdH n1 p2c p2r f c v lc (Nat.div x 512)
    else bif Nat.beq (Nat.mod x 64) 31 then
      let v := Nat.add n1 (Nat.sub c (Nat.add 1 (Nat.mod (Nat.div x 64) 32)))
      v :: rdH n1 p2c p2r f c lc lc2 (Nat.div x 2048)
    else bif Nat.beq (Nat.mod x 128) 63 then
      Nat.add n1 (Nat.mod (Nat.div x 128) p2r) :: rdH n1 p2c p2r f c lc lc2 (Nat.div (Nat.div x 128) p2r)
    else
      let v := Nat.mod (Nat.div x 128) p2c
      v :: rdH n1 p2c p2r f c v lc (Nat.div (Nat.div x 128) p2c)
theorem z0 {u R T} : ∀ p ∈ ([] : List SliceD), SliceProp u R T p := fun _ h => by cases h
theorem zC {u R T} {s : SliceD} {Z : List SliceD} (hs : SliceProp u R T s)
    (hZ : ∀ p ∈ Z, SliceProp u R T p) : ∀ p ∈ s :: Z, SliceProp u R T p :=
  fun _ hp => (List.mem_cons.mp hp).elim (fun e => e ▸ hs) (hZ _)
def R1 : List Nat := [0]
def R2 : List Nat := [0,1]
def R3 : List Nat := [0,1,2]
def R4 : List Nat := [0,1,2,3]
def R5 : List Nat := [0,1,2,3,4]
def R6 : List Nat := [0,1,2,3,4,5]
abbrev DC (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) :=
  DagCfg true R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM))
abbrev LV (T k : Nat) (d : List (List Nat)) := LevelN true T k d
theorem mS {R T E R' E' G d L vs flip} (hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN true R' G L) (w : Nat) (h : sliceChk true R T R' G d vs w flip = true) : SliceProp true R T (d, L, vs, flip) :=
  mkSlice (w := w) hB hB' hL h
theorem mM {R T E R' E' G d L vs flip} (hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN true R' G L) (fTab : List Nat) (h : mapSliceChk true R T R' G d vs fTab flip = true) : SliceProp true R T (d, L, vs, flip) :=
  mkMapSlice (fTab := fTab) hB hB' hL h
theorem mkD {R T E mts xts n0 n1 blkM M N pow2N repM allM PM QM} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (t : Tabs)
    (hB : baseOK T R E = true) (hZ : ∀ p ∈ Z, SliceProp true R T p)
    (ht : t = (C.map (mkCut true Z),[],[[]],mts,xts))
    (h : (C.all (fun c => Nat.blt c.1 Z.length) && tabsRestOK T t && cfgChk t n0 n1 blkM M N pow2N repM allM PM QM) = true) :
    DC R T E t n0 n1 blkM M N pow2N repM allM PM QM := by
  simp only [Bool.and_eq_true] at h
  exact mkDagCfg hB (mkTabsP (ht ▸ cutsGood hZ h.1.1) h.1.2) h.2
theorem mkL {R T E t k next n0 n1 nl blkM M N pow2N repM allM PM QM} (nx : List (List (List Nat)))
    (wp : List (List Nat)) (p2c p2r f c0 x : Nat)
    (hC : DC R T E t n0 n1 blkM M N pow2N repM allM PM QM)
    (hI : LV T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : let lc0 := bif Nat.beq n1 0 then 1073741824 else 0
      levelLoop true T k n0 n1 nl blkM pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms nx wp (rdH n1 p2c p2r f c0 lc0 lc0 x) = true) :
    LV T (k + 1) wp := levelStep_fast (rdH n1 p2c p2r f c0 (bif Nat.beq n1 0 then 1073741824 else 0) (bif Nat.beq n1 0 then 1073741824 else 0) x) hC hI hnl hnx h
def WT : List (List Nat) := [[0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xcccccccccccccccc,0xffffffff00000000,0xff000000ff000000,0x4444444444444444,0xf000f000f000f000,0xa0a0a0a0a0a0a0a0,0xaaaa0000aaaa,0xc0c0c0c0c0c0c0c0,0xff000000ff00,0xaaaaaa00aaaaaa,0xeeeeeeeeeeeeeeee,0x5050505050505050,0xffffccccffffcccc,0xaa00aa00aa00aa,0xfcfcf0f0fcfcf0f0,0x3300330033003300,0xff000000ff0000,0xffffff00ffffff00,0x4c4c4c4c4c4c4c4c,0xf0f00000f0f0,0xcc00cc00cc00cc,0xaa00aa00aa00aa00,0xc0c0c0c0c0c0c0c,0x8888888888888888,0xfffff0f0fffff0f0,0xfcfcfcfcfcfcfcfc,0xcc00cc00cc00cc00,0x2222222222222222,0xcccc0000cccc,0xaaaa0000aaaa0000,0xecececececececec,0xf0f00000f0f00000,0xcccc0000cccc0000,0x3030303030303030,0xffccccccffcccccc,0xaaa0aaa0aaa0aaa,0x3333000033330000,0xffffaaaaffffaaaa,0xeeeeeeee,0xb0b0b0b0b0b0b0b0,0xf000f000f000f0,0xfafafafafafafafa,0xccc0ccc0ccc0ccc,0xffccffccffccffcc,0xeaeaeaeaeaeaeaea,0xa0a0a0a0a0a0a0a,0xff44ff44ff44ff44,0xffff0000ffff00,0xf0f05050f0f05050,0xfcfcfcfc,0xf0f0f000f0f0f0,0xffaaaaaaffaaaaaa,0xffaaffaaffaaffaa,0xf040f040f040f040,0xff00cc00ff00cc00,0xf050f050f050f050,0x5500550055005500,0x5a5a5a5a5a5a5a5a,0xfcf0fcf0fcf0fcf0,0xffff0c0cffff0c0c],[0xfff0fff0fff0fff0,0xf000f000f000f00,0xee00ee00ee00ee00,0xcccccc00cccccc,0xff550000ff550000,0xaaaaa0a0aaaaa0a0,0x6666666666666666,0x7070707070707070,0xf0f0fff0f0f0fff0,0xeeee0000eeee,0xf0f0a0a0f0f0a0a,0xcccceeeecccceeee,0xf0f0a0a0f0f0a0a0,0xffffffff0a0a0a0a,0x3f003f003f003f00,0x2a2a2a2a2a2a2a2a,0x8c8c8c8c8c8c8c8c,0xf0000000f0000000,0xf4f4f4f4f4f4f4f4,0xbabababababababa,0x22aa22aa22aa22aa,0xc000c000c000c000,0xff005500ff005500,0xffff4444ffff4444,0x5555505055555050,0x5555444455554444,0x30f030f030f030f0,0xe0e0e0e0e0e0e0e0,0xfff0f0f0fff0f0f0,0xffff00aaffff00aa,0xfff00000fff0000,0xf0f0c0c0f0f0c0c,0xffcc0000ffcc0000,0x3300ff003300ff00,0xcccc4444cccc4444,0xeecceecceecceecc,0xbbbbb0b0bbbbb0b0,0xecececec,0x3333330033333300,0x3333303033333030,0xffffaa00ffffaa00,0x55ff000055ff0000,0xcceecceecceeccee,0xaaaa8888aaaa8888,0x44444c4c44444c4c,0x8a8a8a8a8a8a8a8a,0xfaaafaaafaaafaaa,0x3300000033000000,0xffff5050ffff5050,0xcceeeeeecceeeeee,0xaa22aa00aa22aa,0xfcccfcccfcccfccc,0xf00ff000f00ff00,0xff003300ff003300,0xf0f0fcfcf0f0fcfc,0xa8a8a0a0a8a8a0a0,0xaeaeaeaeaeaeaeae,0xeeaaeeaaeeaaeeaa,0xe0e0e0e0e0e0e0e,0xf0000000f000000,0xccff0000ccff0000,0xfc00f000fc00f000,0xf000f0f0f000f0f0,0x5555000055550000],[0x3c3c3c3c3c3c3c3c,0xcc44cc44cc44cc44,0x5454545454545454,0xffaaff00ffaaff00,0xff00ffaaff00ffaa,0xffaa0000ffaa,0xffff8888ffff8888,0xa8a8a8a8a8a8a8a8,0xf0f00000f0f0000,0xff000f00ff000f00,0x5500ff005500ff00,0xfffff000fffff000,0xffaa0000ffaa0000,0xf0a0f0a0f0a0f0a,0xf4f4f4f4,0xffffa0a0ffffa0a0,0xffff3030ffff3030,0xf0f03030f0f03030,0xccc0ccc0ccc0ccc0,0xf030f030f030f030,0xcc000000cc000000,0xccffccccccffcccc,0xff330000ff330000,0xcc00ff00cc00ff00,0xff00aaaaff00aaaa,0xaaaaaa00aaaaaa00,0xf0f0fafaf0f0fafa,0xaaaa00aaaaaa00aa,0xaa00aaaaaa00aaaa,0xffff2222ffff2222,0x3333222233332222,0xffcc0000ffcc,0xacacacacacacacac,0x4040404040404040,0xffc0ffc0ffc0ffc0,0xf300f300f300f300,0xc8c8c8c8c8c8c8c8,0xf3f30000f3f30000,0xaaaa0a0aaaaa0a0a,0xf0f0f000f0f0f000,0xaa00ff00aa00ff00,0xeeeeee00eeeeee,0xff00ccccff00cccc,0x5f5f50505f5f5050,0xb3b3b0b0b3b3b0b0,0xf8f8f8f8f8f8f8f8,0x5f5f4c4c5f5f4c4c,0xffff4c4cffff4c4c,0xf0f0c0c0f0f0c0c0,0xcccc8888cccc8888,0xdd00dd00dd00dd00,0xcf00cf00cf00cf00,0xc0f0c0f0c0f0c0f0,0xee00ee00ee00ee,0x3322332233223322,0xffcccc00ffcccc,0xfcf0f0f0fcf0f0f0,0xf3f0f3f0f3f0f3f0,0xf0ff0000f0ff0000,0xf000ff00f000ff00,0xff0f0000ff0f0000,0xc4c4c4c4c4c4c4c4,0xf000faaaf000faaa,0x4444ff444444ff44],[0xaa000000aa000000,0xff00aa00ff00aa00,0xcccccc00cccccc00,0x4e4e4e4e4e4e4e4e,0xafaf8c8cafaf8c8c,0xb8b8b8b8b8b8b8b8,0xcececececececece,0xdcdcdcdcdcdcdcdc,0xa2a2a2a2a2a2a2a2,0x7700770077007700,0xd0d0d0d0d0d0d0d0,0xf0faf0faf0faf0fa,0x3232323232323232,0xccccffccccccffcc,0xf0fff0f0f0fff0f0,0xff444444ff444444,0xf0f000f0f0f000f0,0xffff3300ffff3300,0xf0a0a0a0f0a0a0a,0xff00cc00ff00cc,0xff22ff22ff22ff22,0xccccc0c0ccccc0c0,0xfcfc0000fcfc,0x2aaa2aaa2aaa2aaa,0x3000300030003000,0xc000c000c000c0,0xcc0ccc0ccc0ccc0c,0xc0ccc0ccc0ccc0cc,0xf500f500f500f500,0xcc88cc88cc88cc88,0xfc00fc00fc00fc00,0xffc0c0c0ffc0c0c0,0xff0f0f00ff0f0f0,0xf0fcfcfcf0fcfcfc,0xfc00ff00fc00ff00,0xf3f3f0f0f3f3f0f0,0xea00ea00ea00ea,0xf0505050f0505050,0x44cc44cc44cc44cc,0xaaeeaaeeaaeeaaee,0xaa000000aa00,0xffff5500ffff5500,0xff55ff00ff55ff00,0xff001100ff001100,0xfc00f000fc00f0,0xeeccaa00eeccaa00,0x3000f0003000f00,0xbb00bb00bb00bb00,0x7777707077777070,0xa0a0ececa0a0ecec,0x4444404044444040,0xecec0000ecec,0xcccceeee,0xa0a0b0b0a0a0b0b0,0xeeeeececeeeeecec,0xbbbbbababbbbbaba,0xf2f2f2f2f2f2f2f2,0x1010101010101010,0xffffc0c0ffffc0c0,0xaa22aa22aa22aa22,0x50f050f050f050f0,0xa888a888a888a888,0x222a222a222a222a,0xff00ff00ff00ff0],[0xc000c000c000c00,0xaa88aa88aa88aa88,0xf0c0f0c0f0c0f0c0,0xf0c0f0c0f0c0f0c,0xa000a000a000a000,0xaa0aaa0aaa0aaa0a,0xff333300ff333300,0xff0c0c0cff0c0c0c,0xccffcc00ccffcc,0x33cccccc33cccccc,0x3f3f00003f3f0000,0xffff00ccffff00cc,0xff00ffccff00ffcc,0xfcfcccccfcfccccc,0xc0ccccc0c0ccccc,0x303000003030000,0x33ff000033ff0000,0xcfcccfcccfcccfcc,0xccccfcfcccccfcfc,0xc444c444c444c444,0xff440000ff440000,0xccaaee00ccaaee,0xc0c04040c0c04040,0xf0000000f000,0xffff00f0ffff00f0,0xa0aaaaa0a0aaaaa,0x55aa55aa55aa55aa,0xaaffaa00aaffaa,0xffaa00aaffaa00aa,0x4444cccc4444cccc,0xaaaaff00aaaaff00,0xcccc00cccccc00cc,0xaa000000aa0000,0xaa000000aa,0xff00aa00ff00aa,0xfcf0f000fcf0f0,0xfcf4f4f4fcf4f4f4,0x11ff000011ff0000,0xaa00eeccaa00eecc,0xff55cc44ff55cc44,0xffffcc00ffffcc00,0x33cc33cc33cc33cc,0x2020a0a02020a0a,0x88aaaaaa88aaaaaa,0xcc444444cc444444,0xdddd0000dddd0000,0xffcc00ccffcc00cc,0x222200002222,0xaaaa2222aaaa2222,0xffcc5544ffcc5544,0xbcbcbcbcbcbcbcbc,0xecec,0xb300b300b300b300,0xf0f08080f0f08080,0xf0f04040f0f04040,0xffffb0b0ffffb0b0,0xf0f0b0b0f0f0b0b0,0xbbbb8888bbbb8888,0xffffececffffecec,0x5c5c5c5c5c5c5c5c,0xc0c8c8c0c0c8c8c,0x5050707050507070,0xafafaeaeafafaeae,0xfafa0000fafa],[0xe2e2e2e2e2e2e2e2,0xffff1010ffff1010,0x444400004444,0xaaaaeeeeaaaaeeee,0xd8d8d8d8d8d8d8d8,0xf888f888f888f888,0xf222f222f222f222,0xff0aff0aff0aff0a,0x5544554455445544,0xa0aaa0aaa0aaa0aa,0xf0ccffccf0ccffcc,0xf0ffccccf0ffcccc,0xfffff000fffff00,0x3f3f3f003f3f3f00,0xf3f3f300f3f3f300,0xf0c0c0c0f0c0c0c,0xccccccc0ccccccc,0xfcff0000fcff0000,0xfcfcfc00fcfcfc,0xfcf00000fcf00000,0x300030003000300,0xaaa0aaa0aaa0aaa0,0xaaaaaaa0aaaaaaa,0xaaaa0aaaaaaa0aaa,0xaea0aea0aea0aea,0xeaea00eaeaea00ea,0xfaeafaeafaeafaea,0xff440000ff44,0xf040f040f040f04,0xa000f0f0a000f0f0,0xf0005000f0005000,0xf444f444f444f444,0xafaf0000afaf0000,0x5050f0f05050f0f0,0x5555aaaa5555aaaa,0xaaee00ccaaee00cc,0xa0a00000a0a0,0xaaff0000aaff0000,0xfff0ff00fff0ff00,0xff00fff0ff00fff0,0xfc54f050fc54f050,0x2aa0aaa02aa0aaa,0xff030000ff030000,0x57005f0057005f00,0xee44ee44ee44ee44,0xaaeeee00aaeeee,0xff004400ff004400,0xffddccccffddcccc,0xaaeeaa00aaeeaa,0x30f0000030f0000,0x33cc000033cc0000,0xaaa8aaa0aaa8aaa0,0xff880000ff880000,0xee000000ee000000,0xeeee0000eeee0000,0xffdd0000ffdd0000,0xbb000000bb000000,0xbbbb0000bbbb0000,0xeecc0000eecc0000,0x55ff44cc55ff44cc,0xf0f000a0f0f000a,0xcccccceeccccccee,0xee00cc00ee00cc00,0xffccff00ffccff00],[0xffaaeeaaffaaeeaa,0x5500000055000000,0x2200220022002200,0x22002200220022,0xddccddccddccddcc,0xeeeecccceeeecccc,0xddddccccddddcccc,0xffffffccffffffcc,0x88aa88aa88aa88aa,0x330000003300,0x8888aaaa8888aaaa,0xff33ff00ff33ff00,0xeeee4444eeee4444,0xffccddccffccddcc,0x22aaaa0022aaaa,0xff00dd00ff00dd00,0xf000f0a0f000f0a,0xbbaabbaabbaabbaa,0xf0f0f0f0f0f01010,0xa0a0a0a0a0a0ecec,0x4c4c4c4c,0xffa0ffa0ffa0ffa0,0x5f005f005f005f00,0xffff5a5affff5a5a,0x5a5a00005a5a,0xf0f08080f0f0808,0x6060606060606060,0xffffeeee,0xeeee,0xe0e4e4e0e0e4e4e,0x4a4a4a4a4a4a4a4a,0xf0f04040f0f0404,0xfafac8c8fafac8c8,0xfcfca8a8fcfca8a8,0xfcfcececfcfcecec,0xffffecec,0x44444444,0x3333202033332020,0x3333101033331010,0x8282828282828282,0xa0a0a2a2a0a0a2a2,0x88888c8c88888c8c,0x88888a8a88888a8a,0x8080808080808080,0xffff7070ffff7070,0xffffeeeeffffeeee,0xe4e4e4e4e4e4e4e4,0xc0c00000c0c,0xffffffff10101010,0xcccc0c0ccccc0c0c,0xffff0a0affff0a0a,0xfffffcfcfffffcfc,0x4c4c00004c4c,0x5050404050504040,0xc0c0e0e0c0c0e0e0,0xc0c0eaeac0c0eaea,0xc0caeae0c0caeae,0x5555545455555454,0xa0a8a8a0a0a8a8a,0xfafababafafababa,0x505000005050,0x2aea2aea2aea2aea,0x2afa2afa2afa2afa,0x3fc03fc03fc03fc0],[0x2eaa2eaa2eaa2eaa,0x2faa2faa2faa2faa,0x3cf03cf03cf03cf0,0x3ccc3ccc3ccc3ccc,0x3ff03ff03ff03ff0,0xfcc0fcc0fcc0fcc0,0xcc00cc00cc00cc0,0xcff0cff0cff0cff0,0xa00aa00aa00aa00a,0xc00cc00cc00cc00c,0x7000700070007000,0x8f008f008f008f00,0x80f080f080f080f0,0xdd88dd88dd88dd88,0xd000d000d000d000,0x2f002f002f002f00,0x20f020f020f020f0,0xeaaaeaaaeaaaeaaa,0xcfc0cfc0cfc0cfc0,0xfc0cfc0cfc0cfc0c,0xefaaefaaefaaefaa,0xccf0ccf0ccf0ccf0,0xf0ccf0ccf0ccf0cc,0xeafaeafaeafaeafa,0x88cc88cc88cc88cc,0xfc00fc00fc00fc,0xaafaaafaaafaaafa,0xafaaafaaafaaafaa,0xf550f550f550f550,0x3f3f00003f3f00,0xc0ffffc0c0ffffc0,0xf3f30000f3f300,0xcffff0c0cffff0c,0xcc0c0ccccc0c0ccc,0xfccffcc0fccffcc,0xfffcccc0fffcccc,0xccf0f0f0ccf0f0f0,0x33ffff0033ffff00,0xf0ccccccf0cccccc,0xf0ffff00f0ffff00,0xcccc0000cccc00,0xcc0000cccc0000cc,0xf0f00000f0f000,0xf0fffff0f0fffff0,0xf0f00000f0f00,0xf00000f0f00000f0,0x3f0000003f000000,0xc0ff0000c0ff0000,0xc000ff00c000ff00,0xc0c0ffc0c0c0ffc0,0xc0ffc0c0c0ffc0c0,0xfc000000fc000000,0xf3000000f3000000,0xcff00000cff0000,0xc00ff000c00ff00,0xc0cff0c0c0cff0c,0xcff0c0c0cff0c0c,0xff303030ff303030,0xf0f30000f0f30000,0xf0cffcc0f0cffcc,0xf0c0ffccf0c0ffcc,0xf0fc0000f0fc0000,0xf0300000f0300000,0xc0f0f000c0f0f0],[0xf0fc00ccf0fc00cc,0xccf0fc00ccf0fc,0xf3f00000f3f00000,0xf3f03300f3f03300,0x3f0f33003f0f3300,0xfff0ccc0fff0ccc,0xf0ffc0ccf0ffc0cc,0xf000f300f000f300,0xf000fc00f000fc00,0xf0003000f0003000,0xf0c0f000f0c0f0,0xf000fcccf000fccc,0xf0ccfc00f0ccfc,0xf300f000f300f000,0xf333f000f333f000,0x3f330f003f330f00,0xfcffccccfcffcccc,0xfcccffccfcccffcc,0xf3f0f0f0f3f0f0f0,0xfcccccccfccccccc,0xfcfc0000fcfc0000,0xcfcf0000cfcf0000,0xf0fcf0fcf0fcf0fc,0xc0c0f0f0c0c0f0f0,0x3330333033303330,0xfff00000fff00000,0xccfcccfcccfcccfc,0xffff0f00ffff0f00,0xff00f000ff00f000,0xcfcfcccccfcfcccc,0xff0fff00ff0fff00,0xf0f0f000f0f0f00,0xf040faeaf040faea,0xb0b0b000b0b0b0,0xb0b000b0b0b000b0,0xf0400000f0400000,0xfffff040fffff040,0xf0400000f040,0xfbf00000fbf0000,0x44ff440044ff44,0xf4444444f4444444,0x4444f4444444f444,0xbbbb00b0bbbb00b0,0xff4f4444ff4f4444,0x4f44ff444f44ff44,0xff444f44ff444f44,0xf0404040f0404040,0x4040f0404040f040,0xf010f010f010f010,0xffc0ff40ffc0ff40,0xf0305010f0305010,0xeaeaea00eaeaea,0xcaeacaeacaeacaea,0xb000b000b000b0,0xf0f0a000f0f0a000,0xf0f050f0f0f050f0,0xfaf0aa00faf0aa00,0xaa00faf0aa00faf0,0x55ff550055ff5500,0xaaffaa00aaffaa00,0xc040c040c040c040,0xf0500000f0500000,0xf0500000f050,0xf050f0f0f050f0f0],[0xf0f000a0f0f000a0,0xf0f0f050f0f0f050,0xa0f0f000a0f0f0,0xf0fa00aaf0fa00aa,0xaaf0fa00aaf0fa,0xf0a0f000f0a0f000,0xfaaaf000faaaf000,0x5555ff005555ff00,0xffaaaa00ffaaaa,0xf0005000f00050,0xf000f0a0f000f0a0,0xffff0aaaffff0aaa,0xf5550000f5550000,0xfff0f000fff0f00,0xa000a000a000a0,0xa0a00000a0a00000,0xff50ff50ff50ff50,0xaf00af00af00af00,0xf0000000f00000,0xf0000000f0,0x5555550055555500,0xaaaaffaaaaaaffaa,0xaaffaaaaaaffaaaa,0x46464e4e46464e4e,0xee02ee0eee02ee0e,0x200ff000200ff00,0xff020a0aff020a0a,0xff03cc0cff03cc0c,0xff00eeeeff00eeee,0xa800a000a800a000,0x54fc50f054fc50f0,0xff55aaaaff55aaaa,0xff55ccccff55cccc,0x3300aaaa3300aaaa,0x300ff000300ff00,0xccaaeeaaccaaeeaa,0xff330000ff3300,0xfd00f500fd00f500,0xfdfd0000fdfd0000,0xfffc0000fffc0000,0xaa02aa0aaa02aa0a,0xa8aaa0aaa8aaa0aa,0xa8a8aaaaa8a8aaaa,0xfffcf0f0fffcf0f0,0xcceeaaaacceeaaaa,0x3300cccc3300cccc,0xff554444ff554444,0xaa00ccccaa00cccc,0x55aaaaaa55aaaaaa,0xccaaaaaaccaaaaaa,0xccffff00ccffff00,0xccffffccccffffcc,0x33330000333300,0xa8a8aaa8a8a8aaa8,0xa0aaaaaaa0aaaaaa,0xff880000ff88,0xff008800ff008800,0xff888888ff888888,0xff110000ff110000,0xee00eeeeee00eeee,0xddff0000ddff0000,0xffff0022ffff0022,0xff002200ff002200,0x2200ff002200ff00],[0xfff4fff4fff4fff4,0xb000b000b000b00,0x44ff000044ff0000,0x44ff444444ff4444,0xcccceecccccceecc,0xf0f0faf0f0f0faf0,0xddffccccddffcccc,0xccee0000ccee0000,0xfcf4fcf4fcf4fcf4,0xff55aa00ff55aa00,0xccee00aaccee00aa,0xaaccee00aaccee,0x3333110033331100,0x3322330033223300,0xf000a000f000a00,0xf000a000f000a,0x3300bbaa3300bbaa,0xa8a0a8a0a8a0a8a0,0x20a020a020a020a,0xccffcc00ccffcc00,0xf0f0f3f0f0f0f3f0,0x2200aaaa2200aaaa,0xffcc3300ffcc3300,0xfffcfff0fffcfff0,0x2200aa002200aa00,0x3333cccc3333cccc,0xaa008800aa008800,0xaa002200aa002200,0xfcf0fff0fcf0fff0,0xeecccccceecccccc,0xeeaaaaaaeeaaaaaa,0x22aaaaaa22aaaaaa,0xbbaaaaaabbaaaaaa,0xfcfcfffcfcfcfffc,0xff88ff88ff88ff88,0x7777000077770000,0x2222000022220000,0x33000000330000,0x2222aaaa2222aaaa,0xcc00cccccc00cccc,0x5550555055505550,0xeeaaee00eeaaee,0xffaa55aaffaa55aa,0xff445544ff445544,0xeeee00eeeeee00ee,0xff00ff22ff00ff22,0xffaa5500ffaa5500,0xf0a00000f0a0000,0xf0a00000f0a,0x33bb00aa33bb00aa,0xddccffccddccffcc,0x5544ffcc5544ffcc,0xcc00ee00cc00ee00,0x22aa00aa22aa00aa,0xfcfffcfcfcfffcfc,0xb3a2b0a0b3a2b0a0,0x6666606066666060,0xa0a0a0a0a0a0eeee,0xffeeffeeffeeffee,0x1300130013001300,0xffffffff12121212,0xffaaffa0ffaaffa0,0x55005f0055005f00,0x8e8e8e8e8e8e8e8e],[0x606060606060606,0x666600006666,0x5f5f4e4e5f5f4e4e,0xe4e4e4e4,0x1c1c1c1c1c1c1c1c,0xfffffffff0f01010,0xf0f0f0f0b0b0b0b0,0xfffff0f0ffff1010,0x4f4f4c4c4f4f4c4c,0xa0a4e4e0a0a4e4e,0x4f4f4e4e4f4f4e4e,0xbbbbb8b8bbbbb8b8,0x8888b8b88888b8b8,0xdededededededede,0x1212121212121212,0x4848484848484848,0x8484848484848484,0xa0a5a5a0a0a5a5a,0x9c9c9c9c9c9c9c9c,0xffffffff33331010,0xffffffff50501010,0xfcfcecec,0xbebebebebebebebe,0xaaaaaaaaaaaafefe,0xaaaaaaaaaaaa0202,0xf5f5f4f4,0xfffff8f8fffff8f8,0xf8f80000f8f8,0xffff0808ffff0808,0xffffffff08080808,0x707000007070,0xf0f07070f0f07070,0x7272727272727272,0x7474747474747474,0x8888808088888080,0x8888f8f88888f8f8,0x2e2e2e2e2e2e2e2e,0xeeee2222eeee2222,0xfefefefe,0xf0f0e0e0f0f0e0e0,0xf0f01010f0f01010,0xe0e0e0e0,0xf0f0f0f0fefefefe,0xe0e0e0e,0xf0f0f0f010101010,0xffff0000ffffeeee,0xeeeee0e0eeeee0e0,0xffffffff02020202,0xf0f02020f0f02020,0xf0f0d0d0f0f0d0d0,0xddddd0d0ddddd0d0,0xfffff4f4fffff4f4,0xf4f40000f4f4,0xffff0404ffff0404,0xb0b00000b0b0,0xf0f0f4f4f0f0f4f4,0x4444eeee4444eeee,0x4444f4f44444f4f4,0xcccc8080cccc8080,0xccccececccccecec,0xcccc4c4ccccc4c4c,0xa0a08080a0a08080,0x3a3a3a3a3a3a3a3a,0xcacacacacacacaca],[0xfafa3232fafa3232,0xffffffff00000a0a,0xffffffffcececece,0xc4c4c4c4,0xffffffffffff0a0a,0xf5f5c4c4f5f5c4c4,0xa0acece0a0acece,0xffff4040ffff4040,0xffffdcdcffffdcdc,0xffff8c8cffff8c8c,0x5050dcdc5050dcdc,0x5050101050501010,0xafafa0a0afafa0a0,0x3f3f2a2a3f3f2a2a,0xf3f3a2a2f3f3a2a2,0xcfcf8a8acfcf8a8a,0x3030707030307070,0xc0c0d0d0c0c0d0d0,0xc0c4c4c0c0c4c4c,0x3030b0b03030b0b0,0xc0c0c8c8c0c0c8c8,0xfcfcdcdcfcfcdcdc,0xfcfc5454fcfc5454,0x3030baba3030baba,0xaaaa8080aaaa8080,0x5555404055554040,0xaaaaeaeaaaaaeaea,0xffff5454ffff5454,0xaaaaa8a8aaaaa8a8,0xfffffcfc,0xa8a8a8a8,0x54545454,0xfcfc,0xaeae0000aeae,0xaaaaaeaeaaaaaeae,0xbaba0000baba,0x5555101055551010,0xaaaababaaaaababa,0xf5f5f4f4f5f5f4f4,0xfafaeaeafafaeaea,0xa0a0e0e0a0a0e0e0,0x5050d0d05050d0d0,0xa0a0a8a8a0a0a8a8,0x5050545450505454,0xeeeeeaeaeeeeeaea,0xffffffffaaaa0a0a,0x4444545444445454,0xccccfcfc,0xeeeeaeaeeeeeaeae,0x808080808080808,0x888800008888,0xfefefefefefefefe,0x2020202020202020,0x202020202020202,0x404040404040404,0xfffffafafffffafa,0xa0a00000a0a,0xc0c00000c0c0,0x303000003030,0xaaaafafaaaaafafa]]

def s0_T:=0xacacacacacacacac
def s0_E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s0_B:baseOK s0_T R3 s0_E=true:=by decide +kernel
def s0_Z:List SliceD:=[]
theorem s0_Z_ok:∀ p∈s0_Z,SliceProp true R3 s0_T p:=z0
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tabs:=(s0_C.map (mkCut true s0_Z),[],[[]],[2,3,5,7],[0,1,4,6])
theorem s0_cfg:DC R3 s0_T s0_E s0_t 0 0 15 4 4 16 0x1111 0xffff [4,8,32,128] [1,2,16,64]:=mkD s0_t s0_B s0_Z_ok rfl (by decide +kernel)
def s0_d_2:=rdLv WT 1024 1 [] 0x11023
theorem s0_l_2:LV s0_T 2 s0_d_2:=mkL [] s0_d_2 2 2 0 0 0x0 s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
theorem s0_L:LowN true R3 s0_T 3:=lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T:=0xaac8aac8aac8aac8
def s1_E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s1_B:baseOK s1_T R4 s1_E=true:=by decide +kernel
def s1_Z:List SliceD:=[]
theorem s1_Z_ok:∀ p∈s1_Z,SliceProp true R4 s1_T p:=z0
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[],[[]],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
theorem s1_cfg:DC R4 s1_T s1_E s1_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff [8,64,128,512,2048,8192,32768] [1,2,4,16,32,256,1024,4096,16384]:=mkD s1_t s1_B s1_Z_ok rfl (by decide +kernel)
def s1_d_3:=rdLv WT 1024 1 [] 0x11024
theorem s1_l_3:LV s1_T 3 s1_d_3:=mkL [] s1_d_3 2 2 0 0 0x0 s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
theorem s1_L:LowN true R4 s1_T 4:=lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T:=0x2e2e2e2e2e2e2e2e
def s2_E:=[(0,0,1),(1,0,2),(2,2,6)]
theorem s2_B:baseOK s2_T R3 s2_E=true:=by decide +kernel
def s2_Z:List SliceD:=[]
theorem s2_Z_ok:∀ p∈s2_Z,SliceProp true R3 s2_T p:=z0
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,5],[0,4,6,7])
theorem s2_cfg:DC R3 s2_T s2_E s2_t 0 0 15 4 4 16 0x1111 0xffff [2,4,8,32] [1,16,64,128]:=mkD s2_t s2_B s2_Z_ok rfl (by decide +kernel)
def s2_d_2:=rdLv WT 1024 1 [] 0x11023
theorem s2_l_2:LV s2_T 2 s2_d_2:=mkL [] s2_d_2 2 2 0 0 0x0 s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
theorem s2_L:LowN true R3 s2_T 3:=lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T:=0x6666666666666666
def s3_E:=[(0,0,1),(1,0,2)]
theorem s3_B:baseOK s3_T R2 s3_E=true:=by decide +kernel
def s3_Z:List SliceD:=[]
theorem s3_Z_ok:∀ p∈s3_Z,SliceProp true R2 s3_T p:=z0
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[],[[]],[1,2],[0,3])
theorem s3_cfg:DC R2 s3_T s3_E s3_t 0 0 3 2 2 4 5 15 [2,4] [1,8]:=mkD s3_t s3_B s3_Z_ok rfl (by decide +kernel)
def s3_d_2:=rdLv WT 1024 1 [] 0x1022
theorem s3_l_2:LV s3_T 2 s3_d_2:=mkL [] s3_d_2 2 2 0 0 0x0 s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
theorem s3_L:LowN true R2 s3_T 3:=lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T:=0x2c2c2c2c2c2c2c2c
def s4_E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s4_B:baseOK s4_T R3 s4_E=true:=by decide +kernel
def s4_Z:=[(0xaa,3,[1,2],false)]
theorem s4_Z_ok:∀ p∈s4_Z,SliceProp true R3 s4_T p:=zC (mS s4_B s3_B s3_L 1 (by decide +kernel)) (z0)
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5],[0,1,4,6,7])
theorem s4_cfg:DC R3 s4_T s4_E s4_t 1 1 31 3 5 32 0x421 0x7fff [4,8,32] [1,2,16,64,128]:=mkD s4_t s4_B s4_Z_ok rfl (by decide +kernel)
def s4_d_3:=rdLv WT 1024 1 [] 0x11023
theorem s4_l_3:LV s4_T 3 s4_d_3:=mkL [] s4_d_3 2 2 4 0 0x0 s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
theorem s4_L:LowN true R3 s4_T 4:=lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T:=0x9898989898989898
def s5_E:=[(0,2,3),(1,1,3),(2,0,4)]
theorem s5_B:baseOK s5_T R3 s5_E=true:=by decide +kernel
def s5_Z:=[(0xf0,3,[0,1],true)]
theorem s5_Z_ok:∀ p∈s5_Z,SliceProp true R3 s5_T p:=zC (mS s5_B s3_B s3_L 4 (by decide +kernel)) (z0)
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[],[[]],[3,4,7],[0,1,2,5,6])
theorem s5_cfg:DC R3 s5_T s5_E s5_t 1 1 31 3 5 32 0x421 0x7fff [8,16,128] [1,2,4,32,64]:=mkD s5_t s5_B s5_Z_ok rfl (by decide +kernel)
def s5_d_3:=rdLv WT 1024 1 [] 0x11023
theorem s5_l_3:LV s5_T 3 s5_d_3:=mkL [] s5_d_3 2 2 4 0 0x0 s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
theorem s5_L:LowN true R3 s5_T 4:=lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T:=0xef20ef20ef20ef2
def s6_E:=[(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
theorem s6_B:baseOK s6_T R4 s6_E=true:=by decide +kernel
def s6_Z:=[(0x4444,3,[2,3],false),(0x5555,4,[1,2,3],false),(0xf0f,3,[3,0,1],false),(0x3333,3,[0,2,3],false),(0xaaaa,4,[2,3,1],true)]
theorem s6_Z_ok:∀ p∈s6_Z,SliceProp true R4 s6_T p:=zC (mS s6_B s3_B s3_L 2 (by decide +kernel)) (zC (mS s6_B s4_B s4_L 0 (by decide +kernel)) (zC (mS s6_B s0_B s0_L 0 (by decide +kernel)) (zC (mS s6_B s2_B s2_L 0 (by decide +kernel)) (zC (mS s6_B s5_B s5_L 1 (by decide +kernel)) (z0)))))
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[],[[]],[1,4,5,6,7,9,10,11],[0,2,3,8,12,13,14,15])
theorem s6_cfg:DC R4 s6_T s6_E s6_t 5 5 255 8 8 256 0x101010101010101 0xffffffffffffffff [2,16,32,64,128,512,1024,2048] [1,4,8,256,4096,8192,16384,32768]:=mkD s6_t s6_B s6_Z_ok rfl (by decide +kernel)
def s6_d_4:=rdLv WT 1024 3 [] 0x18a2fc14170082294
theorem s6_l_4:LV s6_T 4 s6_d_4:=mkL [] s6_d_4 8 2 6 0 0x190b s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
def s6_x_4:=toC16 s6_d_4
theorem s6_n_4:3=s6_d_4.length:=by decide +kernel
def s6_d_5:=rdLv WT 1024 1 [] 0x11024
theorem s6_l_5:LV s6_T 5 s6_d_5:=mkL s6_x_4 s6_d_5 8 4 30 0 0x7386070a0d2602d s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
theorem s6_L:LowN true R4 s6_T 6:=lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T:=0x8e8e8e8e8e8e8e8e
def s7_E:=[(0,0,1),(1,0,2),(2,1,5)]
theorem s7_B:baseOK s7_T R3 s7_E=true:=by decide +kernel
def s7_Z:List SliceD:=[]
theorem s7_Z_ok:∀ p∈s7_Z,SliceProp true R3 s7_T p:=z0
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[],[[]],[1,2,3,7],[0,4,5,6])
theorem s7_cfg:DC R3 s7_T s7_E s7_t 0 0 15 4 4 16 0x1111 0xffff [2,4,8,128] [1,16,32,64]:=mkD s7_t s7_B s7_Z_ok rfl (by decide +kernel)
def s7_d_3:=rdLv WT 1024 1 [] 0x11023
theorem s7_l_3:LV s7_T 3 s7_d_3:=mkL [] s7_d_3 2 2 0 0 0x0 s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
theorem s7_L:LowN true R3 s7_T 4:=lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T:=0x88e088e088e088e0
def s8_E:=[(0,4,5),(1,4,6),(2,1,5),(3,3,11)]
theorem s8_B:baseOK s8_T R4 s8_E=true:=by decide +kernel
def s8_Z:=[(0xf0f0,4,[0,1,3],false),(0xcccc,3,[0,2,3],false),(0xaaaa,3,[1,2,3],false)]
theorem s8_Z_ok:∀ p∈s8_Z,SliceProp true R4 s8_T p:=zC (mS s8_B s7_B s7_L 4 (by decide +kernel)) (zC (mS s8_B s0_B s0_L 2 (by decide +kernel)) (zC (mS s8_B s0_B s0_L 1 (by decide +kernel)) (z0)))
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[],[[]],[5,6,7,11,15],[0,1,2,3,4,8,9,10,12,13,14])
theorem s8_cfg:DC R4 s8_T s8_E s8_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff [32,64,128,2048,32768] [1,2,4,8,16,256,512,1024,4096,8192,16384]:=mkD s8_t s8_B s8_Z_ok rfl (by decide +kernel)
def s8_d_2:=rdLv WT 1024 2 [] 0x83ef2240e2713
theorem s8_l_2:LV s8_T 2 s8_d_2:=mkL [] s8_d_2 4 2 0 0 0x0 s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2:=toC16 s8_d_2
theorem s8_n_2:2=s8_d_2.length:=by decide +kernel
def s8_d_3:=rdLv WT 1024 8 [] 0x4e24264021f79c1cb893005acb10e20a62021039a12b89301023f34
theorem s8_l_3:LV s8_T 3 s8_d_3:=mkL s8_x_2 s8_d_3 4 2 4 0 0xfb81f7 s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
def s8_x_3:=toC16 s8_d_3
theorem s8_n_3:8=s8_d_3.length:=by decide +kernel
def s8_d_4:=rdLv WT 1024 6 [] 0xe236211e9c8f8147c4a3e011022d5
theorem s8_l_4:LV s8_T 4 s8_d_4:=mkL s8_x_3 s8_d_4 4 8 19 0 0x1f13e47ccf8bb86ee5dcbb9d s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4:=toC16 s8_d_4
theorem s8_n_4:6=s8_d_4.length:=by decide +kernel
def s8_d_5:=rdLv WT 1024 1 [] 0x11024
theorem s8_l_5:LV s8_T 5 s8_d_5:=mkL s8_x_4 s8_d_5 4 8 26 0 0x3827d704e5c286d7 s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
theorem s8_L:LowN true R4 s8_T 6:=lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T:=0x2828282828282828
def s9_E:=[(0,2,3),(1,1,3),(2,1,5)]
theorem s9_B:baseOK s9_T R3 s9_E=true:=by decide +kernel
def s9_Z:=[(0xaa,3,[1,2],false)]
theorem s9_Z_ok:∀ p∈s9_Z,SliceProp true R3 s9_T p:=zC (mS s9_B s3_B s3_L 1 (by decide +kernel)) (z0)
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[],[[]],[3,5],[0,1,2,4,6,7])
theorem s9_cfg:DC R3 s9_T s9_E s9_t 1 1 63 2 6 64 65 0xfff [8,32] [1,2,4,16,64,128]:=mkD s9_t s9_B s9_Z_ok rfl (by decide +kernel)
def s9_d_3:=rdLv WT 1024 1 [] 0x11023
theorem s9_l_3:LV s9_T 3 s9_d_3:=mkL [] s9_d_3 2 2 4 0 0x0 s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
theorem s9_L:LowN true R3 s9_T 4:=lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T:=0x6e6e6e6e6e6e6e6e
def s10_E:=[(0,0,1),(1,0,2),(2,3,7)]
theorem s10_B:baseOK s10_T R3 s10_E=true:=by decide +kernel
def s10_Z:=[(0xf0,3,[0,1],false)]
theorem s10_Z_ok:∀ p∈s10_Z,SliceProp true R3 s10_T p:=zC (mS s10_B s3_B s3_L 4 (by decide +kernel)) (z0)
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,5,6],[0,4,7])
theorem s10_cfg:DC R3 s10_T s10_E s10_t 1 1 7 5 3 8 0x1249 0x7fff [2,4,8,32,64] [1,16,128]:=mkD s10_t s10_B s10_Z_ok rfl (by decide +kernel)
def s10_d_3:=rdLv WT 1024 1 [] 0x11023
theorem s10_l_3:LV s10_T 3 s10_d_3:=mkL [] s10_d_3 2 2 4 0 0x0 s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
theorem s10_L:LowN true R3 s10_T 4:=lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T:=0x2ee02ee02ee02ee0
def s11_E:=[(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem s11_B:baseOK s11_T R4 s11_E=true:=by decide +kernel
def s11_Z:=[(0x4444,3,[2,3],false),(0xff00,3,[0,1,2],false),(0x5555,4,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
theorem s11_Z_ok:∀ p∈s11_Z,SliceProp true R4 s11_T p:=zC (mS s11_B s3_B s3_L 2 (by decide +kernel)) (zC (mS s11_B s2_B s2_L 8 (by decide +kernel)) (zC (mS s11_B s9_B s9_L 0 (by decide +kernel)) (zC (mS s11_B s2_B s2_L 4 (by decide +kernel)) (z0))))
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[],[[]],[5,6,7,9,10,11,13],[0,1,2,3,4,8,12,14,15])
theorem s11_cfg:DC R4 s11_T s11_E s11_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff [32,64,128,512,1024,2048,8192] [1,2,4,8,16,256,4096,16384,32768]:=mkD s11_t s11_B s11_Z_ok rfl (by decide +kernel)
def s11_d_4:=rdLv WT 1024 1 [] 0x241025
theorem s11_l_4:LV s11_T 4 s11_d_4:=mkL [] s11_d_4 4 2 1 0 0xd s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
def s11_x_4:=toC16 s11_d_4
theorem s11_n_4:1=s11_d_4.length:=by decide +kernel
def s11_d_5:=rdLv WT 1024 1 [] 0x11024
theorem s11_l_5:LV s11_T 5 s11_d_5:=mkL s11_x_4 s11_d_5 4 2 26 0 0x2dae0000083 s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
theorem s11_L:LowN true R4 s11_T 6:=lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T:=0x3e3e3e3e3e3e3e3e
def s12_E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s12_B:baseOK s12_T R3 s12_E=true:=by decide +kernel
def s12_Z:=[(85,3,[1,2],false)]
theorem s12_Z_ok:∀ p∈s12_Z,SliceProp true R3 s12_T p:=zC (mS s12_B s3_B s3_L 0 (by decide +kernel)) (z0)
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[],[[]],[1,2,3,4,5],[0,6,7])
theorem s12_cfg:DC R3 s12_T s12_E s12_t 1 1 7 5 3 8 0x1249 0x7fff [2,4,8,16,32] [1,64,128]:=mkD s12_t s12_B s12_Z_ok rfl (by decide +kernel)
def s12_d_3:=rdLv WT 1024 1 [] 0x11023
theorem s12_l_3:LV s12_T 3 s12_d_3:=mkL [] s12_d_3 2 2 4 0 0x0 s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
theorem s12_L:LowN true R3 s12_T 4:=lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T:=0x6a6a6a6a6a6a6a6a
def s13_E:=[(0,0,1),(1,4,6),(2,2,6)]
theorem s13_B:baseOK s13_T R3 s13_E=true:=by decide +kernel
def s13_Z:=[(0xf0,3,[0,1],false)]
theorem s13_Z_ok:∀ p∈s13_Z,SliceProp true R3 s13_T p:=zC (mS s13_B s3_B s3_L 4 (by decide +kernel)) (z0)
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[],[[]],[1,3,5,6],[0,2,4,7])
theorem s13_cfg:DC R3 s13_T s13_E s13_t 1 1 15 4 4 16 0x1111 0xffff [2,8,32,64] [1,4,16,128]:=mkD s13_t s13_B s13_Z_ok rfl (by decide +kernel)
def s13_d_3:=rdLv WT 1024 1 [] 0x11023
theorem s13_l_3:LV s13_T 3 s13_d_3:=mkL [] s13_d_3 2 2 5 0 0x0 s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
theorem s13_L:LowN true R3 s13_T 4:=lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T:=0x2cc82cc82cc82cc8
def s14_E:=[(0,2,3),(1,1,3),(2,2,6),(3,2,10)]
theorem s14_B:baseOK s14_T R4 s14_E=true:=by decide +kernel
def s14_Z:=[(0x4444,3,[2,3],false),(0xaa00,3,[1,2],false),(0xf0f0,4,[0,1,3],false),(0xa0a0,3,[1,3],false)]
theorem s14_Z_ok:∀ p∈s14_Z,SliceProp true R4 s14_T p:=zC (mS s14_B s3_B s3_L 2 (by decide +kernel)) (zC (mS s14_B s3_B s3_L 9 (by decide +kernel)) (zC (mS s14_B s4_B s4_L 4 (by decide +kernel)) (zC (mS s14_B s3_B s3_L 5 (by decide +kernel)) (z0))))
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[],[[]],[3,6,7,10,11,13],[0,1,2,4,5,8,9,12,14,15])
theorem s14_cfg:DC R4 s14_T s14_E s14_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [8,64,128,1024,2048,8192] [1,2,4,16,32,256,512,4096,16384,32768]:=mkD s14_t s14_B s14_Z_ok rfl (by decide +kernel)
def s14_d_2:=rdLv WT 1024 1 [] 0x1024b3f73
theorem s14_l_2:LV s14_T 2 s14_d_2:=mkL [] s14_d_2 4 2 0 0 0x0 s14_cfg (LevelN_nil true s14_T 1) rfl rfl (by decide +kernel)
def s14_x_2:=toC16 s14_d_2
theorem s14_n_2:1=s14_d_2.length:=by decide +kernel
def s14_d_3:=rdLv WT 1024 30 [] 0x1c9c458e467fe584967f654e3e82a24b792a821c6cd304d8de4c5c5d04a39e496234c13f72c821c4cc8041387a060c0d7cd04e165402383995cc1064020a9bca04079c5acc8887033810b59480d7de4e10dfe582f97934011becc8a2e0832013f5e502103f2640437b9c10c9c9402dd794
theorem s14_l_3:LV s14_T 3 s14_d_3:=mkL s14_x_2 s14_d_3 4 2 6 0 0x681f7 s14_cfg s14_l_2 s14_n_2 rfl (by decide +kernel)
def s14_x_3:=toC16 s14_d_3
theorem s14_n_3:30=s14_d_3.length:=by decide +kernel
def s14_d_4:=rdLv WT 1024 106 [] 0x1092cfed10ffc7492c5c6c63ec1820ca021b1bca070473c466010fdcd9830418c73c55c478820d7cf06de3e206bc9cb146f0114c0ebe5a67275b1ec06eeae82b3c8bc73c903942628dc03b81c93902d680671010dbcc703926dca055ce4722793c628ec102d388de0724d16b1f2018dee47a01571533940e49c2d63e1e740ab9e0dac7c0557939388de022591d4cb3ce4074f2e40848e024f25c0e49a016b2933108f4a3c8726574b1ba07cf23700e79588477039b1b1c46f01f108ec8724b8589c4f936732927a0a66d762c8082ae6528b858cdf23e20ec55c5acac81d89e4b46be3b03a3973e45e516415735205acad613c9e1c4764816b146f0b157e47c6ce2f28b1e9055ff4e50b15be47d0281573c1ebc9540a365381659388e86538195959cfc76e7682e16bc95545c45ae6e3a05132a40c9c9c47332b4374ace5e3e0110272b5
theorem s14_l_4:LV s14_T 4 s14_d_4:=mkL s14_x_3 s14_d_4 4 32 208 0 0x4f81c8fb809f33e37caf81c0df770be7723e7701f770be5ce77c92156865a4cf847c07c27cb72be27c5c85f2407ce8df2ee03e59739212d500b0c8345161be0ef84f84457c07c37dc0f9f417ce713e2e585f2407c91beaee03e3eb862694b2207c2fea8b6b862722d s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4:=toC16 s14_d_4
theorem s14_n_4:106=s14_d_4.length:=by decide +kernel
def s14_d_5:=rdLv WT 1024 93 [] 0x36f1172938f3b78ea03d36b11720b8f3b58f00424b33c113a06c65e0dde46f1cf1f455c7e5d1fa08265e628ef00d2e80b4cad021259278f48725c81e361740b1172918f2038f00c52f388dc1f81c9783b16b1f900c6fb91f4e455c47c1d391532d0f0f39c970e23bc154b642cf2b406e211ece4a4ae51e3d058b9d9c5c1e6f622e20b1e210f963146e23895c2f80fc423d9cd8bc1dfc8fc6ce2f945d8ba1dd855c47c1db7e9687a06c5c23b19585c95a5665e353771f0050c9c1e03732751f169498ed0113e846eea7a5a2cb1d80cacb8b5c6c9924c3d6362de334045eb11f16f8b864e3e01102dd5
theorem s14_l_5:LV s14_T 5 s14_d_5:=mkL s14_x_4 s14_d_5 4 128 1871 0 0x16fe5f14afca9df803274820000014081040012409b17c368fc89f94efc0020bf50fc248fc53bf00100280000020b00004f9220cd206409701c0e03e17c6f95f0006b85f2f9fa9f4efd0fe1f80fcdbf1efc43f250c894efd0bf22aee7d9bf742fc832a4e1944fdafb27e44febba17eeb9fb1f570b6a8620bd516689f0dc748695f9d7247c2f93bf0677052bf14efc0012e23e7d8bf28043380f8007cfa97e44fca77e0103e742a47e0d3bf1020000041004004000010004001004000680000148f86c7f40fa1f277e21a9061cf8722e4837afb07e77227c257c8191a52df2e0f8d3be42f92194efd2f977d3e71f9129dfa37e44912e07d1bf4bee7f49c97cbd3ee9df96aba47e03e87cb46fdd63f70cefa9f271700000772417777116a81000082c0e25a1716e288627f5c4b3bc7c86e42f96fe1f13b8e5f1b3e0003ae20c2f8df11650938ef862e51be5c76ef9dc352c2fa0fb40324ebba6fab9f164e9217c86307dae7c41810b01001a0082000005000c800008d0000040600000511d7c5e85f22e44192bed3e5d6f98f8ea960c4f8df3b933e15be4d20b2b4fbefe81d9f237c914fe1f38df2a4ef92f8979be46f90da87c964bbbb91f6be5a48865a5c0fb1fa3f97c32751fd77752c32e07c87e2f9ccfbbbb939392eeefa77d4f91cb800003b923bbb8888b500001a007122cbb5c1416900505800800800000800200020081a0280bd221416010080d5160082d041000000a00c10010001004020280d0c820810020d752ca82fe8df0caf9c20b13be4e92c808221fd25935c5c189f200890b4296eed70020822c0100000040040100800010401004104402d752c546fe95f0cef9d45a228b23a810608396b80b8313e0096e0bb5c00 s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_x_5:=toC16 s14_d_5
theorem s14_n_5:93=s14_d_5.length:=by decide +kernel
def s14_d_6:=rdLv WT 1024 24 [] 0x18a3e7117e08ee03e0d1f108bdf47a723e551f148dcd47b61f588f8145f423e251f787d0a37751f487ce1f1e8ef83e011022d5
theorem s14_l_6:LV s14_T 6 s14_d_6:=mkL s14_x_5 s14_d_6 4 128 1322 0 0x200e0fb76f8277e0001637c0e1217511c8248032f968fc1a67e000071c2a1c0e010802f90ca81c0820000088e40843ea7db47eafb37ec5f834afd23f3bbab9d7ee44b04322c4b8970d7e08fdc7d0000006f8e10c00041c48161f546fc0000e10c3800d3a860738110101700e0001dc5dc4d0e7db7c577386fc7dc122449022ee2eed139704300001c3a08f800107272e190059040ae1d01c543a1857d077004020203807000b9cbb9ce2062ee7d777082492c830117717712810209005868a3e50b0861c840040040100868ee0b860000a0002ca81c08200805867c01001020880408880140004161aa180107c0091c8a6801801160430007711c8240008000886a81c030d00013e0080022c103008b21090002080201010002222d280b17000e07003934384300501c0fa0e072c001020b400a162e00e070007268708600 s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_x_6:=toC16 s14_d_6
theorem s14_n_6:24=s14_d_6.length:=by decide +kernel
def s14_d_7:=rdLv WT 1024 1 [] 0x11024
theorem s14_l_7:LV s14_T 7 s14_d_7:=mkL s14_x_6 s14_d_7 4 32 24 0 0x777777777777777777777777 s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
theorem s14_L:LowN true R4 s14_T 8:=lowSearch s14_B s14_l_7 (by decide +kernel)

def s15_T:=0x3dd83dd83dd83dd8
def s15_E:=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s15_B:baseOK s15_T R4 s15_E=true:=by decide +kernel
def s15_Z:=[(0xaa00,3,[1,2],false),(0x4444,3,[2,3],false),(0xa0a0,3,[1,3],false),(0x3333,4,[2,3,0],false),(0xf0f0,4,[1,3,0],true),(0xf0f,3,[1,3,0],false),(0xff,3,[1,2,0],false)]
theorem s15_Z_ok:∀ p∈s15_Z,SliceProp true R4 s15_T p:=zC (mS s15_B s3_B s3_L 9 (by decide +kernel)) (zC (mS s15_B s3_B s3_L 2 (by decide +kernel)) (zC (mS s15_B s3_B s3_L 5 (by decide +kernel)) (zC (mS s15_B s7_B s7_L 0 (by decide +kernel)) (zC (mS s15_B s5_B s5_L 4 (by decide +kernel)) (zC (mS s15_B s0_B s0_L 0 (by decide +kernel)) (zC (mS s15_B s0_B s0_L 0 (by decide +kernel)) (z0)))))))
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[],[[]],[3,4,6,7,8,10,11,12,13],[0,1,2,5,9,14,15])
theorem s15_cfg:DC R4 s15_T s15_E s15_t 7 7 127 9 7 128 0x102040810204081 0x7fffffffffffffff [8,16,64,128,256,1024,2048,4096,8192] [1,2,4,32,512,16384,32768]:=mkD s15_t s15_B s15_Z_ok rfl (by decide +kernel)
def s15_d_3:=rdLv WT 1024 2 [] 0x1dce04b828795d4
theorem s15_l_3:LV s15_T 3 s15_d_3:=mkL [] s15_d_3 8 2 1 0 0x0 s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3:=toC16 s15_d_3
theorem s15_n_3:2=s15_d_3.length:=by decide +kernel
def s15_d_4:=rdLv WT 1024 11 [] 0x3ff173c8dc73c45d83022ae8dde46e39e3765651b41705ac7bf27a55028b91025
theorem s15_l_4:LV s15_T 4 s15_d_4:=mkL s15_x_3 s15_d_4 8 2 21 0 0x2042f920bedb870 s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4:=toC16 s15_d_4
theorem s15_n_4:11=s15_d_4.length:=by decide +kernel
def s15_d_5:=rdLv WT 1024 41 [] 0x427c1139e46f1cf808f8361ec04ba761d1bb8170b4c7649e3b40b1f085acb854c7479c7459e3728f1b9bd8f85f25dfa3a4812a0b92b4accbd0545b63a0377250780dcc9d47d04c6663a526394105b391dd844da11bba9e968b2c766563b40b4bc64e3e01102dd5
theorem s15_l_5:LV s15_T 5 s15_d_5:=mkL s15_x_4 s15_d_5 8 16 929 0 0x48265274b05d2038101f0be4009f00aed913e37f5cb37a37c32b600000349c8194fa8c36c8030ba98000020005400f4b614ee8db69296000d010058002001a0b1b605f2c97459124ba4b180003400040160536d252c0004264ea80b064ae84c92d400206d3609f0b2520b25d2436c00006800200b00100004000100010810040000401011006802008022c284c0041800d026080d10640800800008002000d00401004582e9619d31a94db3e939624b4051cb081b496a4cb34406459d106744180b422d7418a43d1636926d804234286dc656c00841062a4bd31a94db3eac60d24db00a1b63632b600d s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5:=toC16 s15_d_5
theorem s15_n_5:41=s15_d_5.length:=by decide +kernel
def s15_d_6:=rdLv WT 1024 24 [] 0x18a3e7117e08ee03e0d1f108bdf47a723e551f148dcd47b61f588f8145f423e251f787d0a37751f487ce1f1e8ef83e011022d5
theorem s15_l_6:LV s15_T 6 s15_d_6:=mkL s15_x_5 s15_d_6 8 64 1262 0 0x504c4b180000303e4c52c243a42129802926d80001c4b0e80010800f94ce812c0820000088e413092c6499d6cbeb96d910c14c831772eee5d6d67cf5f231a800000458e14c001a04005800071530580014c0e044041a0000092c6d1407470a616009529be039d39656929b60a600000e15096001a082d32003227a0e150903a152c6a8704c58040400001a4a6d82da2638542c2093a193273e039d3952da04082000081853096420020090044680770ae98068020000ce740e4b02080203021f00401000008880340004060a600003a259345013006832a6000ee23904800100011039d03a96099400011f00410000019084800104000080011112b4018b8381c1c0e00722870a601a002800c002041280340cae4110580003914385300d s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_x_6:=toC16 s15_d_6
theorem s15_n_6:24=s15_d_6.length:=by decide +kernel
def s15_d_7:=rdLv WT 1024 1 [] 0x11024
theorem s15_l_7:LV s15_T 7 s15_d_7:=mkL s15_x_6 s15_d_7 8 32 24 0 0x777777777777777777777777 s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
theorem s15_L:LowN true R4 s15_T 8:=lowSearch s15_B s15_l_7 (by decide +kernel)

def s16_T:=0xef2f2c00ef2f2c0
def s16_E:=[(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17)]
theorem s16_B:baseOK s16_T R5 s16_E=true:=by decide +kernel
def s16_Z:=[(0x44004400,3,[2,4],false),(0x10101010,3,[3,4],false),(0x44440000,3,[2,3],false),(0xf0f0f0f,6,[3,4,0,1],false),(0xff00ff,4,[2,4,0,1],false),(0xf000f00,3,[4,0,1],false),(0x33333333,6,[0,2,3,4],false),(0xff00ff00,6,[0,1,2,4],false),(0x88008800,3,[2,4],false),(0xffff0000,6,[0,1,2,3],false),(0xffff,4,[2,3,0,1],false),(0xf0f0000,3,[3,0,1],false),(0x33330000,3,[0,2,3],false),(0x55555555,8,[1,2,3,4],false),(0xaa00aa,3,[2,4,1],false),(0xaaaaaaaa,8,[1,2,3,4],false),(0x88880000,3,[2,3],false),(0x33003300,3,[0,2,4],false),(0x22222222,4,[3,4,2],false),(0xaaaa,3,[2,3,1],false)]
theorem s16_Z_ok:∀ p∈s16_Z,SliceProp true R5 s16_T p:=zC (mS s16_B s3_B s3_L 10 (by decide +kernel)) (zC (mS s16_B s3_B s3_L 4 (by decide +kernel)) (zC (mS s16_B s3_B s3_L 18 (by decide +kernel)) (zC (mS s16_B s8_B s8_L 0 (by decide +kernel)) (zC (mS s16_B s1_B s1_L 0 (by decide +kernel)) (zC (mS s16_B s0_B s0_L 8 (by decide +kernel)) (zC (mS s16_B s11_B s11_L 0 (by decide +kernel)) (zC (mS s16_B s6_B s6_L 8 (by decide +kernel)) (zC (mS s16_B s3_B s3_L 11 (by decide +kernel)) (zC (mS s16_B s6_B s6_L 16 (by decide +kernel)) (zC (mS s16_B s1_B s1_L 0 (by decide +kernel)) (zC (mS s16_B s0_B s0_L 16 (by decide +kernel)) (zC (mS s16_B s2_B s2_L 16 (by decide +kernel)) (zC (mS s16_B s14_B s14_L 0 (by decide +kernel)) (zC (mS s16_B s0_B s0_L 1 (by decide +kernel)) (zC (mS s16_B s15_B s15_L 1 (by decide +kernel)) (zC (mS s16_B s3_B s3_L 19 (by decide +kernel)) (zC (mS s16_B s2_B s2_L 8 (by decide +kernel)) (zC (mS s16_B s10_B s10_L 1 (by decide +kernel)) (zC (mS s16_B s0_B s0_L 1 (by decide +kernel)) (z0))))))))))))))))))))
def s16_C:=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(6,[(0,2,3)]),(12,[]),(3,[(0,0,1)]),(13,[]),(14,[]),(15,[]),(16,[]),(7,[(2,1,2)]),(17,[]),(18,[]),(13,[(0,2,3)]),(13,[(2,0,2),(2,3,4)]),(13,[(2,0,3),(2,2,4)]),(9,[(2,1,2)]),(13,[(3,1,2),(2,3,4)]),(13,[(3,1,3),(2,2,4)]),(13,[(1,2,3)]),(7,[(3,2,3)]),(15,[(0,2,3)]),(13,[(1,0,1)]),(13,[(1,1,2),(0,3,4)]),(13,[(1,1,3),(0,2,4)]),(13,[(1,0,3)]),(13,[(1,1,2)]),(13,[(1,0,2)]),(13,[(1,1,3)]),(9,[(1,2,3)]),(13,[(0,1,2)]),(13,[(0,1,3)]),(13,[(2,0,1),(2,3,4)]),(13,[(2,0,1),(2,2,4)]),(13,[(3,1,3)]),(13,[(3,0,2)]),(13,[(3,0,3)]),(13,[(3,1,2)]),(9,[(3,2,3)]),(13,[(0,1,2),(1,0,4)]),(13,[(0,1,2),(2,3,4)]),(13,[(0,2,3),(1,2,3)]),(13,[(0,1,3),(1,0,4)]),(13,[(2,2,3)]),(13,[(3,2,3)]),(13,[(2,0,1),(1,0,3)]),(13,[(2,0,1),(1,0,2)]),(13,[(0,2,3),(1,1,4)]),(13,[(3,2,3),(1,0,4)]),(13,[(2,2,3),(1,0,4)]),(19,[]),(13,[(0,1,3),(2,2,4)]),(13,[(2,0,1)]),(13,[(0,0,2)]),(13,[(2,0,2)]),(13,[(0,0,3)]),(13,[(2,0,3)]),(13,[(2,0,2),(1,3,4)]),(13,[(2,0,3),(1,2,4)]),(13,[(0,2,3),(1,2,3),(3,4,5)]),(15,[(1,0,1)]),(15,[(0,2,3),(2,1,4)]),(13,[(0,2,3),(1,1,4),(1,2,3)]),(7,[(1,2,3)]),(3,[(0,1,3)]),(3,[(0,0,3)]),(15,[(0,1,2)]),(15,[(0,1,3)]),(13,[(0,2,3),(3,1,4)]),(13,[(3,1,3),(0,2,3)]),(13,[(3,1,2),(0,2,3)]),(3,[(2,0,3)]),(15,[(3,1,2)]),(15,[(3,1,3)]),(3,[(2,1,3)]),(13,[(0,2,3),(2,0,4)]),(13,[(0,2,3),(0,0,4)]),(15,[(0,1,3),(1,0,4)]),(15,[(0,1,2),(1,0,4)]),(13,[(2,0,1),(0,2,3)]),(13,[(2,0,1),(0,2,3),(3,4,5)]),(13,[(2,0,1),(0,2,3),(1,4,5)]),(15,[(3,0,3)]),(15,[(1,1,3)]),(15,[(2,2,3)]),(15,[(1,0,3)]),(13,[(2,1,3)]),(15,[(3,0,2)]),(15,[(1,0,2)]),(13,[(3,0,1)]),(15,[(3,2,3)]),(15,[(1,2,3)]),(15,[(1,1,2)]),(13,[(2,1,2)]),(15,[(3,1,3),(2,2,4)]),(15,[(1,1,3),(0,2,4)]),(13,[(1,1,3),(3,0,4)]),(15,[(0,2,3),(1,2,3)]),(13,[(2,1,3),(2,2,4)]),(15,[(3,1,2),(2,3,4)]),(13,[(2,1,2),(2,3,4)]),(15,[(1,1,2),(0,3,4)]),(13,[(1,1,2),(3,0,4)]),(15,[(2,0,3),(2,2,4)]),(13,[(0,2,3),(0,1,4)]),(15,[(2,0,2),(2,3,4)]),(15,[(0,2,3),(1,2,3),(3,4,5)]),(15,[(0,2,3),(1,0,4)]),(13,[(0,2,3),(2,1,4)]),(3,[(2,1,3),(2,0,4)]),(13,[(0,1,3),(3,2,3)]),(13,[(0,1,3),(0,2,3)]),(13,[(0,1,2),(2,2,3)]),(13,[(0,1,2),(0,2,3)]),(3,[(2,0,3),(2,1,4)]),(13,[(0,2,3),(3,1,4),(1,2,3)]),(13,[(0,2,3),(0,1,4),(1,2,3)]),(15,[(3,0,1)]),(15,[(0,0,2)]),(15,[(2,0,2)]),(15,[(0,0,3)]),(15,[(2,0,3)]),(15,[(2,1,2)]),(15,[(2,0,1)]),(15,[(2,1,3)]),(15,[(2,0,3),(1,2,4)]),(15,[(0,2,3),(2,0,4)]),(15,[(0,2,3),(1,1,4)]),(15,[(2,0,1),(1,0,3)]),(15,[(1,0,2),(3,1,4)]),(15,[(2,0,1),(1,0,2)]),(15,[(2,0,2),(1,3,4)]),(15,[(2,0,1),(2,3,4)]),(15,[(2,0,1),(2,2,4)]),(15,[(1,0,3),(3,1,4)]),(15,[(0,1,2),(2,3,4)]),(15,[(2,1,2),(2,3,4)]),(13,[(3,1,2),(2,2,3)]),(15,[(0,1,3),(2,2,4)]),(15,[(2,1,3),(2,2,4)]),(13,[(3,1,3),(3,2,3)]),(15,[(0,2,3),(1,1,4),(1,2,3)]),(13,[(0,2,3),(3,1,4),(1,2,3),(3,5,6)]),(15,[(2,0,1),(0,2,3)]),(15,[(0,2,3),(1,0,4),(2,1,4)]),(15,[(0,2,3),(2,0,4),(2,1,4)]),(15,[(0,2,3),(2,0,4),(1,2,3)]),(13,[(0,1,3),(2,2,4),(3,2,3)]),(13,[(0,2,3),(0,1,4),(1,1,4)]),(13,[(0,2,3),(2,1,4),(3,1,4)]),(15,[(0,2,3),(2,1,4),(1,2,3)]),(13,[(0,2,3),(2,1,4),(1,2,3)]),(13,[(3,1,3),(2,2,4),(3,2,3)]),(13,[(2,0,1),(2,2,4),(2,3,5)]),(13,[(2,0,1),(0,2,3),(2,2,4)]),(13,[(2,0,1),(2,3,4),(2,2,5)]),(13,[(2,0,1),(0,2,3),(2,3,4)]),(15,[(2,0,1),(0,2,3),(1,4,5)]),(13,[(0,1,2),(0,2,3),(2,3,4)]),(13,[(0,1,2),(2,3,4),(2,2,3)]),(13,[(3,1,2),(2,3,4),(1,0,5)]),(13,[(3,1,2),(0,2,3),(2,3,4)]),(13,[(3,1,2),(2,3,4),(2,2,3)]),(13,[(0,1,3),(0,2,3),(2,2,4)]),(13,[(3,1,3),(2,2,4),(1,0,5)]),(13,[(3,1,3),(0,2,3),(2,2,4)]),(15,[(0,2,3),(1,0,4),(1,1,4)]),(15,[(0,2,3),(2,0,4),(2,1,4),(1,2,3)]),(13,[(0,2,3),(0,1,4),(1,1,4),(3,5,6)]),(13,[(0,2,3),(0,1,4),(1,2,3),(3,5,6)]),(13,[(0,2,3),(1,2,3),(3,4,5),(2,0,6)])]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[],[[]],[6,7,9,12,13,14,15,17,20,21,22,23,25,26,27],[0,1,2,3,4,5,8,10,11,16,18,19,24,28,29,30,31])
theorem s16_cfg:DC R5 s16_T s16_E s16_t 180 180 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff [64,128,512,4096,8192,16384,32768,131072,1048576,2097152,4194304,8388608,33554432,67108864,134217728] [1,2,4,8,16,32,256,1024,2048,65536,262144,524288,16777216,268435456,536870912,1073741824,2147483648]:=mkD s16_t s16_B s16_Z_ok rfl (by decide +kernel)
def s16_d_4:=rdLv WT 1024 14 [] 0xc7878d3520dcc9714cf34968364147330a9c391d4be649c02038333295cc958cfa706667831f3bf8f5dec7c8777271bfb08219b5
theorem s16_l_4:LV s16_T 4 s16_d_4:=mkL [] s16_d_4 256 2 2 0 0x19e s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
def s16_x_4:=toC16 s16_d_4
theorem s16_n_4:14=s16_d_4.length:=by decide +kernel
def s16_d_5:=rdLv WT 1024 51 [] 0x1edc7e7b31bdebc7e7ab1ede9c7e8d7a32f066c7bcaef3e3e468fa337324f468fc2e63365e5331d98414719b4305e6173020e0d442aa865a2234ba3379a4d41b6139323b8a3e694e2ac219c70f325991e6cbc3014fe650cc7972685494e64cb7934178c0427314558831ccb25c672b14bcbc216f93a023df327310b7c8f011731473980f1e4db14acbc221195afa3df32731108ca71737d147398cf165e14c695d4ec4f1541f2e911a5eb0cd9694dc4f1537f611026
theorem s16_l_5:LV s16_T 5 s16_d_5:=mkL s16_x_4 s16_d_5 256 16 219 0 0x1736c9bfb973b3fe487324a6f0994997fecf4d7303e6ce6a6f02fa66ecbfb3c51b378e627d4de0f2be99dfb1fecf2986c3799e2439856c0de01f13e04731b0fee27ce59ee03e737299f9a6200895cc9ab301f703e5ffcb80f9c0f8eff38e642fb81f151bc36448e5cc2fb82f81b2cbc84440f926ce7 s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
def s16_x_5:=toC16 s16_d_5
theorem s16_n_5:51=s16_d_5.length:=by decide +kernel
def s16_d_6:=rdLv WT 1024 153 [] 0x8d1f0cd8bc3de3f0ab08669803df32818b98f62ac218e2e628e83c950c7b6427974991be2e637e59cc084b378558476647b8a3a0bd1bfcd2ca70e3f98a7e5787bc7f4c8df1731f665900a3a1a2ac23c8992bd6494cb28185c67b088dec19f08e42ef3cccec6f1730269d82237b103a676088ee8763d99886e75606f60af8432eb21e7c237985ce076606f6205ecdcc0eef23d9873cba4c8bf173417cccd2665de3f98474cbe83f1dc107656b06f1118f702696f025f28ec38f2de0dc8599c7a696d0663d820bcae82b1ee09c7e711ec75e0559a08cae2df17c3de3fa646f8b98fb0160a39b703e3bc0d90b680bf96d02e3e94474cb700fb95c991be2e682f981b9a754098ef01e3b8bac7f18345eceb60ee9a2fb147bc07ccb3b0b9cb780b21665cf02da01c77340193cffe3dbfd8fc3a3d92da692e07f72b908c6f0f78fe991be2e63edf5828e75bf98fc47ef2d93503cb37eb1f4722f65baa78d77e7620fa257292e90fc65d19b94974fbe3b980a76670ab1063877596149da1dcc83e83780404799f585285606f614b93c07db2b8446f614795cfae3bbe98fc1bd0a965d80c35cd4a98e2c8ea8e2b81f3d073321991d0bcd4997cb1f50f8e5d5866cba3014dccd15658c70ee637f61f981bd88564e81f0cbc111bd9f256bdf8fc6011027bb6
theorem s16_l_6:LV s16_T 6 s16_d_6:=mkL s16_x_5 s16_d_6 256 64 3341 0 0x10fa9f28be530cfd437e022113f9cff81ddddc1c880f8df2be77cc7c0027e0166001af8000a3bfc5b26e3bfc897cfecf71dfe126fe99bc532cd4e298729f8be1ba0ff3ffc126fed93378929336d41f87d3f3f3dfd9ed8448fa68f02e6c4dfc2536dc9bf92a6f26fe0251ffcb7f209c8876cef827d33794d41b2535cd31f7fb3c9dc40fa3ed3e139dfecf1c1e6c4c96499b7e91e00279204180511e580b9bdff76feb995bea4b227a1c4f8df7020de0e6337fc5c6f0149bc4fb64c233579affa5cdb179627dd7fa37f249f4b9b3db4c4fb8ff67ae6185a106399df527be94b7d39a85fdcdb0d352c4f33dc9b9733fc889e399d527ea3d49f5fff49e5cd9e417c888e532b61be4a6120acd32bbaff46fee731c84c2f925cd33a9644f5ce6142fa1fe77fc982f3a0783a98654f432e83c5ed285f5dfd9e0aed6ff0c401b10c683c98807b4bff83cdce7f3bfe1481b26580f2ffe47d67f67a619532c3296060d8a783db065a586b78a79b7bc8d8325e81e6de191e00279204180a07864e9600730a6eaffb3c5b2684ca6c8a43a9b6d29baafecf0576a7f94184136941e490426d1dfe985f51fd9e1446c12c4c77f91f4ffd9e98a0f212c4a817837a899696acc1bc4e5e2f28992f499cd48f0013c9020c024d49d2c0173079b5cc1e91ff419cc427839a93c1ea477fa6a6f03ca9b62800d000665b02907a010bcba6f00398576fe449840180e624a63aa99bc533ab983c913090e85cc98a0f2dea67541e0d3000880d29082d06a078020200680a333494b68a00bc1aa2f03573178053068bc1a89300adfa2f527a1783214c1a1a606adbd3006945e0c9a04315bc527a17834c0250d0d30356de983494b00d54c0d5cd31a0c2f8df0a78e63d8141dfe27dc5edbb93cb9937f0bedbbb97ff278e6a9ea90658004410041040001a506340b30020bc73290658003a45e141e79fd9e25d00d400680035cd31a0d30bd734c9bfe94b3c184a124f101011a0035cc8bc00c44ba0d4d86bb4f0030f069a83cbffb6a6f265078bc0deffa618004981cca4c3a0cea80781c3c441e5b11320f0d4f1cd5322fd4c32ad254c00880d06420b45260004011a01661b668a000d8d56c0d5cc80420101b00b3208406c1aad81ab99000d3653a05459861b1a281b061aad81ab9b60d252c0355b0d5cdb06942f8df0378c3c6b0c051dfe27cedbb93cb9937f0bedbb8eff727973010000680206c019296006ba5b03095a01e64060db494b000880d06998ff3bfe224010068015983c68086116b98304d8480e654c183c00020308b5cc182178b980c3c0192a600005f24104030ba6f506c403987152f0de0b62e638de0a4de07d313628cc1845ae60c93c08cd41e83c4f3222486492c95d05aff4dfc4f270ce8cbd4a78339913c2e632f0c51bc387906484f50de18783078de5a062283c8a6833a00f5a5fe77fc4f07976fe9d27f678dfa513250c8eab3034bc398a64de5a2881a640cd29d04d68ffb3c4f26f7fc1f45fceffa9e4c8e90648eab303c4c925a93a9ae82cff6789e430073002969601198431cc8cf0080000000200080000000d002414193a5824c02b34c3980800000000101000000000d21b54c190008d814178064a9806505e0017ca8300d8eacbc804f91b006000cc9038e208b9b052d81f4c20d82b36c22254324895d23c9cd48f13c9c3505e0c283c9616c22c1b48f13c8a0f21d283d3d11320ce94178de99cc9b1062992c4d84595a4789e40d3207a50992e9287a50a9ed9cd48f13db132248e966 s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
def s16_x_6:=toC16 s16_d_6
theorem s16_n_6:153=s16_d_6.length:=by decide +kernel
def s16_d_7:=rdLv WT 1024 135 [] 0x19d8f64ae3bf08f666e3f43f8fc600cd99c544f0f78fe64c95e1dc5cc7d8a38fe1bf1fcccd2bc3bac8fd612997c111dec2232ec3f1778df87b2232ee1dc772271ed12c778731f867c7b088ef62697c81d32f21d8ec3d4371f981decc52dc3f1758bf86fc52f87bc7b4471bcbcc7b86b1be19c7e8631ed81dec817c817b2f3c8ec3d30e797981bc1fb07f1118f74d1fd8a3de0c25e92f8fa85f612dc3f1c7b097c711ee08209dc2f00eb95d0cc671db1dcd524b80b09e17f17d8a3ec0605e84477b07ba68fe711ef0512f861c77004978223785f60fe2231ee9a3fb147bc034bb1f31f86fc7d1698696e1f8b9c34be0e8f7326909bc1f312d93d0bc5785b1bc60c053b0771118fb7d4d2f903c7d6077b07f0e8f74d1ef0392f910c77b91dcc552ee15c7b2cf1f8223fb02fc5477b104f808defa525a94b8ee51e39d86a5f21f8ef0a63f2a98ee6f682d9045f011f8846f7d352e4223fb02fc5477b2c5f2158fc601102f96
theorem s16_l_7:LV s16_T 7 s16_d_7:=mkL s16_x_6 s16_d_7 256 256 9971 0 0x2b10c235fcd0a583cf890000000000000d00810400c003a29600c00a1f80002b300073fc051db4065854237fc480383f0000000000006800208018007452c0c00133f0000566000ebf80a2b218120000000034a590309642000d2bbc0abda005f240820c0000b7e002b30000c00258740177815784e00be27c8f95f7085beabe237ea12feb0008832fe6afe51c90780be9a3ca7a07a9bf19bf4d07f4094dfecf727e0f65f12c4e3fa64f14cb35272361781e3a64794cb697ea4fd25f993f2be97defcdf08dfc8f75fe8dfeb065328638fe8f264a4fc7aa3c3dff347a8861af523f89bf9c7f503d834f8037bf000000000000d507593937f48fe4354c91fc4789bf81e094f485f4d1ed0fd45f92a4f487e62fcaf9efe801271fe23f8e0f360925ba68f6d7e0f65f1d4c8f03d41f8c1f8efb9f1c93dd350cf2479c7a6a3dfd31c7fb3c86083b9048fa6005cc427e1989f975328f3802722833ebb3bf2507a3bf20ce9809e26fc153f9187fe4f67ab278617b4c9e4062a3ce4f278f52787bfe64f004002807a04b0201800227e000002cc09d3f8109092080c1427837147bbbb90030044fa6217e00398ba7f09c8a0cfa98835275d3040c5479c4f4c157fb3c4f38f4d47bfa79abb03c92d832657f9dff3607c77f9140f074f107ab301e0c59341e591d0d0f681e2a58a84111d81fa41e593a07f6121e8129dfceff885f4c1ead41e4a6597559653d064f107966ae3bfc5d30445ed4cb17869a8bcb4cd5178d2d57c2f2990eff06aa62aed001100037fccffc417869065800002421786a8bc034b0603c45e0006a97f17800b7a37fc178001a4010400c0400440000001a00015b01a6ad80eb4c00000b016c5307ad83d4c16034cd879a60f36c182c35ff4a7f0010400c01402c0c004080020b055e177800a00001d8a3c53123da5a602448883068000022087f9a3f800820c1400000d0d3fc0006005068000410641e13e251b3b078611f6e9e4904b6b9b63bff3bfe0f6c190e22cdb546bf9b16a474343cdbb236181e77a496e74217d307ab507929e94bac0f2996181fd874306f92791f2a7b03cc3c323ce3c1ea3dfc1e3c7f3bfee4b6e9800b8be2ffe96fc9b4c160f3f936982c149ff1e7f1afed869ab7a98005eb65356f5356ca79b6a9bbdee00b24926de416200023691c061400160033fe56fe502c000600a00016003002002c002af0bbc1416067fc8adfc148559329325fd9e07cbff9030989bc532cca1164d4cb23aacda4c432c4309ab285593d299653d2ca9d64ae8129ffd9e17c1e9bb0c129960f4a6594f449e29966a5cbffb6e0f34b24a92c89106da1b6d2c0f22ffe288fcdeab62ae0d000011035fcd9fc499004000002226f4320004001b00d51fed80346bf8409b006860f23bfd3000000000046bf88dff00000d004100301001010000006800050000ac0000588bc41e5d179741e14160f2573078b30282c36ff48ff1004100300500b030010200082c15785de00280005628f107891ed2c1e2b1224444450d0000044107f377f1004100c140000686ffe00030010680016b099427c5e40c2616b08fa66f0d3505e434d61e98f3fd9ea1164fa459368637fc98b0c8eab3135650995e925ba7a585f07a6ec304a7a0cbec4a65854eb3aa0df24f23e54d64ce6a479c7a6a3dfd31ebfb3cb85ee400590bc1e86fc3bfcadf820082c1487f18ff0b1bfe2f20f517e83c017a2f20f517e83d45e41f98bd41e797b802c9249b7905880008da4701850005800c3f95ff940b000180280005800c00800b000abc2ef05058187f22bff000000b30000001000000c09dc1e01c00001660009005580004180a20c1e54ffe83c300b183c000b98188f8ab1753055854790f8020f2109a095f0eff0cb242001972e838da0031469674060f20cd7283c01ac60f018781ae60f0123e6c8b243e45a06b183c00184110102680a0f0649000417240e8a4183da22f0b1a9ff01213307447c558a5a160ba9ff0001cb8b83800010c24074258000059800008000c002414cc0c01205a021abb407184870386853de00000000000d0410403280068182964e80fbc404206945e0c84e8884315bc047c9080d159b41243721a50240bc03431781ab6f178d291f4f55a810bd0c7178093ff125ff6a80ecfae23090c3401cf387fd2230600000762e755d36974f69699120674864844a0d0000073ce1ff488ca03b15802307bf68010ffa1bfe9119476d0196150e218000000000055fa0dde00068300000ec1d0258000000000166000d60720c00eeee00003cfc0000598051d90c004f8000000a3ff80d29640c3908000002026896490840023920a34bff832400080e744a97a270bc0a5805ed04245e58c5e0024266091483c0020a41e5b06482b3018a93fc4e8832b49020042283293ff41e00d741e04815034c1407a98920f00c3c38f0d47bf881e48635ca0f020802492121108401a06b6f078128fe0d33f81110080682b3d283c1909068220862b788ab48307b450bc34349fed14ca0858d0d27f801ab6f49fe049ffeaa5ff6a8003d2a60000002878000c2e8964d000000002a1c040d000000000abc0dde01a00030002b3000000100000502774c03800002878001af6006aec0080218209532a1ff530830b1a60005cc23e1abb0c2ea61634c2a3c87c0041108081001ea65d000c505c902419a4a98b606b1a87f012121e047c5d87432d0b035750fe000ca64213448f8bff8a59268057064e96310014696742a7a2b834da02c69809159a608df0bc22c8cf916858d30010703971700c290e84b000000002878000000c000000acc0030258ba0000840030009053300c048168086ae2187342c6007d003525e0000000000d001800a001a018a593a032f280840211f24040d0343da0cd9493a22151662282e48218403601aad81ab9b6091f07ebb2218217aa3b60251fc499fda1827d715808d43401af397fd22328000158b9d0dc1ed2cded2c1e2b2e865d0c44ad221a868000035e72ffa446501d8ac011839fb40085fd19ff488ca2b10c39a14b0150000000000abf4aef00034a0002b03a04b22b000000000050f000ab04a3801dddc00024f80000a1e0002241a2592100084b9d0328d1dfe5200008405f3a24964e6c019602084b61ac64009b035cdb018ac1c540000000a2bf800e40c259080000d04194c00806125317301943c0a1a57f13a0c169204102414194affa980ba98021949800c2e9125300e61c788f7f144440201a01a1fa034ca49068220a8b3110c692a6066c3552bfb41e243042c6aa57f0035734afe04a3fe8699fda1a674570698810404921090884200d159a6049ff8a5ff005d060f0000000166026800964d000000218700408134000000002af15de01a0048283274b0051e017300c1753075c127871e50f7f008034031400000000003400018080684311100000000001a00050314f14bc0b673283c19efa9e01361199278a58921c04d11e9e0920d5ef0de0ca2f0e1e29f1bc03229942f0a1e19bc5278658921c04d11cde02205f0c93a2496a25e0302b76f0745cc71bc04ae80c04d8466272283274b223fef50c57e5e09e5dd751e13c163fcc7f12be0f27bb0c9e0f43e993d5a929f4c1dc9e53d509f8f52787bfe64f56872f003fbf494b017e945e00036fe89ffaa4bde08c75411e97de00f2f1a0dbd252c1b0001bff45ffd58c1e929788f5411ea9706e0f69cde41ea6f1be0f13a183c9d53fe036960f47af78011b7de0c1a000029fe8dffa4460dc9574de9e530e9ee9824a87f13a530ad2d3047a97811b65e50680000abfa3bfe911848100601dc11be9a93a589e20430eb8014780e3c47bf85cc00410650000068006381ac868000800a80be4807a549ffa0480000960000055e195de0143c0000600140001a00e185ec302680009010c3a8d0695fc81d02400004b000002af0bbc02cc0a0010000000068018ea0680006000052c003000a58060a3000002cc00020000000d0470c1068008000c00096004018096051800002b303046ca0f0653e2008d82b36c49e296209a23b601120d41786a67c2f00c953082f00d0f1786293c32da0ca688e2f001104f8649d124b7074445cd8095d0180addbc1d1360acdb09c8a0c9d2c4192ba23d46f83c9eec32783ccfa64f56a487d30772794f5427939a91e27e78f27a8f7f27e6a5c1b83c0059224490d049b7860bd0c4634e2f20f5178df078b1044168320fcc5e0dc9574c005924925069398282f488caed94c36dd302c41105a5336c s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
def s16_x_7:=toC16 s16_d_7
theorem s16_n_7:135=s16_d_7.length:=by decide +kernel
def s16_d_8:=rdLv WT 1024 24 [] 0x88fd817c547760fc4463f0e8be623da68fd8a3f388df823dc07e611f9045f011f5447e0d1f8846f7d1f4e47e551f8a477351f4c0222c26
theorem s16_l_8:LV s16_T 8 s16_d_8:=mkL s16_x_7 s16_d_8 256 256 1950 0 0x20317ddedf159ec9f3f377e56059fa82bf001106bfcc7fca3dfc56a43d65ac6ace63557ab577ab52400fdf56b4fd51f9d86b103f0abf0c11f8008834fe5dfe2ac31efe243f65871bb398c357bb0dde042013fd8e2b52c3b0715ac6018051fa81bf77d600000881cfe64fe511c810b7ddd5fdbead65ffdf73bb96ea6fd49f909ff67afcd9f9abf123fac7df97bf73bbc6e32fc4df873f027e00002231e07bfb8e4b76449d2d45fbb1a3f11bf0d0011057fca5fda16ee4d6f07cbb241afce632af24bbcabf43b001015bf0c79f82c0987860b0bffd0bfc1f638b0eb018c38b0caf0b0cef0161d607012bfe0ec49d2dc7663012186800008825fe5cfe0dc5c4ec04aff8e1ac230fbb3c7e66fca9f913f1d7e0398ce708028fe0092af2ef2c0499fc51fcf5b93a496ac8ba3e407e4c9fab0d001105dfca3fc5dc9eddf42d5920b7e731957925de55fa083580aaf8edf85059398282c337f41ff1716bd8ac0c61c5a95e16a77856bd870ac5a93a592efe0ac592bae2b31850d000011047fccbfca72e0256387b0977f1097defe1febe62fd58e3f01cc67384013ff00495797796024bfe27fe5c77706ee5731bb58c302563001105bfcb7fd48c3724d6ebe4b86bf2ee597655e4977957a8027d7ec0046097ed0020ff417fd22307d8ee461bd6461961c230caf230cef0461d607039c76a58172b92dfe0ee30c0893f210fd63000011045fcbdfc717219cfaf186771890c34b7f8e8f6b47a58708c300207f40ffd2046198d5e192ef465c8eee2ee570198d59225630011059fcc1fc70caf61b9464b85bf2ee595655e4977957a827d71592bb5808c0efda003ffe80ffa40772357ec2b8d4b0e11a95e46a77856bd8703d68d5c1bb8ad4b0203259fc15917be74fac6000022093f987f872e73e8b846a5603a3ded1e967f8d4b0e11a800fbf9fffe9023531abd4977a310d5c016030a6305e818282c317f3f7f1716bd8716b5817a3ffcb52bc2d4ef09dddc9249d2c381e3d2c8c97a003dfe84fe203a3dec3a3dad1e8fff8c8bd2bc8f4ef23d219dd49ece1b926b3ae832f4a5a3d39c19ce20b58f4b8f4001040440fff22ff2bbbb802c08f40c6717bd8717b58246589249b7905888c4bd25abf49778bd s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
def s16_x_8:=toC16 s16_d_8
theorem s16_n_8:24=s16_d_8.length:=by decide +kernel
def s16_d_9:=rdLv WT 1024 1 [] 0x6011025
theorem s16_l_9:LV s16_T 9 s16_d_9:=mkL s16_x_8 s16_d_9 256 32 44 0 0x77777777777777777777777700110af0ef s16_cfg s16_l_8 s16_n_8 rfl (by decide +kernel)
theorem s16_L:LowN true R5 s16_T 10:=lowSearch s16_B s16_l_9 (by decide +kernel)

def s17_T:=0xaea0aea0aea0aea
def s17_E:=[(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s17_B:baseOK s17_T R4 s17_E=true:=by decide +kernel
def s17_Z:List SliceD:=[]
theorem s17_Z_ok:∀ p∈s17_Z,SliceProp true R4 s17_T p:=z0
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
theorem s17_cfg:DC R4 s17_T s17_E s17_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff [2,8,32,64,128,512,2048] [1,4,16,256,1024,4096,8192,16384,32768]:=mkD s17_t s17_B s17_Z_ok rfl (by decide +kernel)
def s17_d_3:=rdLv WT 1024 1 [] 0x11024
theorem s17_l_3:LV s17_T 3 s17_d_3:=mkL [] s17_d_3 2 2 0 0 0x0 s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
theorem s17_L:LowN true R4 s17_T 4:=lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T:=0xac80ac80ac80ac8
def s18_E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s18_B:baseOK s18_T R4 s18_E=true:=by decide +kernel
def s18_Z:=[(0xaaaa,3,[1,3,2],false),(0xcccc,3,[0,2,3],false)]
theorem s18_Z_ok:∀ p∈s18_Z,SliceProp true R4 s18_T p:=zC (mS s18_B s2_B s2_L 1 (by decide +kernel)) (zC (mS s18_B s2_B s2_L 2 (by decide +kernel)) (z0))
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[],[[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
theorem s18_cfg:DC R4 s18_T s18_E s18_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff [8,64,128,512,2048] [1,2,4,16,32,256,1024,4096,8192,16384,32768]:=mkD s18_t s18_B s18_Z_ok rfl (by decide +kernel)
def s18_d_3:=rdLv WT 1024 2 [] 0x110960088854
theorem s18_l_3:LV s18_T 3 s18_d_3:=mkL [] s18_d_3 2 2 0 0 0x0 s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3:=toC16 s18_d_3
theorem s18_n_3:2=s18_d_3.length:=by decide +kernel
def s18_d_4:=rdLv WT 1024 1 [] 0x11024
theorem s18_l_4:LV s18_T 4 s18_d_4:=mkL s18_x_3 s18_d_4 2 2 4 0 0xfae s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
theorem s18_L:LowN true R4 s18_T 5:=lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T:=0xaac0aac0aac0aac0
def s19_E:=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s19_B:baseOK s19_T R4 s19_E=true:=by decide +kernel
def s19_Z:=[(0xf0f0,3,[0,1,3],false)]
theorem s19_Z_ok:∀ p∈s19_Z,SliceProp true R4 s19_T p:=zC (mS s19_B s0_B s0_L 4 (by decide +kernel)) (z0)
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[],[[]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
theorem s19_cfg:DC R4 s19_T s19_E s19_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [64,128,512,2048,8192,32768] [1,2,4,8,16,32,256,1024,4096,16384]:=mkD s19_t s19_B s19_Z_ok rfl (by decide +kernel)
def s19_d_3:=rdLv WT 1024 1 [] 0x11024
theorem s19_l_3:LV s19_T 3 s19_d_3:=mkL [] s19_d_3 2 2 1 0 0x0 s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
theorem s19_L:LowN true R4 s19_T 4:=lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T:=0x2ac82ac82ac82ac8
def s20_E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s20_B:baseOK s20_T R4 s20_E=true:=by decide +kernel
def s20_Z:=[(0xaaaa,4,[1,3,2],false),(0xf0f0,4,[0,1,3],false),(0xa0a0,3,[1,3],false),(0xcccc,3,[0,2,3],false)]
theorem s20_Z_ok:∀ p∈s20_Z,SliceProp true R4 s20_T p:=zC (mS s20_B s10_B s10_L 1 (by decide +kernel)) (zC (mS s20_B s4_B s4_L 4 (by decide +kernel)) (zC (mS s20_B s3_B s3_L 5 (by decide +kernel)) (zC (mS s20_B s2_B s2_L 2 (by decide +kernel)) (z0))))
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[],[[]],[3,6,7,9,11,13],[0,1,2,4,5,8,10,12,14,15])
theorem s20_cfg:DC R4 s20_T s20_E s20_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [8,64,128,512,2048,8192] [1,2,4,16,32,256,1024,4096,16384,32768]:=mkD s20_t s20_B s20_Z_ok rfl (by decide +kernel)
def s20_d_3:=rdLv WT 1024 2 [] 0x110950116fd4
theorem s20_l_3:LV s20_T 3 s20_d_3:=mkL [] s20_d_3 4 2 0 0 0x0 s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3:=toC16 s20_d_3
theorem s20_n_3:2=s20_d_3.length:=by decide +kernel
def s20_d_4:=rdLv WT 1024 3 [] 0x847a4392d022c24
theorem s20_l_4:LV s20_T 4 s20_d_4:=mkL s20_x_3 s20_d_4 4 2 9 0 0x1f72c1c3 s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4:=toC16 s20_d_4
theorem s20_n_4:3=s20_d_4.length:=by decide +kernel
def s20_d_5:=rdLv WT 1024 1 [] 0x11024
theorem s20_l_5:LV s20_T 5 s20_d_5:=mkL s20_x_4 s20_d_5 4 4 26 0 0x9cb707d000 s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
theorem s20_L:LowN true R4 s20_T 6:=lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T:=0x2ee42ee42ee42ee4
def s21_E:=[(0,2,3),(1,0,2),(2,1,5),(3,1,9)]
theorem s21_B:baseOK s21_T R4 s21_E=true:=by decide +kernel
def s21_Z:=[(0x8888,3,[2,3],false),(0xf0f,3,[3,1,0],false),(0xff00,3,[0,1,2],false),(0xff,3,[2,1,0],false),(0xf0f0,3,[0,1,3],false)]
theorem s21_Z_ok:∀ p∈s21_Z,SliceProp true R4 s21_T p:=zC (mS s21_B s3_B s3_L 3 (by decide +kernel)) (zC (mS s21_B s0_B s0_L 0 (by decide +kernel)) (zC (mS s21_B s2_B s2_L 8 (by decide +kernel)) (zC (mS s21_B s0_B s0_L 0 (by decide +kernel)) (zC (mS s21_B s2_B s2_L 4 (by decide +kernel)) (z0)))))
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[],[[]],[2,5,6,7,9,10,11,13],[0,1,3,4,8,12,14,15])
theorem s21_cfg:DC R4 s21_T s21_E s21_t 5 5 255 8 8 256 0x101010101010101 0xffffffffffffffff [4,32,64,128,512,1024,2048,8192] [1,2,8,16,256,4096,16384,32768]:=mkD s21_t s21_B s21_Z_ok rfl (by decide +kernel)
def s21_d_3:=rdLv WT 1024 6 [] 0x87f669055726c143c98a2788b081c54cb0042f7fd4
theorem s21_l_3:LV s21_T 3 s21_d_3:=mkL [] s21_d_3 8 2 0 0 0x0 s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3:=toC16 s21_d_3
theorem s21_n_3:6=s21_d_3.length:=by decide +kernel
def s21_d_4:=rdLv WT 1024 21 [] 0x1b78f949c7a6d63e4171e9258f80455733c18119e47c05d2e629093704e446c41532c14b893706c23a07e952080535010395084ae26682214e485ee5402052c55
theorem s21_l_4:LV s21_T 4 s21_d_4:=mkL s21_x_3 s21_d_4 8 8 24 0 0x3a81f20bfa1bbb9207ce85f25c86e s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4:=toC16 s21_d_4
theorem s21_n_4:21=s21_d_4.length:=by decide +kernel
def s21_d_5:=rdLv WT 1024 12 [] 0x3147ce22fc11dc07c423d391f148f6c3e051f128fa147c0220525
theorem s21_l_5:LV s21_T 5 s21_d_5:=mkL s21_x_4 s21_d_5 8 32 266 0 0x3d12f969d1f683712e52c853e4f7c30b89729a2c13e1ea8e195f4d0f90d5c9c3259a751df2d4f93aeb91061493d21825b90c2927a0c139605d30e94832c4413b4a58321209f40970418524f5c860472c218524f42834dc0e94832c729811c934a583201d s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_x_5:=toC16 s21_d_5
theorem s21_n_5:12=s21_d_5.length:=by decide +kernel
def s21_d_6:=rdLv WT 1024 1 [] 0x11024
theorem s21_l_6:LV s21_T 6 s21_d_6:=mkL s21_x_5 s21_d_6 8 16 24 0 0x777739ce739ce70 s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
theorem s21_L:LowN true R4 s21_T 7:=lowSearch s21_B s21_l_6 (by decide +kernel)

def s22_T:=0x8a808a808a808a8
def s22_E:=[(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem s22_B:baseOK s22_T R4 s22_E=true:=by decide +kernel
def s22_Z:List SliceD:=[]
theorem s22_Z_ok:∀ p∈s22_Z,SliceProp true R4 s22_T p:=z0
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
theorem s22_cfg:DC R4 s22_T s22_E s22_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff [8,32,128,2048] [1,2,4,16,64,256,512,1024,4096,8192,16384,32768]:=mkD s22_t s22_B s22_Z_ok rfl (by decide +kernel)
def s22_d_3:=rdLv WT 1024 1 [] 0x11024
theorem s22_l_3:LV s22_T 3 s22_d_3:=mkL [] s22_d_3 2 2 0 0 0x0 s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
theorem s22_L:LowN true R4 s22_T 4:=lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T:=0xaeafa400aeafa40
def s23_E:=[(0,6,7),(1,4,6),(2,2,6),(3,1,9),(4,1,17)]
theorem s23_B:baseOK s23_T R5 s23_E=true:=by decide +kernel
def s23_Z:=[(0x80808080,3,[3,4],false),(0xf000f0,3,[4,1,0],false),(0x20202020,3,[3,4],false),(0xcc00cc00,3,[0,2,4],false),(0x55555555,4,[2,1,3,4],false),(0x33003300,3,[0,2,4],false),(0x50505050,3,[1,3,4],false),(0xffff,4,[3,2,1,0],false),(0xffff0000,4,[0,1,2,3],false),(0xf0f0f0f0,6,[1,0,3,4],false),(0xcccc0000,3,[0,2,3],false),(0xcccc,3,[3,2,0],false),(0x33333333,6,[0,3,2,4],false),(0xcc00cc,3,[4,2,0],false),(0xcccccccc,7,[0,2,3,4],false)]
theorem s23_Z_ok:∀ p∈s23_Z,SliceProp true R5 s23_T p:=zC (mS s23_B s3_B s3_L 7 (by decide +kernel)) (zC (mS s23_B s0_B s0_L 4 (by decide +kernel)) (zC (mS s23_B s3_B s3_L 5 (by decide +kernel)) (zC (mS s23_B s2_B s2_L 10 (by decide +kernel)) (zC (mS s23_B s22_B s22_L 0 (by decide +kernel)) (zC (mS s23_B s2_B s2_L 8 (by decide +kernel)) (zC (mS s23_B s2_B s2_L 4 (by decide +kernel)) (zC (mS s23_B s1_B s1_L 0 (by decide +kernel)) (zC (mS s23_B s17_B s17_L 16 (by decide +kernel)) (zC (mS s23_B s6_B s6_L 4 (by decide +kernel)) (zC (mS s23_B s2_B s2_L 18 (by decide +kernel)) (zC (mS s23_B s0_B s0_L 2 (by decide +kernel)) (zC (mS s23_B s20_B s20_L 0 (by decide +kernel)) (zC (mS s23_B s0_B s0_L 2 (by decide +kernel)) (zC (mS s23_B s21_B s21_L 2 (by decide +kernel)) (z0)))))))))))))))
def s23_C:=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(9,[(1,2,3)]),(11,[]),(12,[]),(9,[(3,2,3)]),(12,[(0,1,2)]),(12,[(0,1,3)]),(13,[]),(12,[(2,1,3)]),(9,[(2,1,2)]),(14,[]),(14,[(2,2,3)]),(14,[(2,0,2)]),(14,[(0,0,2)]),(14,[(1,2,3)]),(14,[(0,0,3)]),(14,[(2,0,3)]),(14,[(0,2,3)]),(14,[(2,0,3),(2,1,4)]),(14,[(2,0,2),(2,1,4)]),(14,[(0,1,2),(2,0,4)]),(14,[(0,1,2)]),(14,[(0,0,3),(2,2,3)]),(14,[(2,0,3),(0,2,3)]),(14,[(2,1,2)]),(14,[(3,2,3)]),(14,[(0,1,3)]),(14,[(2,1,3)]),(12,[(0,1,2),(2,0,4)]),(12,[(0,1,2),(2,1,3)]),(14,[(0,1,2),(1,2,3)]),(14,[(2,2,3),(2,0,4)]),(14,[(0,2,3),(2,0,4)]),(14,[(0,2,3),(2,0,4),(2,1,5)]),(14,[(2,0,2),(0,2,3)]),(14,[(0,1,3),(1,2,3)]),(14,[(2,1,3),(3,2,3)]),(14,[(0,1,3),(2,0,4)]),(14,[(1,2,3),(0,1,4)]),(14,[(3,2,3),(2,1,4)]),(14,[(2,0,2),(2,1,4),(2,0,5)]),(14,[(0,2,3),(2,1,4)]),(14,[(0,2,3),(1,2,3)]),(14,[(1,2,3),(0,0,4)]),(14,[(2,1,2),(2,2,3)]),(14,[(2,2,3),(2,1,4)]),(14,[(3,2,3),(2,0,4)]),(14,[(0,0,2),(3,2,3)]),(14,[(0,2,3),(1,2,3),(0,0,5)])]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[],[[]],[6,9,11,12,13,14,15,17,19,21,22,23,25,27],[0,1,2,3,4,5,7,8,10,16,18,20,24,26,28,29,30,31])
theorem s23_cfg:DC R5 s23_T s23_E s23_t 59 59 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff [64,512,2048,4096,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,134217728] [1,2,4,8,16,32,128,256,1024,65536,262144,1048576,16777216,67108864,268435456,536870912,1073741824,2147483648]:=mkD s23_t s23_B s23_Z_ok rfl (by decide +kernel)
def s23_d_2:=rdLv WT 1024 1 [] 0x5f70383
theorem s23_l_2:LV s23_T 2 s23_d_2:=mkL [] s23_d_2 64 2 0 0 0x0 s23_cfg (LevelN_nil true s23_T 1) rfl rfl (by decide +kernel)
def s23_x_2:=toC16 s23_d_2
theorem s23_n_2:1=s23_d_2.length:=by decide +kernel
def s23_d_3:=rdLv WT 1024 13 [] 0x2b388b0d05d393402fbb08ca18a1880bee04e158c14985de10270abe3c055b2a2271155294d960220ca8d4a222b4
theorem s23_l_3:LV s23_T 3 s23_d_3:=mkL s23_x_2 s23_d_3 64 2 4 0 0x1f03ee s23_cfg s23_l_2 s23_n_2 rfl (by decide +kernel)
def s23_x_3:=toC16 s23_d_3
theorem s23_n_3:13=s23_d_3.length:=by decide +kernel
def s23_d_4:=rdLv WT 1024 104 [] 0xe5c59a8815214c15af2ba9024694c072e2348a917485203f782b1051a6a15812c8bec590469ae9a8560561bbb0bd9e07ee04b245672c94fc0968048cf39605e2b025612b197010815d4813056681c998885f683343143198beec248606ec212cc0840d140426440e9a064632cb2af68b6553463934bcd023634095098d04e3024515d090b22e105323720f2272204a1020a4c85847817701205204382ac6188b8ba425d5b025802bb92c68e163a17f88958117e5c74695985fe558bb1bc5b8f811665c2ff7129c578f411565a817f95a29c7608a32ac48fd959913e5634c97044749644e22d18053678226889aa258ae672c0ed83e89b1f44b8be24c7b11e22e0e8974b55ac788263e56f1ba2980a6c1169747b12ad65c1d1da688b40a55d391798f85ec7a28e22e4076602e9d2258431829687115b2164c0913944b0863052a29ca24845672a5252c9222cb4db325a300828875
theorem s23_l_4:LV s23_T 4 s23_d_4:=mkL s23_x_3 s23_d_4 64 16 88 0 0x17c5aa07cb1bef1923e01f1c01f0be07dc42f81f3971c903e16c0fb889f1be49627ce7002566fe2e7fe77166fe7aff807cb7 s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4:=toC16 s23_d_4
theorem s23_n_4:104=s23_d_4.length:=by decide +kernel
def s23_d_5:=rdLv WT 1024 295 [] 0x61fb27504e7836808fe4de6c8a987ecdc0133e0dc617c68dcc267278d1a570184e6670a9264e672e82d099ba3c40c39735854526e7655f1f010ab66c0ac0ad17b17c8bc4f27c088be2a3bc998bf25e82e8113c9915815a2f62f917a0ba4792c6b505ac113d74f41117c03e8ac0ae17b17c8bc6ed07c0fd8fa02732e8470569378f653e3e8099c9715615c6d174222f8a8e96a222f8a909e0268e9a62b02b45ec5f22f11757484b81117c5485e24f712c8445f1521cf9e403f6561047073014f9262ac21db02f151b85ec5f22f11783d12e96c6eec5628b8164223f605f151dd842dc204b463932c8d0c7d44c95b9b42b583f1318de44e3e8074cb971c11e5e602b61825c51e84d98bed07c606f610d0dc1f1915cb5c0dec212f0b08f2681a1b03a3d909a6936492b2d8447760fd24e3dabda0bc423d45b1e9c47b820ba6b154c413a4342d456c6f3109c89ccca11e621326b4244ca12e2b642dc88c59624c63f1a48cb6343416c8ff82cd147ec0be8f63f1a47cbc991bc89c7e00e9978e3823d18c0574304f22a2f92e691b41f181bd88a426d0f8cb1e5b606f6109785848a9830162cccc1b8747b20f4d26c122e5590790ae3410b0e9422e09d1115a3b9f08a4343e244c770487a0f8110e0ea021cf9c61611c60414b8448595c423ee892c799071cc12064f388f70416c423e8bb92c798ff1db03bb07e8fb1ee3dd05e211ec7988b8ba3e0e8ee9a82ed86dd117c5deb4abd117c5dccbd074e88be2ee42d9ab481cd2233c11e64732b9842e4f2378fb1de3f4758fd1ce3b8238d06e0a9084e70b089520646b2e103a4f108f761a72e88aee5b8df1ccd1b64d8134ae711ee082d8847d1a3258f24d41f99e834e2f8d190e6cf21fb1dcd0c77314f95c222f8aa693c21d32dbc8ce5b024534ecc0be2b02b85ec77147116de5d2d8d5b03a960f04b8e1b086e2253279007ecbc11c156686e2f07c5ff82e8a7c45d013392a2a3f330573a64ae1d98cfd87c088be2a3a4b91388ba1f18a6c74f21117c55349e20e996c04d1d3b1c70539798be8c602db02f8ac0ae17b1f917c5f22f1ec51c45e0ee0e5d3d07a657f81f181bd9425c56c85b34895581bd88a4e9158dfa22f8bb90b75a3a8d38be346e2b95bc7745301784476060b61bb07e1d1f489a5e895732d0bc48ec2f052979c47a1bc07ea0fc8a3f4492974223f605f151dd8da5e300828d75
theorem s23_l_5:LV s23_T 5 s23_d_5:=mkL s23_x_4 s23_d_5 64 128 1104 0 0xcf9507d66c77da3f079a6cbebfb658df07d647ebfe8ce932781fd527bd7fdb044684c0f97a23e16fc530c4ef81f21f3801fd577cdfdf2fe463f9bf97bf910fea5f51603e54859cb95ded501f2c3ba7e45aaef3a54742c501f003bee07c06d0fb841febed9ffa5f6c1298cd6d1ed29747f4607c6fb6a7f49e47c956c83c2f9ce0545effa630cdfdd63d59bfa5f0325c2721082d101920e9710df3bec7dcc62e27cd9ca9f8cee237cb0e43e68fb61c2e1c814b063e67ca7c2f81f380be18c3fc83ca0c7c32c0f89f0df751bedb5c33b8729b2be218d5db24437c417c32989c32c6e5c80be197d525832b4881c71c906acc301e5a860f203556485f13e03e065279660fe20c407db3aeb64862967ac226cb57adb0cb5b64cb0c9e58146f83ecfe111663007cad85f03021c9217c2be48a40b6d301f770b6d32c0f9219253572c2fea9c031658c05f0d5f2fe8c826484b09187116a530489241908417c20b481a80f9c12607dc8e9b46b3ff46da89cdfc1922996be40f89f04fce27ccfa5f013f7285f0d822e36c5b9d6f817e01f800fdc59e56fc631f398f8a62d7d18e3a9fcfba7fe78dbebe48b975f3bcf892a7d7e6fe5efe04af27bf825797bf983f9fbe4f10fcd5fc877f1a80f6c867f0ff08fd69fe9a8b8c54cc9f22337c1be67c59e1cb29df33c170f72bf27df2ff1f0cfca30f33ef37dcb978beabe5b80557911cb7777722bd27d67c961f3bb9739cb704af2517c7739c96aaf040e285abc23e47212c2af771161c557967577abf9cb73bad3fce5b8718dce15792c s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5:=toC16 s23_d_5
theorem s23_n_5:295=s23_d_5.length:=by decide +kernel
def s23_d_6:=rdLv WT 1024 223 [] 0xfc3f6225f07e2731f6095b2f8c2f83f11c17668682e91ff05d07e26f1f60957c1bc6112b85704d83f29f1fc2b2a65f03f013396e61bc2f8a98be00893ccc15c8992d999a5d06fd0df34eb0fc07e61127c5457b074b70fc44e3a5787e59f1d2f83f18a6c74f61117c6c13e17c5534be0ee9a3a65787b59b217c9a3a5b077026a339f9817c55c4a72f31fa53c5f4631f912965e389b397482e3d80225f605f0de2b02f83bc05ecbe45f17c3d917c0bb20a396c8712da02793e07701f43bc04ba7b0f46ee083e0447ec0be2a3bb07e1d1ed347d711ee0425d24f1e9cf8f4223f605f151dd842dc2c5528b1ec08f4c0bf151ff2f8a8c6f3ab1f86112f703783f330bd1d1dc1fa68fd711ef0417a423dd845c8ffd0b60fc2b742bc3f1099287b0dc83f488ee4d682cc62e85d2458ee60e2f8447bb29987e03fc0bf15315ec1f81f9874b74d17ce23de082f8847bb089d65452f03ea291595e1f883d14be42c397824772e91685e0445f8ad897ab2e2f9d38fcc0ef60fe1d1ee04d2f5c4770bf0417a423dd845cd88295c1fb4414be48717c3f0bb8297c44832d86e41fab47732f41666207053d03e62172783e46637b03de8585f0445f8a8fe1d1ee04d2f9c477820ae211eec22b68494bc0fa4a34e5f1d18be1f868c94be3031f907e65e08e6cba25052f0223fb02fc5477b085ba68ef0f16ab062f8e18fb28e37ca18fc111fd817e2a3bd922f964c7e93f1fa4ec7e4209978223f605f151dd83f0e8f69a3f388f701fa83ea28fc0a3e92b8af123d3008da25
theorem s23_l_6:LV s23_T 6 s23_d_6:=mkL s23_x_5 s23_d_6 64 512 5667 0 0x1f1be22eb2d22a2e04ff1fe3b1fa3db25432b3f4792a9915fe3feb47eb637c582fa5f180bfe3fa3ac8b2758ea8b46520c8a986c97c5aa62ceb7e447e0f1c8247ebccd361c8111f24bd803f07b6599f1ccd52c900124ea921b69fabdf955f93aa990dfeffc806e6ae7f0f07b606a83c81f07a2ff7f4ff46cc6932cce8a32906454c3332e0ff0f3d3fdab9c1fe1e0fcc354c33ac9b2a559c583403ed952c68662cb311516fe7f87f1d4fc5ed92a1951f8bc954c80ff0fe665b4962f0d80f8df05faff5fe8d98b8c8fdfb62659945a32906454c3855b2c7ceb17988f91645d2feb0f9f83c72c0374fe2096fa6c59df8fc1ed9601a6c2d475606e647afc1f59501cab01b2fd52fc919f8f1fe7ff4a58047541b4a9959b069b0feb05f0cd513f4cf27bedfd5fd1d64693aca5e94f19144191530daf57fadb0ff2d5f59e87fd69b3c9e1ad6df3e48f1cbfbbfb3118ab6e75e94795663f7c1e17a31c3f079cd42cf45ecd1e1aa3cb32590800d53a1924d6abf543f29a86efddf9a3c1ae7a2d5b98408f00b6c96a9b65a3c7598612530367e0148bd00314231abf0314d4abd27c3f214dfa3c68fc9e2f12d7a518d5e85e1aab02f09dad9bddfdbfc51949f8bc66fedfeaf3256006a3f53bf28bfd193f77944b0041915a994abd0bcb0d5a4ac402f00b6c96a9b6585e74af32bd9f83f3ac62fc1e00304980affe0a22f5cfea9801828283f09e13df81ab5a6fd4cfc60ff6feac12c0c61a5442f2ca36c92caac22f0b0ac1201aa74325435a4feb29a85efc9e1367422f02d3285800249d524304eaa652bf173f07d609b3a14781699492f542274b2abcd12c577bfd2c08682d6cf4003240a69b2ccfc5f0beb00e87e48d17ea47e4e7fa0b5fbbc5e025063340bdd1e4d7a2c73bf1784fd1fd1935f8bd4fc9f163fa3fb4b47b5eafe8fe6cb33f17c9af49e8fc84c7e8f15bf27b4a45d64794b250c95369ccfc6f93d6fcdf0bf306946fc54fc1f9810645174c8a34a9668083cdf83c2f255314bf0785e6b6b95f8df07adf9be135806a9d0cea9a0feb25bf1f533aa143f27920459ad9628d5796547073810887c832a34af060ae7225ed2079f3dfd7425eae73a991e9f92f54dc7bfa867073801c8fcbbce4f7f2a633e8aeef0c12494ce8a5e04efc4f7f16b66982eff54c00c15ae37e1ac6253fd284cfdde125f81ab9f400000001800025c2109cfa32f23541c4fc07a0a27c487d4fe85c4b940f7c93e0b70339fa85fa39f903f50f77960172eb7fdde10b09fd2391f33e50fa8e33bf0063e2f7c5c58059afd40fceba27dbc9d33ddeee04f89032845909f007701f0c117a700540196525ea84492c344b299f25b4280c59c1ce042390649292bf4b0573e81c011000000189ceef00034f00008d7e00285f37a478858b1fd0ba3c8a6c9438cadb804f86994fd3afe1eb7db008322b632846c17f4951c8413ed8bc950c165b58cadf1736006a9d0c95d13fefa71f98d759eb7cb976ce7d14006f815e19ffe3ae3e4dbf28c7ed9333f27775d57857c0a497a0c0069e00e00000eeee00e038009be045bf000583f86aaa7e55bfac81e800b592f400ce8029d2cac00032c00161ff77d1ed96b07e77d2fb1f20f88df83e1fe704a22c0c1ff325a8cdd0fadf38b9f2889f916efb7fefad1fc3fd5e61ad6b17f37f59e4f0c0b95cc84e7c04628e37d986a0073f1801a8e7593df81977cd432f68f8316d3e6e77c329ac69be29be92ee048bf1206148bd6be9be0245f839cee1c3048c70ba6cb7d1800c5118614d4cc1934fd4ccb100d53a192a14f4a6a10bf77e6b0ff0d5325b9fd9beef225ae9cc0bb92cea18a80b6c96a26d96b0ffcc35d26c7dcfb65bb37289efcf1b81c1cfe4970c924924954c40fc73f87313df9ce148bd2619cfe0e0806002e6e2e0f47981539c823e1a673fa89b3700c1130a537d73faa6060566e1078189857365ca60450d9911600baccb0002896cc00d281e80002bc3ff370d52fadf73e49f0fbf22f8fc1fd9ab75bef07f2bbd79c3c1e19e0feed9707f390f827b1f2b50f3f2793df2eb25a830ffac35041f046e47c42d71862e56b0c08853dfac0032d6fa5866b750c97a77acef8653535f73e29be92ee1cf862917a073e2400ee3b870c28c0a4de8018a2326187505606a60ebf77a92c020c8ad4cbb5a63beef83f8325ae8942f585dc8e5ba862a02db25a89b65c1fd586ba4db2d59c300148bd26080c2bd624c315cda61944c93c182e663adc1e8c848262b659a9fe9adfb65b40c508bd000029259a000600289f1707f61e0f2363fb3f86166e7f17f59e4f4777c194d4e6e5cbd358cddf5ace5860142f444be445968a0b04f819012829f8c00d5a586ad86ad4c497e06ae583226a8313a86f92f920f92c1a8b68aa781db2580e83889f21f24df56c006040d0404657e40b24e9d40e27b894d41c7e4f179c5f9bf57c9e2230b6d33989e3228862c5130b2574591ddc1c0f73aa261b7e0fac58fb9f83e0f171d616da66b13c64510c58a26396e78dd45925f81c1dfe4970c92992c9574e5ea9869f8eff0e725a925fd79c75851619dfe0e080621152f008c2d9611a67390a23e2ceff513209603a139cb177fa90c582b444195160d4e72392c1916292c01800000513e2f300c014e6589f000c00522f400c01407cbac0044060000001401f35925e80004206000b9bc3c1ee1abd65bb3c9e1af3fc971beed9657f30d4e6fa54fbdf5acfa18129f08812040be2442096f901088e0546f96f804b222047084428df2dfd003240484890ea034e7174c197e4f691672d64a1a652f487c9f98349e61c4a107a2899a54b348e7770703dc96a26187e0fac44f83c693ac020f45131c2029ccd60d041920815739003020a006804a1be5b6e28d4efb5f03e1ee0c4470be67d518a96d90f86b5b1fd58c4f67bb8e57c30e02cc573fb81dddc2430e022c2eff70abc2bd6060a45e8018000a497b9b8573fc64cc2006001345ad9e8019d000539975815dfe4858a030b00056cb4ca5c3c1e194c74a64b54db2dc18a6bacf278602917ae7f54c0c5098600a45eaa606284cb016b6658bbfd4862c09a02d6cc3433a065eba17c31f8be055f8047ed8b6785cada65039b33f37ecf88df87df80a3f01bf8781e6d9e67dc70f92a60e5c61e027c91cefb1f337c951ca60009f92c0bee370f73a6fe5febe4aa60137e127e077002fd9e27bb833e008bf017163e2bee7003b82f82e297ce00020fc017226c2053f2c139c85b0001f92c1dc91dddc4d81dc071febe25780ee0ee11369f02b9b2e48a13f792ee2214c2b9b211359f0ad7f208988b05ce4724509ebc90849ce4089a4f85c7a64e773977073b973e4eeee5c9dce71201f12c70777700038000000 s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_x_6:=toC16 s23_d_6
theorem s23_n_6:223=s23_d_6.length:=by decide +kernel
def s23_d_7:=rdLv WT 1024 21 [] 0x88fd817c547760fc3a3da68fce23dc105e211ed87a1ff1fa82fb28fc8a3f588fc0a37d08fc4a3f787e448bc60104e5
theorem s23_l_7:LV s23_T 7 s23_d_7:=mkL s23_x_6 s23_d_7 64 256 1672 0 0x2be67cefb5f2eef979ffbe6d9fd68f1a37e0917e11ff24b877ed9f1fb2bfad41f8b317e3efc8f157e1afc8ff96db7feefd7cf6be5dc23e99f90c92a432ee4ab9ebf2dddccf983e39ad5faadf944ff4120fc2de0f6c33f87c03f7b7ecd8dfb13f263f337e1e7ed147e18fcb783e1fcf33f9b7fe0f9c92a9d7fa6f382de0f0cbb92ae4cff42fdbf303f1ff396f995f33e77c6a1f963b97bf9b2fe9f17d53f1a17f40fc0011efc39e4970afdb2e80fcb53bbfbf66c2fd3df8b307e3afc2f137e16fce796d8dfac8febbbc7fdebb7b887cd6093954d3fd0473f37fc9e574dee00dff27b611fb3cf4fde5fb23f607f592df993f24bbab91bf0e3f6893f0a7e37fc9ecf773e6e073e1d8235fa5fea18762f0ff32fbf5e7e4a7e2f7e084bf25fe14ef27cefb7f329fec4106ee1445fe6e777ac23e03b29dd4f9de8fd67ec118fd27f50c3b088833bbf767e575fd6497e4b9f8dbf3b0772883fac21f927f2972e5e8762a0fe83cfa2feba1d8eafcb8fca43f2c96bfd041df917f2b972fae58ed8fe845fc53786e5be850f7e5bb9df4033eed4eee77723b7d039f3ffd74157fb578a6f70fff2864e8fcb6fc8efd19fa963fd1a7e760eeeeee50e7fa0cfc7ff8eeee739ceb3e5a7e457e2b7e086f0e9e3806f3837777007ec06f2ea1f647be597e447e2a7e09bc729deb000060035f000007de387000001771772f99dce5c0e0d7f0e707ef924a6082bf1afe05dd01f9dc99f9dde31ecea22fd3379c0d7f507efb3e996bf9c0eaecdc00000001800016f8000277772772f59cb81c3de1c277cb8494c1047e7bc0bbe1f3b91bf3c61441fa66f383dea0dafee9b9f400018000b7c0001c3875e0026f034f004e5ce72e597703863c38925c1207e9925e206fcc78bbb9ddcb0bbbc63d9d43df966f3831ea197afbbe98ee0ee272dce3c0000026f169e0060000043e0005738e738fa070d7871248a5f4dc0409f9af17773bb91391537f4de706bd43dc7ba6eeee0e0700300000000e1c3870069e0a6f01dddc0001800000001c3870e09bc0d3c01dddce739ce739c100e3837ad3cde s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_x_7:=toC16 s23_d_7
theorem s23_n_7:21=s23_d_7.length:=by decide +kernel
def s23_d_8:=rdLv WT 1024 1 [] 0x6011025
theorem s23_l_8:LV s23_T 8 s23_d_8:=mkL s23_x_7 s23_d_8 64 32 46 0 0x1dddce739703829e2e6f77777777776ee29e6f s23_cfg s23_l_7 s23_n_7 rfl (by decide +kernel)
theorem s23_L:LowN true R5 s23_T 9:=lowSearch s23_B s23_l_8 (by decide +kernel)

def s24_T:=0xeefaeefaeefaeefa
def s24_E:=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s24_B:baseOK s24_T R4 s24_E=true:=by decide +kernel
def s24_Z:List SliceD:=[]
theorem s24_Z_ok:∀ p∈s24_Z,SliceProp true R4 s24_T p:=z0
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
theorem s24_cfg:DC R4 s24_T s24_E s24_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff [2,8,16,32,64,128,512,1024,2048,8192,16384,32768] [1,4,256,4096]:=mkD s24_t s24_B s24_Z_ok rfl (by decide +kernel)
def s24_d_3:=rdLv WT 1024 1 [] 0x11024
theorem s24_l_3:LV s24_T 3 s24_d_3:=mkL [] s24_d_3 2 2 0 0 0x0 s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
theorem s24_L:LowN true R4 s24_T 4:=lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T:=0xeee2eee2eee2eee2
def s25_E:=[(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem s25_B:baseOK s25_T R4 s25_E=true:=by decide +kernel
def s25_Z:=[(0xff,3,[2,0,1],false)]
theorem s25_Z_ok:∀ p∈s25_Z,SliceProp true R4 s25_T p:=zC (mS s25_B s0_B s0_L 0 (by decide +kernel)) (z0)
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
theorem s25_cfg:DC R4 s25_T s25_E s25_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff [2,32,64,128,512,1024,2048,8192,16384,32768] [1,4,8,16,256,4096]:=mkD s25_t s25_B s25_Z_ok rfl (by decide +kernel)
def s25_d_3:=rdLv WT 1024 1 [] 0x11024
theorem s25_l_3:LV s25_T 3 s25_d_3:=mkL [] s25_d_3 2 2 1 0 0x0 s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
theorem s25_L:LowN true R4 s25_T 4:=lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T:=0xaf80af80af80af8
def s26_E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s26_B:baseOK s26_T R4 s26_E=true:=by decide +kernel
def s26_Z:=[(0x3333,4,[0,2,3],false)]
theorem s26_Z_ok:∀ p∈s26_Z,SliceProp true R4 s26_T p:=zC (mS s26_B s4_B s4_L 0 (by decide +kernel)) (z0)
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[],[[]],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
theorem s26_cfg:DC R4 s26_T s26_E s26_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff [8,16,32,64,128,512,2048] [1,2,4,256,1024,4096,8192,16384,32768]:=mkD s26_t s26_B s26_Z_ok rfl (by decide +kernel)
def s26_d_4:=rdLv WT 1024 1 [] 0x11024
theorem s26_l_4:LV s26_T 4 s26_d_4:=mkL [] s26_d_4 2 2 8 0 0x0 s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
theorem s26_L:LowN true R4 s26_T 5:=lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T:=0x8898889888988898
def s27_E:=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s27_B:baseOK s27_T R4 s27_E=true:=by decide +kernel
def s27_Z:=[(0xff,4,[0,1,2],false)]
theorem s27_Z_ok:∀ p∈s27_Z,SliceProp true R4 s27_T p:=zC (mS s27_B s5_B s5_L 0 (by decide +kernel)) (z0)
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[],[[]],[3,4,7,11,15],[0,1,2,5,6,8,9,10,12,13,14])
theorem s27_cfg:DC R4 s27_T s27_E s27_t 1 1 2047 5 11 2048 0x100200400801 0x7fffffffffffff [8,16,128,2048,32768] [1,2,4,32,64,256,512,1024,4096,8192,16384]:=mkD s27_t s27_B s27_Z_ok rfl (by decide +kernel)
def s27_d_4:=rdLv WT 1024 1 [] 0x11024
theorem s27_l_4:LV s27_T 4 s27_d_4:=mkL [] s27_d_4 2 2 13 0 0x0 s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
theorem s27_L:LowN true R4 s27_T 5:=lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T:=0xeeffe200eeffe2
def s28_E:=[(0,0,1),(1,1,3),(2,2,6),(3,0,8),(4,2,18)]
theorem s28_B:baseOK s28_T R5 s28_E=true:=by decide +kernel
def s28_Z:=[(0xf0f0f0f,6,[0,1,3,4],false)]
theorem s28_Z_ok:∀ p∈s28_Z,SliceProp true R5 s28_T p:=zC (mS s28_B s6_B s6_L 0 (by decide +kernel)) (z0)
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s28_t:Tabs:=(s28_C.map (mkCut true s28_Z),[],[[]],[1,5,6,7,8,9,10,11,12,13,14,15,17,18,19,21,22,23],[0,2,3,4,16,20,24,25,26,27,28,29,30,31])
theorem s28_cfg:DC R5 s28_T s28_E s28_t 1 1 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff [2,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608] [1,4,8,16,65536,1048576,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]:=mkD s28_t s28_B s28_Z_ok rfl (by decide +kernel)
def s28_d_6:=rdLv WT 1024 1 [] 0x6011025
theorem s28_l_6:LV s28_T 6 s28_d_6:=mkL [] s28_d_6 2 2 52 0 0x0 s28_cfg (LevelN_nil true s28_T 5) rfl rfl (by decide +kernel)
theorem s28_L:LowN true R5 s28_T 7:=lowSearch s28_B s28_l_6 (by decide +kernel)

def s29_T:=0xeac8eac8eac8eac8
def s29_E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s29_B:baseOK s29_T R4 s29_E=true:=by decide +kernel
def s29_Z:List SliceD:=[]
theorem s29_Z_ok:∀ p∈s29_Z,SliceProp true R4 s29_T p:=z0
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s29_t:Tabs:=(s29_C.map (mkCut true s29_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
theorem s29_cfg:DC R4 s29_T s29_E s29_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff [8,64,128,512,2048,8192,16384,32768] [1,2,4,16,32,256,1024,4096]:=mkD s29_t s29_B s29_Z_ok rfl (by decide +kernel)
def s29_d_3:=rdLv WT 1024 1 [] 0x11024
theorem s29_l_3:LV s29_T 3 s29_d_3:=mkL [] s29_d_3 2 2 0 0 0x0 s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
theorem s29_L:LowN true R4 s29_T 4:=lowSearch s29_B s29_l_3 (by decide +kernel)

def s30_T:=0x1e1e1e1e1e1e1e1e
def s30_E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s30_B:baseOK s30_T R3 s30_E=true:=by decide +kernel
def s30_Z:=[(51,3,[0,2],false)]
theorem s30_Z_ok:∀ p∈s30_Z,SliceProp true R3 s30_T p:=zC (mS s30_B s3_B s3_L 0 (by decide +kernel)) (z0)
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s30_t:Tabs:=(s30_C.map (mkCut true s30_Z),[],[[]],[1,2,3,4],[0,5,6,7])
theorem s30_cfg:DC R3 s30_T s30_E s30_t 1 1 15 4 4 16 0x1111 0xffff [2,4,8,16] [1,32,64,128]:=mkD s30_t s30_B s30_Z_ok rfl (by decide +kernel)
def s30_d_3:=rdLv WT 1024 1 [] 0x11023
theorem s30_l_3:LV s30_T 3 s30_d_3:=mkL [] s30_d_3 2 2 5 0 0x0 s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
theorem s30_L:LowN true R3 s30_T 4:=lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T:=0x1a1a1a1a1a1a1a1a
def s31_E:=[(0,0,1),(1,4,6),(2,0,4)]
theorem s31_B:baseOK s31_T R3 s31_E=true:=by decide +kernel
def s31_Z:=[(51,3,[0,2],false)]
theorem s31_Z_ok:∀ p∈s31_Z,SliceProp true R3 s31_T p:=zC (mS s31_B s3_B s3_L 0 (by decide +kernel)) (z0)
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s31_t:Tabs:=(s31_C.map (mkCut true s31_Z),[],[[]],[1,3,4],[0,2,5,6,7])
theorem s31_cfg:DC R3 s31_T s31_E s31_t 1 1 31 3 5 32 0x421 0x7fff [2,8,16] [1,4,32,64,128]:=mkD s31_t s31_B s31_Z_ok rfl (by decide +kernel)
def s31_d_3:=rdLv WT 1024 1 [] 0x11023
theorem s31_l_3:LV s31_T 3 s31_d_3:=mkL [] s31_d_3 2 2 4 0 0x0 s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
theorem s31_L:LowN true R3 s31_T 4:=lowSearch s31_B s31_l_3 (by decide +kernel)

def s32_T:=0x1efa1efa1efa1efa
def s32_E:=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s32_B:baseOK s32_T R4 s32_E=true:=by decide +kernel
def s32_Z:=[(0x5555,4,[2,1,3],false),(0x3333,4,[0,2,3],false),(0xff00,4,[0,1,2],false)]
theorem s32_Z_ok:∀ p∈s32_Z,SliceProp true R4 s32_T p:=zC (mS s32_B s13_B s13_L 0 (by decide +kernel)) (zC (mS s32_B s10_B s10_L 0 (by decide +kernel)) (zC (mS s32_B s30_B s30_L 8 (by decide +kernel)) (z0)))
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s32_t:Tabs:=(s32_C.map (mkCut true s32_Z),[],[[]],[1,3,4,5,6,7,9,10,11,12],[0,2,8,13,14,15])
theorem s32_cfg:DC R4 s32_T s32_E s32_t 3 3 63 10 6 64 0x41041041041041 0xfffffffffffffff [2,8,16,32,64,128,512,1024,2048,4096] [1,4,256,8192,16384,32768]:=mkD s32_t s32_B s32_Z_ok rfl (by decide +kernel)
def s32_d_5:=rdLv WT 1024 1 [] 0x11024
theorem s32_l_5:LV s32_T 5 s32_d_5:=mkL [] s32_d_5 4 2 28 0 0xc008002d s32_cfg (LevelN_nil true s32_T 4) rfl rfl (by decide +kernel)
theorem s32_L:LowN true R4 s32_T 6:=lowSearch s32_B s32_l_5 (by decide +kernel)

def s33_T:=0x3a8eea003a8eea0
def s33_E:=[(0,4,5),(1,8,10),(2,1,5),(3,1,9),(4,3,19)]
theorem s33_B:baseOK s33_T R5 s33_E=true:=by decide +kernel
def s33_Z:=[(0x22220000,3,[2,3],false),(0x55005500,4,[1,2,4],false),(0x33330000,4,[0,3,2],false),(0xa0a0000,3,[1,3],false),(0xf000f00,4,[0,1,4],false),(0x5000500,3,[1,4],false),(0x33333333,6,[0,3,4,2],false),(0xcccccccc,5,[0,2,3,4],false),(0xffff,4,[0,3,1,2],false),(0x33003300,3,[0,4,2],false),(0xaaaaaaaa,6,[2,1,3,4],false),(0x88888888,4,[2,3,4],false),(0xc0c0c0c,4,[0,3,4],false),(0xc0c0c0c0,3,[0,3,4],false),(0xf0f0f0f,8,[0,3,1,4],false),(0x8080808,3,[3,4],false)]
theorem s33_Z_ok:∀ p∈s33_Z,SliceProp true R5 s33_T p:=zC (mS s33_B s3_B s3_L 17 (by decide +kernel)) (zC (mS s33_B s31_B s31_L 8 (by decide +kernel)) (zC (mS s33_B s4_B s4_L 16 (by decide +kernel)) (zC (mS s33_B s3_B s3_L 17 (by decide +kernel)) (zC (mS s33_B s12_B s12_L 8 (by decide +kernel)) (zC (mS s33_B s3_B s3_L 8 (by decide +kernel)) (zC (mS s33_B s20_B s20_L 0 (by decide +kernel)) (zC (mS s33_B s26_B s26_L 2 (by decide +kernel)) (zC (mS s33_B s29_B s29_L 0 (by decide +kernel)) (zC (mS s33_B s2_B s2_L 8 (by decide +kernel)) (zC (mS s33_B s32_B s32_L 1 (by decide +kernel)) (zC (mS s33_B s12_B s12_L 3 (by decide +kernel)) (zC (mS s33_B s4_B s4_L 2 (by decide +kernel)) (zC (mS s33_B s2_B s2_L 6 (by decide +kernel)) (zC (mS s33_B s14_B s14_L 0 (by decide +kernel)) (zC (mS s33_B s3_B s3_L 3 (by decide +kernel)) (z0))))))))))))))))
def s33_C:=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(6,[(0,1,2)]),(13,[]),(14,[(0,1,3)]),(6,[(0,1,2),(2,0,4)]),(14,[(0,1,3),(1,0,4)]),(14,[]),(14,[(0,1,3),(2,0,4)]),(14,[(0,1,2)]),(14,[(0,1,3),(0,2,3)]),(14,[(1,1,2),(0,3,4)]),(14,[(1,2,3),(0,1,4)]),(14,[(2,1,3)]),(14,[(0,2,3)]),(15,[]),(14,[(1,2,3)]),(14,[(0,2,3),(2,1,4)]),(14,[(2,0,1),(2,3,4)]),(14,[(3,0,2)]),(14,[(2,1,2)]),(14,[(1,0,2),(0,1,4)]),(14,[(1,0,3)]),(14,[(2,2,3),(2,1,4)]),(14,[(3,2,3),(2,1,4)]),(14,[(2,2,3)]),(14,[(2,1,2),(2,3,4)]),(14,[(0,1,3),(2,2,3)]),(14,[(3,2,3)]),(14,[(1,0,2)]),(14,[(2,1,2),(0,2,3)]),(14,[(0,0,1),(2,3,4)]),(14,[(1,0,3),(0,1,4)]),(14,[(3,0,3),(2,1,4)]),(14,[(0,1,2),(0,1,3)]),(14,[(0,0,1)]),(14,[(2,0,1)]),(14,[(3,1,3)]),(14,[(0,1,3),(0,2,4)]),(14,[(3,0,3)]),(14,[(0,1,3),(1,2,4)]),(14,[(0,1,2),(1,0,4)]),(14,[(0,1,2),(2,3,4)]),(14,[(1,1,2)]),(14,[(0,1,3),(2,2,4)]),(14,[(2,1,2),(0,1,3)]),(14,[(1,1,3)]),(14,[(2,0,3)]),(14,[(0,0,3)]),(14,[(0,1,3),(2,0,4),(0,2,3)]),(14,[(1,2,3),(0,1,4),(2,0,5)]),(14,[(0,1,3),(2,0,4),(1,2,4)]),(14,[(0,1,2),(3,2,3)]),(14,[(3,0,2),(2,1,4)]),(14,[(2,0,2)]),(14,[(3,1,3),(0,2,3)]),(14,[(2,0,1),(0,2,3)]),(14,[(0,0,1),(0,2,3)]),(14,[(3,1,2),(2,3,4)]),(14,[(2,1,3),(0,2,3)]),(14,[(0,0,2)]),(14,[(3,1,2)]),(14,[(2,1,2),(2,1,3)]),(14,[(0,1,2),(0,3,4)]),(14,[(0,1,3),(2,0,4),(2,2,4)]),(14,[(2,2,3),(0,1,3),(1,4,5)]),(14,[(0,1,3),(2,0,4),(2,2,3)]),(14,[(3,0,1)]),(6,[(0,1,3)]),(14,[(1,1,3),(3,2,4)]),(14,[(0,1,3),(3,2,4)]),(14,[(2,0,3),(1,2,4)]),(14,[(2,0,2),(2,3,4)]),(14,[(1,1,2),(3,3,4)]),(14,[(0,1,3),(2,0,4),(0,2,4)]),(14,[(2,1,2),(0,1,3),(2,3,4)]),(14,[(2,0,1),(1,0,2)]),(14,[(0,2,3),(0,0,4)]),(14,[(0,2,3),(1,2,3)]),(6,[(2,1,3)]),(14,[(0,1,3),(2,0,4),(3,2,4)]),(14,[(0,1,3),(0,2,3),(1,2,4)]),(14,[(2,1,2),(0,1,3),(0,2,3)]),(14,[(0,1,3),(1,0,4),(0,2,3)]),(14,[(2,1,2),(0,2,3),(2,1,3)]),(14,[(2,0,1),(0,2,3),(2,3,4)]),(14,[(0,2,3),(3,1,4)]),(14,[(0,2,3),(1,2,3),(0,1,5)]),(14,[(2,1,2),(2,3,4),(2,1,3)]),(14,[(0,2,3),(3,1,4),(1,2,3)]),(14,[(0,1,3),(2,2,4),(3,2,4)]),(14,[(1,0,1)]),(6,[(0,1,2),(2,1,3)]),(14,[(0,1,2),(2,0,4)]),(14,[(0,0,1),(3,0,2)]),(14,[(2,0,1),(2,2,4)]),(14,[(2,0,1),(1,0,3)]),(14,[(0,1,2),(3,3,4)]),(14,[(0,2,3),(1,1,4)]),(14,[(0,2,3),(0,1,4)]),(14,[(0,2,3),(1,1,4),(0,0,5)])]
def s33_t:Tabs:=(s33_C.map (mkCut true s33_Z),[],[[]],[5,7,9,10,11,13,14,15,19,21,23,24,25],[0,1,2,3,4,6,8,12,16,17,18,20,22,26,27,28,29,30,31])
theorem s33_cfg:DC R5 s33_T s33_E s33_t 112 112 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff [32,128,512,1024,2048,8192,16384,32768,524288,2097152,8388608,16777216,33554432] [1,2,4,8,16,64,256,4096,65536,131072,262144,1048576,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]:=mkD s33_t s33_B s33_Z_ok rfl (by decide +kernel)
def s33_d_3:=rdLv WT 1024 2 [] 0x343cc09c91df4
theorem s33_l_3:LV s33_T 3 s33_d_3:=mkL [] s33_d_3 128 2 1 0 0x3b s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
def s33_x_3:=toC16 s33_d_3
theorem s33_n_3:2=s33_d_3.length:=by decide +kernel
def s33_d_4:=rdLv WT 1024 30 [] 0x1924f4785912479d343e60e388d93a848f360e3e8b5523965634b79365ac7c096727204b5e6cd0be7584e303472091f7106e140659b9d24001231e24813254748811539719a272d5f09b2c622e181c5a74407e488b8c09258fbf0b3923e1df95f2e18012b47c5
theorem s33_l_4:LV s33_T 4 s33_d_4:=mkL s33_x_3 s33_d_4 128 2 30 0 0x1f00f87103e4807ddaba3fb s33_cfg s33_l_3 s33_n_3 rfl (by decide +kernel)
def s33_x_4:=toC16 s33_d_4
theorem s33_n_4:30=s33_d_4.length:=by decide +kernel
def s33_d_5:=rdLv WT 1024 175 [] 0x4ed8ec71622f1a75cb9c2374e98ef39e3e8dfc6956c9cb2796511a6e0bc884e5d592e311e009265524694c3733384cb5918321acb8c7544e395ab244b33c5892683c7346f32c8e3e9181ba234bc430b2e2758226e0dd8697a3d2270cb830e3b0e92814df95da17e74aad86e2db8ee55637cdd8fa82dfd1e86a9611cb45164536e7c687e6089e1c7512e66cd1a3d0152a2396980bd1a2b56445c91095e30e98312b95491e2fcd7a09eb222e07a2d13e7588332c88b9a1e8e2c45e34d597181bd87764f04cd3978643f3b335ad58bc69a327ccf889c1e9973cb6c0dec1f72790b4e5b35492d8371d98fa0261f73a98124b987dd2ace73362b9a65cae60493c7763b8fb8ef96c12812d7a619a37ac8696a3ae82e4cc255e85f9d613c6228e92581b83ec1ec7dc7d3048ef86a442993278d1d88d230622e586a2460f850242164e4b5a9d16cc44c79f061253ae5a28946c2234a40ed65823e06e6d178c5c726ce2c7e98b1dd51ee447a0dccb865e0a61c97263417a758418b4406e0674e924a90529d27c839679182568ccb983216c2445a68a091eb7fa2bcbf910783048d59c4060926d0c3549072d056089e251df2f25ec7e304cbb9c6c21dba11409252ccc76e1a74b1449e20c396c24760b92b0830e53802463c4915492829cc67e3b996ec9715f610d61bb052cb5315395dae52ba5cd82358075e559b45e64a125cda11539740e68f40f932544f2c178ecc7b1f7e1772445c09e0ef9e062a72b99ca4b80ebcab3332508ae516c992c279304f0d2d1e52750b6e5c98045b361056
theorem s33_l_5:LV s33_T 5 s33_d_5:=mkL s33_x_4 s33_d_5 128 32 553 0 0x6da8b2a690f30240f9c908680045803a17d43227ce91f15f39a8798140f8df26f033916654becf6625cb3e0f9c905c877d444490321221f24af98327963991293fbcffd1e49e0c22cfb73e4b0ccc24f768fdffc2409ed1e193d0fc1fcc4b040de0d8bf91e1c526f3983c9ff350f35c9fdc9166e196f993cb32879967be07fb0ede8f83fdab93c320407c85f5d13e46f828807703ec381d49fd9303d03e2f1679179744f01f1d530600b67a8680b0056be199f673175d8050c0fa3fb0cb0103e4e0f6a47830ec7400f85f00f89f0433e5873dab4cf9015f33e724e15f1ce5d91f70e5c8f024227dd838a3dc2e21c5ecb050c440727b s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
def s33_x_5:=toC16 s33_d_5
theorem s33_n_5:175=s33_d_5.length:=by decide +kernel
def s33_d_6:=rdLv WT 1024 347 [] 0x18449e246e0d6111f87bc773543979c28113980c2f06a0bccc2785e88d2eb0c2c9a0de88d2f866c7d30b1f26012b9f8411c1966e126c2a21bf3792bc7e622a0cf830dfe699518317e2ac27c61dec4089bab242533c4b8c45d53f8faca7b2f12cc7b00e392e2ac2b803785f660bd1bf1f437b334af0eeb2c2f494c76a598fb60e39791bf1beb222f581f45a8c38e233c8cc5f1516e60ec2f8c3b90449e34b1bab33a43f18234b3a83bceb3477164457ce98196a653b88fc230e8f46a7311c81ec5a27e747c981a095e556c11b81bf4825b8aad883d9847d0eb8a9bcfc1b87d10e595ec063f29ac7f5488d3cde0ee023965f2a444b70fc556225f06f316f93e60844ee0ee02c46934a9612e4c4ae4bac88ba0fa2d13f3ac419cb222e91a2d8d524b80b144dc0a672d0446f0bec1fc37e3f8030f4c673affb08731844bd81b83ec1f90fc7e3bb1f8ecc6fa5f1ec7dd04f011e92ac7e091df2db85059b346facb047d06fd0df9d0d2dc3aec41f8111de66309ed81bc1fb08a27b091acd4b61a79606f60be20f9d2b9ecd4a6499a3b046e4af1ac976c41f894e379896c34da27f1f860f047a5d90ab33ef09cc4fe2f8c1888799f675885603e3061a5cd27a0ad0eeb2725b6a5823f0379988d2381f183392f1929caa44317d28d84358447760fcb8e3daa78fcaa63f5258fd722a473c982a65d088eec417879d84b82731f803ffa3e0446f0be02a32bcc7564f06fc5fac889f9da15c0fc98d85f1914867ac0dc1f18b1f59da5a931889e0eecac26938111dd83f51f8fc6e9a3b34cb2227e7588a6e42c59728dc795fb41789466597088a9ceb014fc051795c17ea414af0fc93e02f4830e5384829664a2b2dae5023c87bda3b9838b765617a4f6379a89c14dc411f5444fadf8fe10697d41fb42f87e65d1402a708bee5a0f84be60a6d329120cf4a23052c6c1ab2ee87d05ca88dd3688d59dc42e2f919b09e0de446f2f9046e5d16d8fa661bb89184668a19a849da787088a9ce9296e318397c62092f1d7252f83f0126caf0bf524a5f07d32f795b03144de0be41872dc2494b30fc76e82eca21a5cc83e65bdc8894f4646b2e3037b05f068fd2a31ee4a1b1a73dd0ba0b26a1325468c5db063cbb5eb4172a23e8c79c9725eb417351252f431e21a73f0c22fc04949f1a31ec63c14bc15079781bd8ed1dc1dcc67e5eb179c9732dd92e2be2f5882f8efd84baa0b1f43d9dfaf195e8a642d8447760fd40e379a80c52ce3625b93c89ff2e92dc34b534fd92ec115c4ee6053703e65df27cfb8b73e63dcf78fc1bd822a73e8379b9a3f19ca4b98ebcab02ed93cc2d729e7ac05b088de17d9925f077c94972ec3b9b2575d09ce516cd92c274b384d932544f21222c8ce17dca3de4a0b9611f5446ee8f0bb5b3052ad3cec2dcd3c65e9df1783e65d3011026
theorem s33_l_6:LV s33_T 6 s33_d_6:=mkL s33_x_5 s33_d_6 128 256 7842 0 0x20321640f400162686981be58086831305850d301018090899604786e51e05818dfc323c9b889e123c30b028e8f002c5123a6410006001a000000000000b014d0581897f30ba2000261800d0132cee4683132c0f84f908bf27c6884c5a0c026580037a6404df000403d005800c00068002c102486544443040160451004830d00058000c008ad242cc3acae816410e920c4c00580010fa5f05737b8649234a0d967e64d6404ba22b3005801680a4cc1b2ff02f9033343e2f1cdfa01d60de731dcfefc180fa3c108910f363fd1e405c81857f3052468306f3006045d1036600b0b4000820803b6208ba4b98045febe1b08212b9cda2c142059080d56c396050682c1110426936e5679994b7fcfbfe612169f94bfe12c3f6925ff02bea187facccfd7dfd74cf22e17525f8fbf964967b3597e94fcfbf8ebfd509f2becfd109cc71febe41eaff0a2f3b3cb86dfe61d7e5b75177f9e9cc61f937ddc9124927450759a0b019f5d0f3024fad6482506800b00a39da16071248108a400b2134a07db3a7fa08d801f0703e0be00802ce6afbfb32446c01007c2f8002c802a0d2cea1b1600115201642355db34befe04ba902c8ba1e6a0d9d64815df85693992c2f99740064f11ff00000002899e9bfcad0becf4dfecc49a56780822d4d13e162b3dda2080d33fb5dd59e420b317e2ac3f682c3a71cd40f9d03cdc005012c322820b1a080d90000848e941eff2c4f90fb3c245fa7bfcd9f81b3f2c7e24000eabdfe00200145e8af7f864095d7bfc101166afcbacf1d13ea1b54033a06f005801e8b15a6f00000580ba1e617d43d1bc5d125f82022dcbacf7cc00b0e280960f3ac00da29f278758ba26f0193ce66ac63f73f916653cfeacfc859e445acc6bef3f99f9959ee6b5f56788bf10df4730458aafc998225d17e646bf7bf8a4ac903ccac57c31cf93c1660547e06f91f26883df79fc2cc753e80c0de0200ce3e5838a4de1e6080338f9650f30002c00280000c66148204833950800c817dd7307aaceea7bd046fd4810481825d1660fb14decc1eefe479070f304a7ddcdf537e00000a26f000000d6fbba3e77cd49f80381bc7b15bf3bb9cd47ce1f3781cfd49022441b3c3fd1f98de45f0a2fc037cc5063e6029cc82be8f0c4f0517779816e730577ec24499bf6bfa3c83ce7ff47bb0c4f3951e2f87f947853e0435fbe640c19ffc862f789cbde63d86f987676ff109ed1ea7f8218ec992a39c9dcbb47907991eec47eefcffe5864f19f5be75287f3ff863f00e0701167f8672e00001c4b91022394782bbb4780858938ee31f00a9f9478053f0177650fc1458fe440c11ea00c23cb26007d73066bd0c2f8bf307590df33e6a9b239946cb06848fbb95be207f33a37d45f982e81f6e469d7b100e860dfbffc5d02aec0d6018ec9b5847eeffeddda061d943346fba85db8377278a7fa3c5c0f6267e51eafd824f062493fb0a4f56276d2796f610357db58ff836e61ec06cf41d7a15bf99d619989d50eb0005800000501e8e1003163a9a25cc68015a80000866af6e1826dec6b0608d00130c69d818099609031a0098134093121034801f4c018d00002658080340e53068f12c86980a02c01845021e85890b410260da4d618345f9b4e6a4026000083b581040009834158b406026583098000818d7a2791ac815f27911d0f3ac67c0fae831bf417d5bd08360e903bed94068bd74cf2e1bf99cb667d4b804c686f0f406f4c300041bda0004c04841a0c02600037b06e0131a03335240da6618d1d858b4062c75212983a791e405111308f864fd9fd1f2bf80ee0770538616bfd1e50d1ee4c9e00a478198ff23dc200d2bf80504f36e0cd3c9e022444236a0c0810881b141836054f50d923440d803022886100590640b22908833400581dc148de00c000160005008b00481831f2a1a0b0048ba2c14d0585d08e61430150219a0b0168287a4ba86f1a00b05340f8585f50d10d8801f0724831255a0c37a0180d960001001000d00000601b2c001bdb201c0020c340058003008a10c6802c00601144300d00580601080680fa86c2c01d20017db5212d80300b111b001877000108f00b217860496c00590bc3d7fca3c16364910201112e8002c0000000010400028d0000058a4580450400600d0000000a4c4800582a62ad00000800221c100b16efddfd0001602e8b2865c01d008408112044037e09f3d80ae4790c15f11ec2968648f2c001260169e479054c1058d0406c8000874080d900d0021782688824085ea342f00bd04589f3ab4595a18cdd8844d23e0fe2cc02e879d6a17cec3af730a1842e89f20001b3b3391254034058a08020800200340000600000b000499160015305839274049805d5fc8f20a987982ed6bd2e6acb4309e594923a19dd602b47279ac073286ed6bd00580c08a043d0b06151a00b00208a10591210940d00580402a21848201408005950401604005218d001600c02000104000800000020401a00002a6000b14327b98220ea8607f40707b0002c8920f7b021c002c56bed7f400000b000740f8ef88f82b7c1015d8687f40708f8f61c01723dc0af943e767056891e585f521ebb02ebb3ae70141d6530286bf91e406fab6193041634101350001a0b0610845699801b06d358a1b36941d6a008200080020008200030000068581809743cc081face8b32ac284f2cac001c072393cd67b0146eb1d23b64020bb9852ee1b7b39810bca1eb943011082b45fd86c010c20000234016141b037cb01759e13f980fab647c0002c00f459207c523a066fd750240f4161e9980000b003d1612e17476162d018b0e287de601e800a096168319800580ba066602c17730bbde60654d0000580302569086d80b080831b00401877009002cd862f6c3000496c2fb3619305ae9fed816a006f4507a0000a3658a18001b0474ac000580301141a02c06025034585010098d2b2009a8000d00004cb0148008023406000000000d960a180200008680017be1000580a1e80f99f03ea19090a340160a43217f3d23e75cccf81062def8e283d384800004018b73e5d7005922e82c50ccca34160825086546800582860400590ba2c28d042f80047c1161c6bea3730247dafe8a6600b0075cc0b56602c920f73143661740b35f00a08800000602073e1cf8048004f8df38106f962f6700e710041be58245d801c09d1ee00380077c01c02f8df75ec7213e20b2be07168a57cede850beec6da070389674051be0c45d8239622097724a3f66c42f54ec4754001600c08a0200802000030402634179004c310bc001a00009960030042d s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
def s33_x_6:=toC16 s33_d_6
theorem s33_n_6:347=s33_d_6.length:=by decide +kernel
def s33_d_7:=rdLv WT 1024 233 [] 0x2a7c44bb0fc4ae225f009ccbc30be0fc82383d87dc382cccdc7e013793c6112b855183703e2a3da066cba0f8a985974026725cc3785f15317c0fc0225f05fc0fe1bf1fcccd2bc3bac8fd2531fcc13039f83760fa1bd82d1dc3b0fd3a3f986065f04477b184bd25f1bd8bc7e62b1f86112f703783f620bd61412d475c6f4331f930c7e07e0269e5b83fa91fc223dd882f80584ba1af1f46112fb03783f6209f01512e861c6f5ff216c2476a9b1f8223fb02fc5477b105eb08f6a21a5c87e1f30d2f989c5f0fc68e1a5f0df8fcc463b9882f43484ad25b17d0bc7e3ef1f8d52e5e07cc2f83f7d27f27d87cc4f07cc2f83f1831fd81eec417cfa1a5d2038fa111dec417cc237be9c9748862fa5190b77222d07a21532e8f38f8111dec1ff2f8a8c6f3ab1eccc365e606f07ec1fa20d2f47fe85b0ad8de42682e87c31742e87a81fbb685d2458ee60e2f8447bb2b087ee91d8c4f65e606f07ec1fc20d27d9514bc22b1bc83c7b61711788b42d8cb12f565c5f3a71ed84c7e6077b07eb08fe4117e023ed447e868fb39117d417d947db1052b83f688297c90e2f87e177052f920c7d103829761f8c3560a7e07cc42e4f07c8cc6bd0b087e411b9683b416d974ddc45650d0bc6077b07f308fe4117e023ed447f068fb39115f424a5e07d251a72f8e8c5f0fc3464a5f1818fc2539b2ec3f0c788be25052f0223bd882f9cc25caf38be2be3e9df8df1242d8a58e6620bd0d1ece445d028df427a5d25b8fc97e2f93b8fd5263d9658fcc1e379a98fcc163d84477b385f728f6bb63f16b8f79282e9847d511179c052d8c417c5a1a5d5478be4363f1938de6a8b011026
theorem s33_l_7:LV s33_T 7 s33_d_7:=mkL s33_x_6 s33_d_7 128 512 16360 0 0x26882080986034de181304336b2021ec1f278304d580d2ff2b68182784b03fdfabd013cac33541812491128864a419a41e60265b3040183e04c80c0001058d0406d55afc00002abf9a180006c2186b0100000045f05908680000efb88009860008098860d020f9308f960410f9c87be1e802c0100432059080d0d3007cb0060a7f4e3df2c19dcf20e37e64bf24370120fc657e0b1433800058000000500c7c1c3cb0001400c02796353f8095874258880605600000000000234005240c02001481800888881480000000300006310600008b002003e00060000d8c4400061a21f2c193696a0c092a403693586594910803d00580600000363000000064da58055934258356000014000334455819602819a07c2be97cb064da5800465060493a29c4200f4016018da1fc0000300000002046800a48182041029030011111029007386d0002c00000061f014841cfa0c0009960726f1a3be63e44c800250fc008408339da00002dc1c0001800045105f004c69ed4fe61301257e001a5781313780042f91a060263dc0dfb325f0c01933fcda18264338680f80058000024f8050095e0000e4831a002c000107e4f851aaf0e5802e87660d47fe64f4793784fe6193594efc8be72f8bca9a8fd980328ff33fe5f49d73d2276206ffc8de389f97cc0337fe1efc1f0526f0916ebf6933fe18dff81744d606c7ab13e0d9ffd0af5e000003e9f80184fc27800000178a1e86f2c77f9b89f1c7580fddc03067fcb251e4f25fcfc9bc5c2fd82fce75903f98667fd4cfd2cfc95d35f73f37c5fc7d63efc85983063fc80be65d3f1e8fde6fc3af320ec7f80635fcc071c44a6802c0ba83f98222a9faa5fab416143779437f44bc1bfbf157f027ef97ee07ed5fbf25e3d3f271f806ce7027c6fb86bbb800097b66df8a3f80bf7ebf2df7ed5f3f73bbbbe64bdbcc4dbf069dee7def8d9ce0416342802b1f84e3f0000d81e3f01e7e13bfcd0c0003610c358048d28365d1f7e3f73a909b7e06be64bea7c06c3b7e0ebf398430d0a1b219cd00786f95de082c1e01de582048bc9645e295f8b86f90e47bf2bbbe61bf2f23e280e0003bc596f8fb7e06f3f319fa8bf3117b88ef220dafc4944318df86838b2abc0580052bf0957e047bf191f8aefa17f302c1246941b21f6675017249eff3d050d90ce65ed06cc1b8fc500cd139865850ccc247961561e60b5b3007a108910f328f2c1b6fc03ac818f980a6f0243d661680eb239865853a00c047fc9e000000d60c0747fc00000001400006009812c341a1fc0088004000010004104800300828103a010000d80c6d2fe4342760c166f0fb016014376d0581557fb02030580141378000000f402c0e801a9fc00c04dfcb003786137f3797b189f9ddce0b15d90f47109bf8378645d1019d800b21bc018b03b82836ebf698fb820c0000b00028018b00007c0014e3e1ec06dd7fbd82af6ebf0300045ffb16e000118308bfc603d8c2fcbbd975c16286da9fc3055e6860004c0961a03ac090d2130c0000000811a0029206081040290300111110281a180261a03ac026180000abf40c004c2192b003400af8020031605d78af800b00a87c1603fd43e0abd80fc0c0006bc5c1f2470f9bc891222ac18d7d60235fa31f8bcfcbafcaefae0f72eb82c51bc03e003d380002a7c00062c03b8283d1c11f040180e709f016014de0f4603f13e1ce7000416f803003b8003800016000058c0018b000041000000005206002222205d00b308894ff64d06107e17f005d37b30642fe5839cc121ea5fecc058dfdd96da7e000e83083f1bf8000143a09bc0000001816fcdb2fc00e00dfd90f4dfd875e7a1e3d8efcdf986107ede06f1ec5a7e7775cc5bcde039fa8325d102cc1816f2c6f06f8d87e05f302be67c92fe83af301e3f301835fb782831f3002e8070380005c00183df2c00001417ec1bb8039fc00230144bfec965f961f839fc50d2ffec1adc0c01cfe08c1ef614e218d63c03801302581019023240d2132000001a7706eee7bddddc38e7c010110fc577e72f180c7ea1810504064004020000a40c00444a6c6056803077fb34326d23983132c1ae3f8132186b0083a327f84be0e8693fc2e9cf9ec00c93fcb114d71fc327a64e8f18c1ab02eab05180b40c13ac1b6304d0c981afbeec0189960113419c7f251e99df25f53fd93a1d71b93d619c7f1577d17ba9a97f3263e1f79800cf19ceb1c7f2c25d706e009e0005f182bd009e3a010843008a2b0743f8afb706ee0a7fbb27d64643d8c30753fd1817b151f8d7f527864baec90ab0627bae377616b2e0df304bfdd93cae3ef7301812ff2f3224492492441ab017b14df8d7f24f12e5dcc53b571e8309e9880ec15c7d895d3d843104f75861d96b000400060b00028075e0e1e072c00280e807181c0000ba1fc00000182c00000a00c1d93c1a7581ec6440883ac14a5fe490560cb3d958520f3004f0000000bc50d2ff561804f017d5620f515806c10a349ad444020005e6860001b0864ac02468804c4801804513a1015f70983040130001bd8d60c08217c00260137dc0409036abc8117f80604c0007000000029081036abc3d000000b00000000000000a080f4028602000290300111110284004c68200986000358f00262b0084da5d6d259ac304924511f682c02b4047c000b000000014818d57866802c00028621302581560d2130c00006e3c07c026040d007c30009b4b0492060038fd2026018da9fc19a000b00c6d0fe000060000000bfa57cc782649379dfadaf7cde27d699d17806f45eac042f86d2bf980daafcc0018f02759379ac9bc8888343f5b60f94cd618bd5a2f0c8444049245da9fc07c00002609df0086d60980000005c8340c00000981df0ac84800207268304da58924200393a41d30102e18be6241a018013765c7f34935860022f7103b800130000003418c5b58001b2a608506a66b50014c1002f3430000d8432560d0c27a104c1d20b7d310019be7418132420e4044d0602dfe991bc2d03b896ff33e0ef85c7f0ebcc1d7b80c10fadfe00770063e39f280603ffe4f00758000003df280e827ffc003a181dc000980101b92d0469860000223d038601aff0000002801d0d646bfc0cb000a120e807af03800016408c0000c16000005071dc1bb94f0023010cfc527e738a487afa3f8306c008ca0c09248002080029030011111002903001111102e81c1b80d3f9000f05b8020d3fc6183c462043027ca9a05805205909c4051aabfa81066802c141e87cc1102f89f21be4a0d3bff300b0a06e54bb8059ff4b0a245fa4b22f12244489248baabf935f88d140b3f8b102f110a08669dfe0700004c342d6043d17804d440f00001a0140279601561d09622008805580000001482008000400102181a01619f0c001a0f00601b2cd39c8d8600d07b80001c0d88df378004186800b000c004510c68cfb82c37c11f2022693641a006365810ba1806f630f55860ab05fb34000b00004d0000000d7d449010cd578000d812c80c1ac3486c30001978000341e182af34300000261a03ac34804c300000035c772c19b69600119418124914040820001000040300802cda5fc3068e58336d2c075b4961d650661f199f8927450019b69601564d09622002ac9a12c1ab00197c0000148040820004000100c0200b3632021820b0411a426180000abf40c004c2186b0004231bf682af31bf030002bfe2c1179688885e259178601a7c069f00f11249140219a37c5834c581240b921902c8141d1f80918df9060d06f8b06af005800069f1dc2eb8e0922f0c003c52072dc317920b01804f2c185600055f000a00090f4455819602848634050c00001288601a000002806cb1b99c8da803800001a0f36bf01b137806a861a002c05208608021211084224908129a19b00812548643a01418d960040a6800000160000e03ef8000008200000000040888142400218d0780282000b020e503190c34000000000016005d0e00b00ad0c160000000a0102080010004030000630546800b010022810c8a041842248a430081040008011111028000000106000d0058105c186c60000600008000020804004440240050000000081642210228430816420d54c39605d07881b1f9248d28265bb1245ea1af80107b8416ff30866850990dc7cd205e0105f8087e0ad245e4b1d103c05091e584020bf05e03a4ec416088f7d7b000b0255db4161d103c4d50c7ec04ae8e70404592ba0f00203f1ce0257400581203f10889fb26883c3fe00bb00efc25741e12f9ec0521ff2c3177dd85d1c41ed745fd9aa4c8bc0d3b117944cb083cf6354f83026430d61a0a9e841307483a6020450d07850604c8615345ea0041634101b553e000020f00001dc032f010383caeb803c594db4b701e0517b49645e4e0f33e77c56fe9437aa1781058d0404d44080078000028bf0055b9856abf300077f89b4b38eb5e635b8bb4877f8b905f3a2cbdc5c4049245d0004cb7648bd401f020f700067e12694099521f0040820008002018402cd8c0e400206d5787a071601c3c000b0000000000148180d3a84c2c051a0f2108689dfe4a80816450020b1a0809a8700069dfe004c2186b068820803a6020450d07850604c1536b20aeb93ca098861cac68609e12c0eaf404f000000000bcbd809962fec2611780d07903deb940990a0126d2c5ed259178609248a03ed058056800f80016000000029031aaf0cd005800050cd02f96526d2c28bda4b22f23be0790249210200be48ad5780000160000001df00080f00001c39150173801f16d57802c0be027c048400403a38517882045d0584d45e592568e5949b4b08124905693592c00526d2c02ac9a12c558000000029a22ac258014d1cb064da580119418125744601c8008100100000808001d408164204abea4005908355b0e5814d03ca09d0c1e48246941b2c4fa9f1245ea0020f71a3f9969f0c428d07b80d90da7cd205e105f805091e5840bc20bf15a48bc960a682f14368e20b5ec001613b2bb416021077012ba39c101160e3e39c04ae800b069f3815f0ee4d10789fc0f60005227f2c20fa6f824ebab83d76a45ee6a9b0695f0606f630c958d7117946cb02079ef40a4c6695bd08360e9076ca00341e14181b20c7d4818d07a8000041600d0400132451c0020bc2ebaf996536d2c1769157f122024922820f768502afe2ca73adc441000d500dea92f8006cb21791a28020800200020186c3c0e58d8c0e400206d0781c0000b00000000097c0520601a0b0a00d55fc950102c8a4be020b1a080da8000d55fc00d8430d61979a50db414181b048682036a03592575c9e506c430f594683c000e0709e00067c000001795c06cb17b86c006b940d90a00df10098d73f60130e000e00006308610588031a9873e58841902c840882e40833401646f0062c3b8524827c11f095f6943f983b80d5e14f960f40002c000023e0014008b0074207002c00000f415f0058000000502407a0703800016408c0000c16000001407a0e58336d2dc119683103fc67ec1dc0c207fec588c40224495219121128243b430009812c340758121a426180000088dae3839cb00230c003c16292468306cb1d0a18040007d488f86022108449d5001b00001048086d609f00006c0341f584028203d01430000683c080068280036341006d415f00010780010c003180002040042818c862000401a000e2831b6961c9a10a7fc00e00000000001400820008000806010059b4bf8601a07038000058000000001c0000282032000000080111110000820102220000502180000630004026341004d40001dc6b860013158680a0009812c34107940436a800000000006c68015a80000e68600362b021842814f9002c20148165c90208a020cd00588f833e13bfa29f5be0ee158fe605907c14316137c770a43a40e0015be0003058022f80500e07a00b00697f0c0001c002c1741df00580000000000050c1c098685ac026a000039a18009843256001ca9770083fe96ee0ee28107f1617c0df5135ea841feb51aac403be000ef80788925680027000e0019f00001160d2fe01743001c00b001c0050c1cb00047c000521e8e594db49c01c1e0b715ddb5457fe2f2271d286f4e0f276448d060d9624030228849206068bf31a2f70083001b1a0002f0001b0dec1d640002fd00336d2c0178000000a00668885e0658005030681c00000b00000000001740c01b1a001190000043685e03612c3584801ae183b8001302581019023240d2130c00000446d s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
def s33_x_7:=toC16 s33_d_7
theorem s33_n_7:233=s33_d_7.length:=by decide +kernel
def s33_d_8:=rdLv WT 1024 24 [] 0x111fb02f8a8eec1f9847e4117c047d511f8347e211bdf47d391f87fc7ea0beca3f228fd623f028df423f128fce1f8f47be0fc6011022d6
theorem s33_l_8:LV s33_T 8 s33_d_8:=mkL s33_x_7 s33_d_8 128 256 1876 0 0x11f2be67d6fed9fbbe30fe09e03fbb7f5efeadfd13f6c13f187f3c3f32bf00d88df839feabecfddf73fd6fe830fe9c3c97907e5de339241e447faeee57c38bf27c039e5ae9f954fd42fd0cfc339e39bf185f8a8fc6cfc162973fcaf86af8bf27c07e7b970f2534fce1c6752183d4adf90bfcf0c0fb0fe7d70ccf9df43e0e7fec3c58326d2dddc328b7faef181a07ed239fe1923bfd079ca0c09248ba37c8f95f33eeeec3fbbf3ddc00005efd5fb3f5cfea5fd43f9f7f2afe15fc0bf977ee7778dc1777ee4fdc5fb23f607ebefd61fa9bf3c7e6afceeeeeee0f7287ee15e44fc6df86bf057ee0dc04ffc9e77ca2f98ccf3f24c03f243ac0949f8d1f8d7f24f217e043f52339907e5c3977f5827fe1c3eb37fdef9c3241e137eaee0ddc049fcb7008c3093fc6028bf19bf058a19bfe387461824fe03a30c1e119deefa2df9ddc1b80006ff9607d3ff390afc649ac306ffd6183d455f860f380a0fc64fc1629dc1bb80f783897c0461a7fe38746180fef046027bf5317e3de01df919d41e8c3777700fff27b925c87c70fd68c1ffe1c1f979f939f8c1f8d7f1793c8d3f1047e5ddceef59181ffe4f87d6dbfc9f38bcd60f1787bfac87af23f8304c1c023283024a9070e8f5b7f8f4247f01d1e83c4e777773bbb9cba3200dbfec3c1326b8c0f9ffe7ac23e29c75a648bc908bfd079c037b1abd706e00b801c453c70e8c33ffc407a78230135fa97bf14f0cbf01ce720f4672b80cbf960922f25917a9df0003c1615dff1c381ea0cbf81eb187007aeb8ee58336d2c17691d7f2e03c3abe263f1bbf12491740f0dc8efce2b7fa0ebf970fd72e157e7770e32effb9fd2ebf9c0e5c1bb83c00010ff2dc03cc60491792c8bc30047c59f00f058a1eb8ee594db4b05da477fc83d48feb83c824922e81eaebbe7143fd077fd61fa426fceb1975fdda396536d2c28bda4b22f20d7c00070e07aaefe0fd09dfc0f58c3803c7d717ff04ddddddae2ffe9972e75c07891f86c9187e419f93bb9ddc81fa0bffa70f25c45f9778caeffc7f4770770792bae0f5fff416e737f00fd20f879369615ce0707c617b49645e4e0010f80fbe07a8fae2efe0dbbbbbb5c5dfdb249253fae0f0d9249ddceee40fd05dfdb8792f77cbbc657ff7d706e01efe5b808c307bfc61800782c83c0e1c38746180e7bf8101f192baf07f883615eb6b926b0473892bb180f319ce75739ce7d083fd61fa0794672b80a3f963870e1c8a3f81eb0f2dc3926b50a3fd6a60ff01c0000f58c1ea43d78ffc18360e023283024ae81079c3870e8f423ff08c383fe3d s33_cfg s33_l_7 s33_n_7 rfl (by decide +kernel)
def s33_x_8:=toC16 s33_d_8
theorem s33_n_8:24=s33_d_8.length:=by decide +kernel
def s33_d_9:=rdLv WT 1024 1 [] 0x6011025
theorem s33_l_9:LV s33_T 9 s33_d_9:=mkL s33_x_8 s33_d_9 128 32 40 0 0x7777007777777707777777710f7777 s33_cfg s33_l_8 s33_n_8 rfl (by decide +kernel)
theorem s33_L:LowN true R5 s33_T 10:=lowSearch s33_B s33_l_9 (by decide +kernel)

def s34_T:=0xeafceafceafceafc
def s34_E:=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s34_B:baseOK s34_T R4 s34_E=true:=by decide +kernel
def s34_Z:=[(0x5555,4,[1,2,3],false),(0xf0f,3,[0,1,3],false),(0x3333,3,[0,2,3],false)]
theorem s34_Z_ok:∀ p∈s34_Z,SliceProp true R4 s34_T p:=zC (mS s34_B s7_B s7_L 0 (by decide +kernel)) (zC (mS s34_B s0_B s0_L 0 (by decide +kernel)) (zC (mS s34_B s0_B s0_L 0 (by decide +kernel)) (z0)))
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s34_t:Tabs:=(s34_C.map (mkCut true s34_Z),[],[[]],[2,3,4,5,6,7,9,11,13,14,15],[0,1,8,10,12])
theorem s34_cfg:DC R4 s34_T s34_E s34_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff [4,8,16,32,64,128,512,2048,8192,16384,32768] [1,2,256,1024,4096]:=mkD s34_t s34_B s34_Z_ok rfl (by decide +kernel)
def s34_d_2:=rdLv WT 1024 2 [] 0x4447225ce8b13
theorem s34_l_2:LV s34_T 2 s34_d_2:=mkL [] s34_d_2 4 2 0 0 0x0 s34_cfg (LevelN_nil true s34_T 1) rfl rfl (by decide +kernel)
def s34_x_2:=toC16 s34_d_2
theorem s34_n_2:2=s34_d_2.length:=by decide +kernel
def s34_d_3:=rdLv WT 1024 8 [] 0x111c4584aa32a2e71150148cb3145f0478345df488b14
theorem s34_l_3:LV s34_T 3 s34_d_3:=mkL s34_x_2 s34_d_3 4 2 4 0 0xf85f77 s34_cfg s34_l_2 s34_n_2 rfl (by decide +kernel)
def s34_x_3:=toC16 s34_d_3
theorem s34_n_3:8=s34_d_3.length:=by decide +kernel
def s34_d_4:=rdLv WT 1024 6 [] 0xc517e08f8345efa37351170088b14
theorem s34_l_4:LV s34_T 4 s34_d_4:=mkL s34_x_3 s34_d_4 4 8 19 0 0x47c377237c8f977237f5dddc s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
def s34_x_4:=toC16 s34_d_4
theorem s34_n_4:6=s34_d_4.length:=by decide +kernel
def s34_d_5:=rdLv WT 1024 1 [] 0x11024
theorem s34_l_5:LV s34_T 5 s34_d_5:=mkL s34_x_4 s34_d_5 4 8 26 0 0x1ce5ce486fae000 s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
theorem s34_L:LowN true R4 s34_T 6:=lowSearch s34_B s34_l_5 (by decide +kernel)

def s35_T:=0x3eefde403eefde4
def s35_E:=[(0,2,3),(1,0,2),(2,1,5),(3,0,8),(4,1,17)]
theorem s35_B:baseOK s35_T R5 s35_E=true:=by decide +kernel
def s35_Z:=[(0x22002200,3,[2,4],false),(0x55550000,4,[1,2,3],false),(0xa000a00,3,[1,4],false),(0xffff,6,[2,1,3,0],false),(0xaaaaaaaa,6,[2,1,4,3],false),(0xf0f0000,4,[0,1,3],false),(0x8080808,3,[3,4],false),(0xcccccccc,5,[3,4,0,2],true),(0x88888888,4,[2,3,4],false),(0x5050505,4,[1,3,4],false),(0x33333333,7,[0,3,2,4],false),(0x5050000,3,[1,3],false),(0xff00ff,4,[1,0,2,4],false),(0xf0f0f0f,8,[0,4,1,3],false),(0xf000f,3,[4,1,0],false),(0xff,3,[2,1,0],false),(0x33330000,3,[0,3,2],false),(0x3333,3,[2,3,0],false),(0x50505050,3,[1,3,4],false)]
theorem s35_Z_ok:∀ p∈s35_Z,SliceProp true R5 s35_T p:=zC (mS s35_B s3_B s3_L 9 (by decide +kernel)) (zC (mS s35_B s31_B s31_L 16 (by decide +kernel)) (zC (mS s35_B s3_B s3_L 9 (by decide +kernel)) (zC (mS s35_B s34_B s34_L 0 (by decide +kernel)) (zC (mS s35_B s32_B s32_L 1 (by decide +kernel)) (zC (mS s35_B s12_B s12_L 16 (by decide +kernel)) (zC (mS s35_B s3_B s3_L 3 (by decide +kernel)) (zC (mS s35_B s27_B s27_L 2 (by decide +kernel)) (zC (mS s35_B s12_B s12_L 3 (by decide +kernel)) (zC (mS s35_B s10_B s10_L 0 (by decide +kernel)) (zC (mS s35_B s21_B s21_L 0 (by decide +kernel)) (zC (mS s35_B s3_B s3_L 16 (by decide +kernel)) (zC (mS s35_B s25_B s25_L 0 (by decide +kernel)) (zC (mS s35_B s15_B s15_L 0 (by decide +kernel)) (zC (mS s35_B s0_B s0_L 0 (by decide +kernel)) (zC (mS s35_B s0_B s0_L 0 (by decide +kernel)) (zC (mS s35_B s2_B s2_L 16 (by decide +kernel)) (zC (mS s35_B s0_B s0_L 0 (by decide +kernel)) (zC (mS s35_B s2_B s2_L 4 (by decide +kernel)) (z0)))))))))))))))))))
def s35_C:=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(3,[(1,1,2)]),(13,[]),(14,[]),(13,[(0,1,3)]),(13,[(2,0,1),(2,3,4)]),(13,[(3,1,3)]),(10,[(0,1,3)]),(10,[(2,0,3)]),(15,[]),(13,[(2,0,1)]),(13,[(1,1,2)]),(3,[(1,1,3)]),(13,[(0,0,1)]),(13,[(2,0,3)]),(13,[(2,0,2)]),(13,[(1,2,3)]),(13,[(1,1,2),(0,3,4)]),(13,[(2,1,2)]),(13,[(1,0,2)]),(10,[(2,1,3)]),(13,[(0,1,3),(2,0,4)]),(13,[(2,1,3)]),(13,[(1,1,3)]),(13,[(0,0,3)]),(13,[(3,2,3)]),(13,[(2,0,3),(1,2,4)]),(13,[(3,0,3)]),(13,[(0,0,1),(2,3,4)]),(13,[(2,0,1),(1,0,2)]),(16,[]),(10,[(0,0,3)]),(13,[(2,0,1),(0,1,3)]),(13,[(1,0,3)]),(10,[(0,1,3),(2,0,4)]),(13,[(3,0,1)]),(3,[(1,2,3)]),(13,[(2,0,1),(1,0,3)]),(13,[(2,1,2),(2,3,4)]),(13,[(2,0,2),(2,3,4)]),(17,[]),(3,[(1,2,3),(3,0,4)]),(18,[]),(3,[(3,2,3)]),(10,[(2,0,3),(2,1,4)]),(3,[(3,0,3)]),(13,[(1,0,1)]),(10,[(2,0,3),(2,1,4),(2,0,5)])]
def s35_t:Tabs:=(s35_C.map (mkCut true s35_Z),[],[[]],[2,5,6,7,8,10,11,12,13,14,15,17,18,19,21,22,23,24,25],[0,1,3,4,9,16,20,26,27,28,29,30,31])
theorem s35_cfg:DC R5 s35_T s35_E s35_t 60 60 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff [4,32,64,128,256,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,16777216,33554432] [1,2,8,16,512,65536,1048576,67108864,134217728,268435456,536870912,1073741824,2147483648]:=mkD s35_t s35_B s35_Z_ok rfl (by decide +kernel)
def s35_d_5:=rdLv WT 1024 13 [] 0xe38695b55fa2b931d8ecae331ba349461286c357d258311be8d48e74239aaac066353611a2b65ae56a2a9cb93008c661b46
theorem s35_l_5:LV s35_T 5 s35_d_5:=mkL [] s35_d_5 64 2 48 0 0x680c0010400a68195a03 s35_cfg (LevelN_nil true s35_T 4) rfl rfl (by decide +kernel)
def s35_x_5:=toC16 s35_d_5
theorem s35_n_5:13=s35_d_5.length:=by decide +kernel
def s35_d_6:=rdLv WT 1024 77 [] 0xd5b65e33b1b703f14693438fa2f04be2ad73f06e39637b01d49781ba2b9f58ecae25d8b0773ee8ae0fc98f42aec6e22f8da2d82b6c2511c1f321d0b53569956650978adf697d59e3dab2c8acbb5fb11784de3f1ac746b1d3b09e30ab1cec6509715b1ec9da5d474829e17dc75608bd417b28f835742b8c8e65730442e67509347c607760fd5863f18446f57e8a6077a1613a5b637d5dd0ab0fd422b743f2358dc6a13a33b184a1b8dd256210b93807a46e720bc0c7e57ab71acb2c6f608b6353a17556622eb84de5e08a9cba37347633949731d788f4c0dece13a82d72e434768adf0bb633a13a2ee6013886
theorem s35_l_6:LV s35_T 6 s35_d_6:=mkL s35_x_5 s35_d_6 64 16 2010 0 0xa4d960a30803000000001458060174031481e820000000000c02689293cec3681fbbfbb342ec213a6b501a4f2c66828000000002f8c273222112029a0461800749612790c2e4f12754b01010617c443aa580808372e8002008325c00487549f580fa8340ec3eff89e722490d0000000400600009b083000ad80c0a118610278093a49e155fd6b6900001801ac14230c01749e02b406247ca9a00c012144320889a050230c003411bfbff007d44080d018091f2780b1e6d17320000104000005f2000100000000242b4018081f00842a0e08066810ce65007600801c1800800000909a0a008c348000018217c040445680301020052030d2964e803ea3b030012a683042f081845e0800c9042f023ebfc0a0063085e31801966a045e3188bc001966b8ff6dfc060bc072495108068182aded01822c4119662962de2cc02801a00c2dbc4a6800c0000000001c95d062201f2680505e10000004040000000080034004000008c0028006c00ad405983428000361800b3204401a00000000517e832010840845680c40f808b452ca8fa0185020000060150340088033a5079e0840006028e78d000440192a6830a200401a00c014680031468064846979e04a00da7f0a032c05a401f082f80219d100184f8e8ee6afe53a7f695eafeec066001e8080c s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_x_6:=toC16 s35_d_6
theorem s35_n_6:77=s35_d_6.length:=by decide +kernel
def s35_d_7:=rdLv WT 1024 108 [] 0xcec732571f8c4e65e08e09b0fc66f82f8c4de4f0ae09e19b1f8c4ce4b8ab08f5911783d168af3a3e12f8dec5e3f3158fc0fc04d3cb707e03525f0d78fcc0ef60697cc4e2f9a38fcc463f05f7d27f27d87c678c18fec0f7620be7d0d2e901c7e2a31bceac7b330d97981bd82f4346fbed0b70fc2b742bc3f109d0bb0fddb42f922c77307217ba476313d979817c1a37df514be22b1bc83c7b6171f981decb127ce9c7b6131dcc1fa2612fa82fb28fb620a5e2438be2ee82e881c14ba1ea07e30d5829e81f310b93c8cc4f607bd0b087e2371d845b65750d0b6307f0984afa1252f0e8c5f1a31ec63c45e128296c608bea0beca3f028df427a5e25f8be4ee3d9658fcc1e379a98fcc163db03bd9c2fb947e2d71ef2505d0834bca0fc601388056
theorem s35_l_7:LV s35_T 7 s35_d_7:=mkL s35_x_6 s35_d_7 64 128 7811 0 0x2f804030b0219d4160030a016182587400218ab096000000000000408000204000200400445a0080000000070c0280580c8005f38ea9bc232b6ada12b0a588c218e85620fe465640204922222489aa36691296361b44f3600d29bc36428000100cd0276a0977c03b00b7e0025e8a03b0a86b0680c00000000052c441a0015b68604200000000e84b0015610c000081000044010000200222d0000e4b56800018000000220008002d4ac978000460585625e4600000330a5b4043ffb2da2be43f77f21fe4263e46fc766efe7004033409da81167c237e03b0ddfc097e068577e8a03b0a86b0693004285904c030b00219cd400593cb185922449ad4002c32feaf4622b1058223012e5d278001600006000000000000282023340935a802cc1aa560d159914218b334a5602ba0030000000004b534000c0000834146c4327400597e9006c004d24f28d2c9e68003bfd5e6eb69224444449ad4691cc2bbb537112490080d14000d89a56496a004cc1a1195b34093590006a9580166450862cc2a12c1a415e001d09612790c0502bc30ab24f0249605d04f0a005786016b204727800e84b02d045893c8605000d80159001a02cbc06c5600340004d82860400000040000000100004408040080d000862cc019bf80281b1a01d6340866b2000d014bd14036694ac00d029bc004010601437800c02880001868000000000041bc0ea9bc00004001060273780e92c537802020c0197ab8de0300406f00c1fc95378000c297808300a737800000c00000004b020600802000000002004004444040001000040000002044440a00000340000c00000080000000020810011111100009a000000203046c83cfc06833f296000034501b00d0a981a0858608592cfe45f1d7e50bd4cb124922cfc15f847c1d1459fdb2750fa8bd0036f006fc3a4b0e6431d12600a4618466ab79980924b4a2c00808309bce8a600738095d001823793493ca34b279a0003bd5e1aded123c7f5ac9e35b88ef2097be469f9d14b7134fc449245001f0d2ce0361aafe4e6a00cbf029997e013f024d286c911f34a9e8258ba0007060a8f01800000000000008d2964b40ea1b03008345326802ef254040c8427579e1195b56d095a87118431d0ac53c8c0016fb309244444910ed1ccb57f1b0f59d3cd80731a99099e8e50d904015d001800000000096a68001800002407452c00000c00000000004b0001d5e7fe6d02053e02afc99436035cc324742b6d0c084000000007425800ab09000406082f2001a2805e010b0001a0116f00291861198dbce92c3990c01330445a5160040a0c401c9bc04ae800c14de016d00cb68128fe41244893a1458853428feaf06524fadc44111d204142c0000600000044000000a0808c02cad4388c21902d58aff9195a8058812488889224510f40a5953400c00a40c84e2028d2c904856800c004393c08b203e446857793c00c002695de0736048d00eb0246811b50000498340291860961d0008622220005580000000090ad0060217c82021084934154feffc0665e0cf900922340288c30208d2119078ab022c2be600e08066813b206aa60015f3bfa28e007607012c04003830010000011a000037c8001800029a00180000024f80204000000029a000c20f038002694bd5000363403ac091a046c800000003f0010000110200805034000c337f014717b403ada04335939da089bf9d00b1b4304b2680043111564d001000380230000100100004408020140d0003083c8010433990045f2605f286f55986a802f9b0d007986808da80003498297a2806c2a1ac00d008061604339a80b00182694b22b406f832b60c13be40410392a40c8086be25f445890286827c1959e00300233e4014f87f0060e5c9cc0801af93139c06b992030a4618008004f80230007425800ab086a0004f545932faaf87f02f6904c03cda5c4c043399074ddca17f463ffbd2331215a00c002080848410842249080820424e800a230c00814d0000200020000be0e003005004033408d900e0d015de036150d60080000030d0000400000000000603a29600008100060000000100100004408d0000000960e85005e18207c8108422013be10f810842249500fa1d963340939a80043e029834507624034a58340057460020000020080020020000881002041a107600020f02fa00081d18008000020081980a001b002b501660007768ea00d8ac0d0040d82861a000000000000003a8bda183192c9a0219ff0000000000083c000801000040012801a000619bf803a296070000020002003800000c02004000001000008111100510c694b20001867c8120052065c902084e20242b401913fa22c087e7851604041891f20a7e78030281c3401d6340866b500498001f4500d9a52b00340100100009f000180258ba000600cdfc800000c07452c000c0000000000a260000000000df0004000818337f00002faafcf17b4032cea963930060e29ea29ff991070ba29ffde9d3166200305d000401001041c003020f00 s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_x_7:=toC16 s35_d_7
theorem s35_n_7:108=s35_d_7.length:=by decide +kernel
def s35_d_8:=rdLv WT 1024 18 [] 0x88fd817c547760fcc22f808fc1a37be8fc3fe3f505f651f9147eb11f8146fa11f8947e3d1ecc0271026
theorem s35_l_8:LV s35_T 8 s35_d_8:=mkL s35_x_7 s35_d_8 64 128 1390 0 0x1be0080616048bfa82c0061431ff2d4078bf85a83c38716a98391bfa2c021ed96d4df71f83f90f223f1b3f307e3cfc0bcc1fc1df98ff8dfd0b087b68f283fd5f2ee0f39253167e40fc3f416afa13e5847fd51e196d00dc955f20f52da048ff924efd53381024e8503830f100019e026beb3f2f1079c2c67cbdc7c17bf58fcebf32fc739ca61619e24fc33f9782c07bfc622c007820b2b7e30fc46330e1c20f7f083c70a616079dcaf94f9772d2c000d7b60b0003d1d6d90d7e533812732d93b9abd397097f9630097c0f24d641f75f0a2307809f8965eb752eb03c84bfd51f583cef9c929843f24eee4b739703c8039fd51e01801f1c01ea1cff5877cd1f214fd5338006140b68065b40867352982c8127410e1c5a85ffc5a83c384c2ed72c0c7b65b4e7a798f6cb13259367c9a7e4924922fc817e4933bddf3b967fa18f6d1e54f1afcbb83c8bd38f384ce3aa5b9ebf84d4a68f0cb6806e1320f52da04339a813d2c35f00107e4ca70581efecb69cf5ff3dfd81612492492990e1c5e87bc5e83c38bdc797a75727fe01939810ce6a067c1300c290e996b27f4d427fe4d41e1c1328e2f100dda046bfa9ced71351f21afe7587c01f949cfa5926a0d7f0d1e45da7ceee41e64fee7c8ee26ae589d5d36bfa96ff0dcdbfc26a53478064e65c2641e043399380013e9aadfe05be4c51c5e201bb40927f51a447cba624e852cfaea5e932127f547e931f390796bfb8e9706ff963ada049ac9ced39c437fd748981ea59f5d4bd739ce41bfea8fd2603c7571ffe018e4d4b0e4cea3ffc9aa3c30700f50fffad483c7039329ffe00207a6 s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_x_8:=toC16 s35_d_8
theorem s35_n_8:18=s35_d_8.length:=by decide +kernel
def s35_d_9:=rdLv WT 1024 1 [] 0x6011025
theorem s35_l_9:LV s35_T 9 s35_d_9:=mkL s35_x_8 s35_d_9 64 32 40 0 0x1dddc01739ce41dddddddc23cee0f s35_cfg s35_l_8 s35_n_8 rfl (by decide +kernel)
theorem s35_L:LowN true R5 s35_T 10:=lowSearch s35_B s35_l_9 (by decide +kernel)

def s36_T:=0xeee2ece0eee2ece0
def s36_E:=[(0,4,5),(1,4,6),(2,1,5),(3,2,10),(4,1,17)]
theorem s36_B:baseOK s36_T R5 s36_E=true:=by decide +kernel
def s36_Z:=[(0xf0f0f0f,4,[3,0,4,1],false),(0xaaaaaaaa,4,[2,3,4,1],false),(0xff00ff,4,[2,0,4,1],false),(0xffff0000,4,[0,1,2,3],false),(0xffff,4,[1,2,0,3],false)]
theorem s36_Z_ok:∀ p∈s36_Z,SliceProp true R5 s36_T p:=zC (mS s36_B s19_B s19_L 0 (by decide +kernel)) (zC (mS s36_B s24_B s24_L 1 (by decide +kernel)) (zC (mS s36_B s1_B s1_L 0 (by decide +kernel)) (zC (mS s36_B s25_B s25_L 16 (by decide +kernel)) (zC (mS s36_B s29_B s29_L 0 (by decide +kernel)) (z0)))))
def s36_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s36_t:Tabs:=(s36_C.map (mkCut true s36_Z),[],[[]],[5,6,7,10,11,13,14,15,17,21,22,23,25,26,27,29,30,31],[0,1,2,3,4,8,9,12,16,18,19,20,24,28])
theorem s36_cfg:DC R5 s36_T s36_E s36_t 5 5 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff [32,64,128,1024,2048,8192,16384,32768,131072,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648] [1,2,4,8,16,256,512,4096,65536,262144,524288,1048576,16777216,268435456]:=mkD s36_t s36_B s36_Z_ok rfl (by decide +kernel)
def s36_d_4:=rdLv WT 1024 2 [] 0x44256300883d5
theorem s36_l_4:LV s36_T 4 s36_d_4:=mkL [] s36_d_4 8 2 0 0 0x0 s36_cfg (LevelN_nil true s36_T 3) rfl rfl (by decide +kernel)
def s36_x_4:=toC16 s36_d_4
theorem s36_n_4:2=s36_d_4.length:=by decide +kernel
def s36_d_5:=rdLv WT 1024 1 [] 0x6011025
theorem s36_l_5:LV s36_T 5 s36_d_5:=mkL s36_x_4 s36_d_5 8 2 12 0 0x54cb70c7d s36_cfg s36_l_4 s36_n_4 rfl (by decide +kernel)
theorem s36_L:LowN true R5 s36_T 6:=lowSearch s36_B s36_l_5 (by decide +kernel)

def s37_T:=0x3aa03aa03aa03aa
def s37_E:=[(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem s37_B:baseOK s37_T R4 s37_E=true:=by decide +kernel
def s37_Z:=[(0xf0f,3,[0,3,1],false)]
theorem s37_Z_ok:∀ p∈s37_Z,SliceProp true R4 s37_T p:=zC (mS s37_B s2_B s2_L 0 (by decide +kernel)) (z0)
def s37_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s37_t:Tabs:=(s37_C.map (mkCut true s37_Z),[],[[]],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
theorem s37_cfg:DC R4 s37_T s37_E s37_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [2,8,32,128,256,512] [1,4,16,64,1024,2048,4096,8192,16384,32768]:=mkD s37_t s37_B s37_Z_ok rfl (by decide +kernel)
def s37_d_3:=rdLv WT 1024 1 [] 0x11024
theorem s37_l_3:LV s37_T 3 s37_d_3:=mkL [] s37_d_3 2 2 1 0 0x0 s37_cfg (LevelN_nil true s37_T 2) rfl rfl (by decide +kernel)
theorem s37_L:LowN true R4 s37_T 4:=lowSearch s37_B s37_l_3 (by decide +kernel)

def stop_T:=0x5f4e5c4c5b4ab8a8
def stop_E:=[(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,1,17),(5,2,34)]
theorem stop_B:baseOK stop_T R6 stop_E=true:=by decide +kernel
def stop_Z:=[(0x22002200220022,4,[4,5,2],false),(0xc000c000c000c000,4,[4,5,0],false),(0xc0000000c0,3,[0,5],false),(0xf0f00000f0f0,6,[3,1,0,5],false),(0x55555555,6,[2,4,3,1],false),(0xcc000000cc000000,4,[5,0,2],false),(0x33333333,6,[3,0,2,4],false),(0xcc00cc00cc00cc,6,[5,4,0,2],false),(0xffff0000,6,[3,1,0,2],false),(0xf0f0f0f0f0f0f0f,6,[4,1,0,5,3],false),(0xc000c000,3,[0,4],false),(0x50505050,3,[4,3,1],false),(0x3333333300000000,5,[3,4,0,2],false),(0x5555000055550000,4,[3,1,2,5],false),(0xf0f0f0f0,6,[3,1,0,4],false),(0x5500550055005500,6,[5,2,4,1],false),(0xaa00aa,4,[1,2,4],false),(0xcc000000,3,[0,2],false),(0x22002200,3,[2,4],false),(0xcc00cc00cc00cc00,6,[5,4,0,2],false),(0x3030303030303030,4,[3,4,5,0],false),(0x303000003030,3,[3,0,5],false),(0xffff0000ffff,9,[1,3,2,0,5],false),(0x505050505050505,4,[5,3,4,1],false),(0xcc000000cc0000,4,[5,0,2],false),(0x505000005050000,3,[5,3,1],false),(0x33330000,3,[3,0,2],false),(0x55550000,3,[2,3,1],false),(0xff00ff00ff00ff,10,[1,4,5,0,2],false),(0xc0000000c000,3,[0,5],false),(0xffff0000ffff0000,7,[3,1,5,0,2],false),(0xff00ff00ff00ff00,10,[1,4,5,2,0],false),(0xffffffff,10,[3,1,0,2,4],false),(0xff000000ff00,7,[1,2,0,5],false),(0xaa000000aa,3,[1,2,5],false),(0x3333000000000000,3,[3,0,2],false),(0x555500005555,4,[5,2,3,1],false),(0xc000c0,3,[0,4],false),(0x505000005050,3,[5,3,1],false),(0x500050005000500,3,[5,4,1],false),(0xff000000ff,6,[1,0,2,5],false),(0xf000f000f000f,4,[0,1,5,4],false)]
theorem stop_Z_ok:∀ p∈stop_Z,SliceProp true R6 stop_T p:=zC (mS stop_B s31_B s31_L 1 (by decide +kernel)) (zC (mS stop_B s30_B s30_L 14 (by decide +kernel)) (zC (mS stop_B s3_B s3_L 6 (by decide +kernel)) (zC (mS stop_B s6_B s6_L 4 (by decide +kernel)) (zC (mS stop_B s8_B s8_L 0 (by decide +kernel)) (zC (mS stop_B s12_B s12_L 26 (by decide +kernel)) (zC (mS stop_B s11_B s11_L 0 (by decide +kernel)) (zC (mS stop_B s32_B s32_L 2 (by decide +kernel)) (zC (mS stop_B s6_B s6_L 16 (by decide +kernel)) (zC (mS stop_B s36_B s36_L 0 (by decide +kernel)) (zC (mS stop_B s3_B s3_L 14 (by decide +kernel)) (zC (mS stop_B s0_B s0_L 4 (by decide +kernel)) (zC (mS stop_B s18_B s18_L 32 (by decide +kernel)) (zC (mS stop_B s25_B s25_L 16 (by decide +kernel)) (zC (mS stop_B s6_B s6_L 4 (by decide +kernel)) (zC (mS stop_B s34_B s34_L 8 (by decide +kernel)) (zC (mS stop_B s12_B s12_L 1 (by decide +kernel)) (zC (mS stop_B s3_B s3_L 26 (by decide +kernel)) (zC (mS stop_B s3_B s3_L 9 (by decide +kernel)) (zC (mS stop_B s32_B s32_L 10 (by decide +kernel)) (zC (mS stop_B s37_B s37_L 4 (by decide +kernel)) (zC (mS stop_B s2_B s2_L 4 (by decide +kernel)) (zC (mS stop_B s23_B s23_L 0 (by decide +kernel)) (zC (mS stop_B s19_B s19_L 0 (by decide +kernel)) (zC (mS stop_B s12_B s12_L 18 (by decide +kernel)) (zC (mS stop_B s0_B s0_L 16 (by decide +kernel)) (zC (mS stop_B s2_B s2_L 16 (by decide +kernel)) (zC (mS stop_B s0_B s0_L 16 (by decide +kernel)) (zC (mS stop_B s33_B s33_L 0 (by decide +kernel)) (zC (mS stop_B s3_B s3_L 14 (by decide +kernel)) (zC (mS stop_B s28_B s28_L 16 (by decide +kernel)) (zC (mS stop_B s35_B s35_L 8 (by decide +kernel)) (zC (mS stop_B s16_B s16_L 0 (by decide +kernel)) (zC (mS stop_B s21_B s21_L 8 (by decide +kernel)) (zC (mS stop_B s2_B s2_L 1 (by decide +kernel)) (zC (mS stop_B s2_B s2_L 48 (by decide +kernel)) (zC (mS stop_B s19_B s19_L 0 (by decide +kernel)) (zC (mS stop_B s3_B s3_L 6 (by decide +kernel)) (zC (mS stop_B s0_B s0_L 4 (by decide +kernel)) (zC (mS stop_B s0_B s0_L 8 (by decide +kernel)) (zC (mS stop_B s20_B s20_L 0 (by decide +kernel)) (zC (mS stop_B s29_B s29_L 0 (by decide +kernel)) (z0))))))))))))))))))))))))))))))))))))))))))
def stop_C:=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(3,[(2,1,2)]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[(2,0,3)]),(23,[]),(24,[]),(25,[]),(26,[]),(22,[(0,0,3)]),(27,[]),(28,[]),(28,[(0,3,4),(2,0,5)]),(29,[]),(30,[(2,1,3)]),(22,[(0,2,3),(2,0,5)]),(22,[(2,2,3)]),(22,[]),(31,[]),(31,[(1,1,4),(0,3,5)]),(22,[(0,2,3)]),(22,[(2,0,3),(2,2,5)]),(28,[(2,0,3),(2,4,5)]),(32,[]),(28,[(3,3,4)]),(32,[(1,1,2)]),(28,[(1,3,4)]),(28,[(2,0,4),(1,1,5)]),(31,[(2,0,3),(1,1,5)]),(22,[(3,0,2)]),(33,[]),(28,[(1,1,3)]),(28,[(1,1,4),(0,3,5),(2,0,6)]),(28,[(0,0,4)]),(31,[(2,0,4),(2,3,5)]),(22,[(1,0,3)]),(32,[(3,2,3)]),(15,[(3,0,3)]),(28,[(0,0,3),(2,4,5)]),(31,[(1,1,3),(3,4,5)]),(34,[]),(32,[(3,1,3),(1,2,5)]),(28,[(1,1,4)]),(22,[(0,0,3),(2,2,5)]),(32,[(3,1,3)]),(28,[(2,3,4)]),(14,[(2,1,2)]),(28,[(1,1,4),(3,3,5)]),(28,[(2,3,4),(1,2,5)]),(31,[(2,0,3),(1,0,4),(1,1,5)]),(22,[(2,2,3),(2,0,5)]),(32,[(1,1,3)]),(31,[(2,0,3),(1,0,4)]),(32,[(2,1,2),(1,1,3)]),(31,[(1,0,4),(0,3,5)]),(31,[(0,0,3),(1,4,5)]),(31,[(0,3,4),(2,0,5)]),(31,[(2,0,1)]),(32,[(1,1,4)]),(22,[(0,0,2)]),(28,[(2,0,3)]),(28,[(0,3,4),(1,0,5)]),(35,[]),(31,[(2,3,4)]),(31,[(0,0,3)]),(22,[(2,0,3),(0,2,3)]),(15,[(1,1,2)]),(32,[(1,3,4)]),(31,[(2,0,1),(0,3,4)]),(31,[(2,3,4),(1,1,5)]),(31,[(0,0,3),(3,1,4)]),(31,[(2,0,4),(1,1,3)]),(31,[(0,0,4),(1,1,3)]),(28,[(3,1,3)]),(32,[(1,1,4),(0,2,3)]),(32,[(2,1,2),(2,3,5)]),(32,[(2,1,2),(1,3,4)]),(32,[(0,1,2),(1,3,4)]),(32,[(1,1,3),(3,2,5)]),(32,[(3,1,3),(0,2,3)]),(32,[(3,2,3),(1,4,5)]),(31,[(1,1,4),(3,3,5)]),(32,[(1,1,4),(3,2,3)]),(36,[]),(32,[(0,2,3)]),(28,[(3,1,4)]),(31,[(2,0,1),(1,4,5)]),(32,[(0,2,3),(1,1,5)]),(31,[(2,0,3),(1,4,5)]),(31,[(1,3,4)]),(32,[(3,1,2)]),(32,[(1,1,2),(0,3,5)]),(28,[(3,1,3),(2,4,5)]),(31,[(3,0,4),(2,3,5)]),(31,[(2,0,4),(1,1,3),(3,5,6)]),(31,[(2,0,3),(0,3,4),(1,5,6)]),(32,[(2,1,2)]),(32,[(1,2,4)]),(32,[(1,2,3)]),(32,[(0,1,3)]),(32,[(3,1,3),(2,2,5)]),(31,[(0,3,4),(1,0,5)]),(32,[(2,1,2),(1,1,4)]),(28,[(2,0,3),(1,1,4),(3,5,6)]),(31,[(2,0,3),(3,1,4),(1,5,6)]),(31,[(0,0,4),(1,1,3),(3,5,6)]),(32,[(2,2,3)]),(32,[(2,3,4)]),(32,[(0,1,2)]),(28,[(1,1,4),(0,3,5)]),(31,[(2,0,4),(1,3,5)]),(28,[(2,0,3),(1,1,4)]),(31,[(2,0,4),(1,1,5)]),(31,[(1,0,4),(3,2,5)]),(22,[(0,2,3),(1,0,5)]),(28,[(0,0,3),(1,1,4)]),(31,[(2,0,1),(1,0,4)]),(32,[(0,1,2),(2,3,5)]),(28,[(0,0,3),(1,1,4),(3,5,6)]),(31,[(2,0,4),(1,3,5),(3,2,6)]),(31,[(0,3,4)]),(31,[(3,0,4)]),(31,[(1,0,4)]),(31,[(3,1,4)]),(31,[(2,0,4)]),(31,[(0,0,4)]),(31,[(3,3,4)]),(31,[(2,0,3)]),(31,[(1,1,3)]),(32,[(2,1,3),(1,2,5)]),(32,[(1,2,4),(0,3,5)]),(32,[(1,3,4),(3,1,5)]),(31,[(1,1,3),(0,4,5)]),(28,[(3,3,4),(1,1,5)]),(31,[(1,0,3),(0,3,4)]),(31,[(0,0,4),(3,1,3)]),(31,[(2,0,4),(3,1,3)]),(31,[(2,0,3),(0,3,4)]),(31,[(1,1,3),(0,3,4)]),(31,[(1,0,1),(0,3,4)]),(31,[(2,0,3),(3,1,4)]),(31,[(2,0,3),(1,1,5),(0,3,4)]),(31,[(1,0,3),(3,2,5),(0,3,4)]),(32,[(2,1,4)]),(32,[(2,1,3)]),(15,[(1,2,3)]),(32,[(2,2,4)]),(32,[(1,1,2),(1,1,4)]),(22,[(1,0,3),(3,4,5)]),(28,[(2,0,4),(1,3,5)]),(31,[(0,0,3),(1,0,3),(3,5,6)]),(31,[(0,3,4),(1,3,4),(3,5,6)]),(31,[(2,0,1),(0,3,4),(1,3,5)]),(22,[(3,0,3)]),(28,[(2,0,1)]),(31,[(0,0,3),(1,0,3)]),(31,[(3,3,4),(1,2,5)]),(31,[(3,1,4),(1,3,5)]),(32,[(3,2,3),(2,3,4)]),(22,[(3,0,2),(2,3,5)]),(31,[(3,1,4),(2,3,5)]),(28,[(1,1,3),(0,4,5)]),(31,[(0,0,3),(1,1,5)]),(31,[(0,3,4),(1,3,4)]),(32,[(3,1,3),(3,2,3)]),(31,[(0,3,4),(1,1,5)]),(31,[(3,0,4),(1,1,5)]),(31,[(2,0,1),(1,3,5)]),(31,[(2,0,1),(2,3,5)]),(31,[(3,0,4),(1,3,5)]),(31,[(1,0,1),(2,0,4)]),(31,[(1,0,3),(2,0,4)]),(31,[(1,0,4),(3,1,5)]),(31,[(1,0,4),(3,3,5)]),(31,[(0,0,4),(1,1,5)]),(31,[(0,0,4),(1,3,5)]),(31,[(0,0,4),(2,3,5)]),(31,[(0,3,4),(2,0,5),(1,1,3)]),(31,[(1,1,3),(0,4,5),(2,0,6)]),(32,[(2,2,4),(2,3,5)]),(31,[(1,0,3),(3,4,5)]),(32,[(1,3,4),(3,2,5)]),(32,[(2,1,4),(2,3,5)]),(22,[(0,0,3),(2,0,3)]),(28,[(2,0,4),(0,3,4),(1,5,6)]),(6,[(0,2,3)]),(32,[(1,1,2),(2,1,3)]),(28,[(0,0,4),(3,1,3)]),(32,[(0,1,3),(1,2,5)]),(28,[(2,0,1),(0,3,4)]),(32,[(3,1,2),(2,3,5)]),(32,[(1,1,4),(0,3,5)]),(22,[(3,0,2),(1,3,5)]),(28,[(1,1,4),(0,0,5)]),(31,[(1,1,3),(0,0,5)]),(32,[(1,1,4),(3,2,5)]),(31,[(2,0,1),(1,0,4),(3,2,6)]),(31,[(2,0,4),(1,0,1),(3,1,3)]),(31,[(1,0,3),(3,1,5),(2,0,4)]),(31,[(1,0,1),(0,3,4),(2,5,6)]),(31,[(1,0,1),(0,3,4),(3,4,5)]),(31,[(1,0,1),(3,3,5),(2,0,4)]),(31,[(3,1,3),(0,3,4),(2,0,6)]),(31,[(2,0,4),(1,1,5),(0,3,6)]),(31,[(2,0,1),(0,3,4),(2,3,5)]),(31,[(0,0,4),(1,1,5),(0,3,6)]),(31,[(2,0,4),(1,0,3),(2,3,5)]),(31,[(2,0,3),(1,0,4),(3,2,6)]),(37,[]),(28,[(2,0,4)]),(32,[(2,1,4),(1,2,5)]),(31,[(3,3,4),(2,0,5)]),(31,[(3,1,4),(2,0,5)]),(31,[(2,3,4),(3,3,4)]),(32,[(1,1,2),(2,3,5)]),(31,[(1,3,4),(2,3,4)]),(22,[(0,0,2),(3,3,5)]),(31,[(2,0,3),(3,0,3)]),(32,[(0,2,3),(2,3,4)]),(28,[(2,0,3),(1,1,4),(0,3,6)]),(31,[(0,3,4),(1,0,3),(2,0,5)]),(28,[(0,3,4),(1,0,5),(2,0,5)]),(31,[(3,0,3)]),(31,[(1,0,1)]),(31,[(1,0,3)]),(31,[(1,1,4)]),(31,[(3,1,3)]),(31,[(1,1,3),(2,3,4)]),(31,[(1,0,1),(2,3,4)]),(15,[(1,1,3),(3,0,4)]),(28,[(2,0,1),(1,3,5)]),(31,[(3,1,3),(2,3,4)]),(31,[(1,0,3),(3,1,5)]),(31,[(1,0,3),(3,2,5)]),(31,[(3,0,3),(1,4,5)]),(32,[(2,3,4),(1,1,5)]),(31,[(3,1,3),(1,4,5)]),(31,[(1,1,3),(3,1,3)]),(31,[(3,0,3),(1,1,5)]),(31,[(1,0,1),(3,4,5)]),(31,[(1,0,1),(3,1,3)]),(31,[(1,0,1),(0,3,5)]),(31,[(1,0,1),(3,3,5)]),(31,[(3,0,3),(2,3,4)]),(31,[(3,1,3),(0,3,4)]),(31,[(3,0,3),(0,3,4)]),(31,[(0,0,3),(0,3,4)]),(22,[(0,0,3),(1,0,3)]),(31,[(1,1,3),(1,4,5)]),(31,[(1,3,4),(3,1,5)]),(32,[(0,2,3),(2,1,5)]),(31,[(3,3,4),(1,1,5)]),(28,[(0,0,4),(1,3,5)]),(32,[(1,1,2),(2,1,4)]),(28,[(1,0,3),(0,4,5)]),(31,[(1,0,3),(2,3,4)]),(31,[(3,1,3),(3,4,5)]),(28,[(0,3,4),(1,0,5),(3,2,6)]),(28,[(0,3,4),(1,0,3),(3,5,6)]),(31,[(2,0,3),(1,1,5),(2,0,4)]),(31,[(1,0,3),(3,2,5),(2,3,4)]),(28,[(0,3,4),(2,0,5),(1,1,6)]),(31,[(1,0,1),(3,4,5),(2,3,6)]),(31,[(2,3,4),(1,0,1),(3,5,6)]),(28,[(0,3,4),(2,0,5),(1,1,4)]),(28,[(0,3,4),(1,3,4),(3,5,6)]),(31,[(2,0,1),(3,4,5),(2,3,6)]),(28,[(2,0,4),(3,1,3),(1,5,6)]),(38,[]),(39,[]),(28,[(3,0,3)]),(28,[(1,0,3)]),(28,[(0,0,3)]),(28,[(0,3,4)]),(28,[(0,3,4),(1,3,4)]),(32,[(1,2,4),(3,1,5)]),(28,[(2,0,4),(0,3,4)]),(28,[(1,0,4),(0,3,4)]),(32,[(0,1,3),(0,2,3)]),(22,[(3,0,2),(0,2,3)]),(28,[(1,0,1),(0,3,4)]),(32,[(2,1,4),(0,2,3)]),(28,[(1,1,4),(0,3,4)]),(32,[(0,1,2),(2,3,4)]),(32,[(1,2,3),(3,1,5)]),(28,[(2,0,3),(3,1,4)]),(32,[(2,1,3),(2,2,4)]),(28,[(2,0,4),(3,1,3)]),(32,[(2,1,2),(2,3,4)]),(32,[(0,1,3),(2,2,4)]),(28,[(0,0,3),(3,1,4)]),(28,[(1,0,4),(3,2,5),(0,3,4)]),(31,[(3,0,3),(0,3,4),(1,4,5)]),(22,[(0,0,3),(1,0,3),(3,5,6)]),(28,[(2,0,4),(1,1,5),(0,3,4)]),(31,[(1,0,1),(0,3,4),(2,0,6)]),(31,[(0,3,4),(2,0,5),(1,1,6)]),(31,[(2,3,4),(3,3,4),(1,5,6)]),(9,[(2,1,3)]),(32,[(2,2,3),(1,1,5)]),(28,[(2,0,3),(3,1,3)]),(31,[(2,0,4),(2,3,4)]),(28,[(2,0,3),(2,3,4)]),(31,[(2,0,4),(0,3,4)]),(28,[(0,3,4),(1,1,5)]),(31,[(0,0,4),(2,3,4)]),(28,[(2,0,3),(0,3,4)]),(28,[(1,0,3),(0,3,4)]),(28,[(1,1,3),(3,4,5)]),(28,[(2,3,4),(3,3,4)]),(28,[(2,0,3),(1,1,5)]),(22,[(2,0,3),(1,2,5)]),(31,[(1,0,3),(0,4,5)]),(28,[(3,1,3),(1,4,5)]),(28,[(1,0,3),(3,2,5)]),(31,[(2,0,1),(1,0,3)]),(28,[(2,0,3),(1,4,5)]),(28,[(2,0,1),(1,0,3)]),(22,[(0,0,2),(0,3,5)]),(31,[(1,0,1),(2,0,3)]),(28,[(1,0,3),(2,0,4)]),(32,[(2,1,3),(1,1,2),(1,4,5)]),(28,[(2,0,1),(0,3,4),(1,4,5)]),(31,[(2,0,1),(1,0,3),(3,2,6)]),(28,[(2,0,3),(1,0,4),(2,4,5)]),(28,[(1,1,4),(0,3,5),(1,0,6)]),(32,[(2,1,2),(1,3,4),(3,5,6)]),(28,[(2,0,3),(1,4,5),(3,2,6)]),(28,[(1,0,1),(0,3,4),(2,0,6)]),(28,[(2,0,4),(1,0,3),(1,1,5)]),(28,[(0,3,4),(1,0,4),(2,0,5)]),(28,[(0,0,3),(1,0,3),(3,5,6)]),(32,[(1,1,4),(3,2,5),(2,3,6)]),(32,[(0,1,2),(1,3,4),(3,5,6)]),(28,[(0,0,3),(1,1,4),(0,3,6)]),(31,[(2,3,4),(3,3,4),(1,2,6)]),(28,[(1,0,1),(0,3,4),(2,5,6)]),(32,[(0,2,3),(1,1,4),(3,5,6)]),(32,[(3,2,3),(1,1,4),(3,5,6)]),(40,[]),(4,[(0,1,3)]),(9,[(2,0,1)]),(31,[(0,0,3),(3,4,5)]),(31,[(2,0,1),(0,3,5)]),(32,[(3,2,3),(1,1,5)]),(31,[(2,0,3),(3,4,5)]),(28,[(0,0,3),(1,4,5)]),(28,[(0,0,4),(1,0,4)]),(28,[(3,0,3),(2,4,5)]),(31,[(1,1,4),(0,0,5)]),(31,[(2,0,3),(2,1,5)]),(31,[(1,3,4),(0,0,5)]),(22,[(2,0,3),(3,0,3)]),(32,[(1,1,2),(1,1,3)]),(28,[(3,0,3),(1,1,5)]),(31,[(2,0,1),(3,3,5)]),(32,[(2,1,3),(1,4,5)]),(31,[(2,3,4),(2,0,5)]),(28,[(3,0,3),(1,4,5)]),(31,[(0,0,3),(2,0,3)]),(28,[(1,0,1),(2,0,3)]),(31,[(2,0,3),(2,0,4)]),(28,[(1,0,3),(3,4,5)]),(31,[(2,0,1),(2,0,4)]),(32,[(2,2,4),(1,1,5)]),(28,[(2,0,3),(1,0,4)]),(22,[(0,2,3),(2,2,3)]),(28,[(2,0,1),(2,4,5)]),(28,[(1,0,3),(3,1,5)]),(32,[(2,3,4),(1,2,5)]),(28,[(2,0,1),(1,4,5)]),(28,[(0,0,3),(1,1,5)]),(31,[(2,0,1),(3,4,5)]),(31,[(3,1,3),(2,0,5)]),(32,[(2,1,4),(2,2,3)]),(28,[(0,0,4),(1,1,5)]),(28,[(2,0,3),(1,0,4),(3,1,6)]),(31,[(2,0,4),(1,0,3),(3,5,6)]),(31,[(2,0,4),(1,0,1),(3,5,6)]),(31,[(2,0,4),(2,3,5),(2,0,6)]),(31,[(2,0,4),(2,0,3),(2,3,5)]),(28,[(1,0,1),(3,4,5),(2,0,3)]),(31,[(2,0,1),(3,4,5),(1,3,6)]),(28,[(2,0,3),(1,1,5),(0,4,6)]),(28,[(2,0,3),(1,0,1),(3,1,4)]),(28,[(0,0,4),(1,0,4),(3,5,6)]),(28,[(2,0,1),(0,3,4),(2,4,5)]),(31,[(2,0,1),(1,3,5),(2,0,4)]),(31,[(1,0,3),(3,2,5),(3,4,6)]),(28,[(3,1,4),(0,3,4),(2,0,6)]),(31,[(1,0,3),(3,2,5),(0,4,6)]),(31,[(3,0,3),(0,3,4),(2,0,6)]),(28,[(0,0,3),(1,1,5),(0,4,6)]),(31,[(2,3,4),(3,0,3),(2,0,5)]),(28,[(1,0,3),(3,2,5),(0,3,4)]),(28,[(1,0,1),(0,3,4),(3,3,5)]),(31,[(0,0,3),(1,0,3),(3,4,5)]),(31,[(2,0,3),(3,4,5),(1,1,6)]),(28,[(1,0,1)]),(28,[(3,0,4)]),(33,[(2,1,2)]),(28,[(1,0,4)]),(15,[(1,1,3)]),(28,[(3,0,4),(1,3,5)]),(28,[(3,0,4),(3,3,4)]),(28,[(0,0,3),(1,0,3)]),(28,[(1,0,4),(3,3,5)]),(28,[(1,0,4),(3,1,5)]),(28,[(3,1,4),(1,3,5)]),(28,[(1,1,4),(3,1,4)]),(28,[(2,0,1),(2,3,5)]),(28,[(1,0,1),(3,4,5)]),(28,[(0,3,4),(3,3,4)]),(28,[(1,0,1),(0,4,5)]),(28,[(1,0,1),(3,1,4)]),(28,[(1,0,1),(3,3,5)]),(28,[(3,0,4),(1,1,5)]),(28,[(0,0,4),(0,3,4)]),(28,[(2,0,4),(3,0,4)]),(28,[(2,0,4),(2,1,5)]),(28,[(2,0,4),(2,3,5)]),(28,[(1,0,4),(3,2,5)]),(28,[(3,0,4),(0,3,4)]),(28,[(3,1,4),(0,3,4)]),(28,[(1,3,4),(3,3,4)]),(28,[(0,0,4),(2,3,5)]),(28,[(1,1,3),(1,4,5)]),(28,[(1,3,4),(3,1,5)]),(28,[(2,3,4),(2,0,5)]),(28,[(2,3,4),(1,1,5)]),(28,[(3,1,3),(2,0,5)]),(28,[(3,1,4),(3,3,4)]),(28,[(1,1,4),(3,3,4)]),(28,[(1,1,3),(2,4,5)]),(28,[(1,0,1),(3,3,4)]),(28,[(1,0,4),(3,3,4)]),(28,[(2,0,3),(3,0,3)]),(28,[(2,0,4),(2,0,3),(1,1,5)]),(28,[(3,0,4),(0,3,4),(1,3,5)]),(28,[(2,0,3),(3,1,3),(2,4,5)]),(28,[(1,0,1),(0,3,4),(2,0,3)]),(28,[(2,0,3),(1,1,5),(0,3,4)]),(28,[(0,3,4),(1,1,4),(3,5,6)]),(28,[(2,3,4),(3,3,4),(1,5,6)]),(28,[(1,0,4),(3,2,5),(3,3,4)]),(28,[(3,3,4),(1,0,1),(3,5,6)]),(31,[(1,1,4),(0,3,5),(1,0,6)]),(31,[(1,1,4),(0,3,5),(2,0,6)]),(28,[(0,3,4),(2,0,5),(1,3,4)]),(28,[(2,0,1),(3,3,5),(2,4,6)]),(28,[(2,0,3),(1,0,4),(0,3,4)]),(31,[(2,0,4),(1,0,3),(0,3,4)]),(31,[(2,0,3),(1,0,1),(1,4,5)]),(28,[(1,0,1),(3,3,5),(2,4,6)]),(31,[(2,0,3),(0,3,4),(2,0,4)]),(31,[(2,0,4),(1,0,1),(2,3,4)]),(31,[(2,0,4),(1,0,3),(2,3,4)]),(31,[(2,0,1),(0,3,4),(2,0,4)]),(31,[(1,0,1),(0,3,4),(2,0,4)]),(28,[(0,3,4),(2,0,5),(1,1,5)]),(28,[(0,3,4),(1,0,5),(3,3,4)]),(31,[(1,0,3),(3,4,5),(0,3,4)]),(41,[]),(28,[(1,0,4),(0,3,5)]),(28,[(2,0,3),(0,4,5)]),(28,[(3,1,3),(1,3,4)]),(28,[(2,0,1),(0,4,5)]),(28,[(1,1,3),(0,0,5)]),(22,[(2,0,3),(2,2,3)]),(28,[(1,3,4),(0,0,5)]),(28,[(1,1,3),(2,3,4)]),(28,[(0,0,4),(2,0,4)]),(28,[(2,0,3),(2,0,4)]),(32,[(1,1,3),(0,3,4)]),(28,[(1,0,1),(0,3,5)]),(28,[(3,1,3),(3,4,5)]),(28,[(0,3,4),(2,3,4)]),(28,[(2,0,1),(2,0,3)]),(28,[(2,0,3),(3,4,5)]),(28,[(3,0,4),(2,3,5)]),(28,[(3,3,4),(2,0,5)]),(28,[(1,1,3),(0,3,4)]),(28,[(1,3,4),(2,3,4)]),(28,[(3,1,4),(2,3,5)]),(28,[(2,0,1),(3,3,5)]),(28,[(1,1,3),(3,1,3)]),(28,[(3,1,4),(2,0,5)]),(28,[(2,0,1),(3,4,5)]),(28,[(3,1,3),(3,3,4)]),(28,[(3,1,3),(0,4,5)]),(28,[(1,0,1),(0,3,5),(2,4,6)]),(28,[(0,3,4),(2,4,5),(1,1,6)]),(28,[(1,0,4),(3,2,5),(0,3,6)]),(28,[(1,0,4),(3,2,5),(3,3,6)]),(22,[(3,0,2),(0,2,3),(1,5,6)]),(28,[(3,1,4),(2,3,5),(1,2,6)]),(28,[(1,1,4),(0,3,5),(3,3,5)]),(28,[(2,0,1),(1,4,5),(0,3,6)]),(28,[(2,0,1),(2,4,5),(2,3,6)]),(28,[(3,3,4),(3,0,4),(2,0,5)]),(31,[(2,0,4),(0,3,4),(2,3,5)]),(28,[(2,0,1),(1,4,5),(2,0,3)]),(28,[(2,0,3),(2,4,5),(2,0,6)]),(28,[(2,0,3),(1,0,1),(3,5,6)]),(22,[(2,0,3),(2,2,5),(2,0,6)]),(28,[(2,0,3),(2,4,5),(2,0,4)]),(28,[(2,0,3),(3,4,5),(1,1,6)]),(28,[(3,1,3),(3,4,5),(1,2,6)]),(31,[(2,0,4),(1,1,5),(0,3,4)]),(28,[(2,3,4),(1,2,5),(3,3,4)]),(28,[(2,3,4),(1,1,3),(1,2,5)]),(28,[(2,0,3),(1,0,4),(0,4,5)]),(28,[(2,0,3),(1,0,4),(3,5,6)]),(28,[(0,3,4),(1,1,4),(3,3,4)]),(28,[(3,0,4),(2,3,5),(3,3,4)]),(28,[(0,3,4),(1,1,5),(3,3,4)]),(28,[(1,0,1),(0,3,5),(3,3,4)]),(31,[(2,3,4),(1,1,3),(3,5,6)]),(28,[(3,3,4),(1,1,4),(3,5,6)]),(31,[(3,1,4),(2,3,5),(2,0,6)]),(28,[(3,1,3),(2,4,5),(2,0,6)]),(28,[(2,0,1),(3,3,5),(1,4,6)]),(28,[(0,0,4),(1,1,5),(0,3,6)]),(28,[(3,0,4),(0,3,4),(2,0,6)])]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[],[[]],[3,5,7,11,12,13,15,17,19,22,24,25,27,28,30,34,35,38,42,43,44,46,49,50,51,54,56,57,58,59,60,62],[0,1,2,4,6,8,9,10,14,16,18,20,21,23,26,29,31,32,33,36,37,39,40,41,45,47,48,52,53,55,61,63])
theorem stop_cfg:DC R6 stop_T stop_E stop_t 543 543 4294967295 32 32 4294967296 0x100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff [8,32,128,2048,4096,8192,32768,131072,524288,4194304,16777216,33554432,134217728,268435456,1073741824,17179869184,34359738368,274877906944,4398046511104,8796093022208,17592186044416,70368744177664,562949953421312,1125899906842624,2251799813685248,18014398509481984,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,4611686018427387904] [1,2,4,16,64,256,512,1024,16384,65536,262144,1048576,2097152,8388608,67108864,536870912,2147483648,4294967296,8589934592,68719476736,137438953472,549755813888,1099511627776,2199023255552,35184372088832,140737488355328,281474976710656,4503599627370496,9007199254740992,36028797018963968,2305843009213693952,9223372036854775808]:=mkD stop_t stop_B stop_Z_ok rfl (by decide +kernel)
def stop_d_5:=rdLv WT 1024 3 [] 0x15be22e5455e5d188c8f219956
theorem stop_l_5:LV stop_T 5 stop_d_5:=mkL [] stop_d_5 1024 2 1 0 0xd stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5:=toC16 stop_d_5
theorem stop_n_5:3=stop_d_5.length:=by decide +kernel
def stop_d_6:=rdLv WT 1024 37 [] 0x57d8efaf720c98d9a686631bea65f0d35ebcc08b5449623bd5425667d588df432a4d534cabcbab2d8ef6572b311f29a76a5c9455e1a7d32d8decae3ad34c529546956a59a4321b2a95193c65cbe24b29a679f402193cf919aef197369623bc832621b34e0c3b655dec8ada128371f1623bd0a6596a50c997c606c91da1abac6f7afa430ac9722da8ae769378a30082d9ae37
theorem stop_l_6:LV stop_T 6 stop_d_6:=mkL stop_x_5 stop_d_6 1024 4 215 0 0x2bda19ff9780f55e38001f97957b547978369f1fc203e65e547d97d6d27a7bfd67fe9d644f052fd0e3f865e07abda19ff1080628683000a1090c00d000a0003c0820080280686c806823649d stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6:=toC16 stop_d_6
theorem stop_n_6:37=stop_d_6.length:=by decide +kernel
def stop_d_7:=rdLv WT 1024 208 [] 0x10d562c67e04d4e33e7e03f507bfaa7f067c7d464c7f8f2c7f867c7dcd5f546ccfd28f6c58cfa0ad9c9e91a8c59cfc08f5c5fcfa113ec6bcfc093dc5fcfa0db8b197c40a7ea9f81b71f6614f2033b57a21b73b835e3f943c636e7e2d8c7da2d7e54de34f8fb25ad975534f9019e69141e99ba576a799f2f1b5727ed4cc4e946263a6f0f4c5fda7a3c6f067c7df68fe14369b2f856965e0828657543876a6d859c7efaa053cdd10c6c50cf91bc6d1ceb00923c8f610aec74ee0a44067d2d0c7f12cfcae808fe6631becbe3facec7bd9b8feb5552f850cf97e44bd2a8c8c566578afc74af1867caf008e94f512197d2a2f4abc7d4acc523f6d46e8e198a791f95f95d4867cbd4abc64be8882b33ec3b722ea23c72f261672b77b22b6a2832f4294a9b945a97a534b975224332a8e942c65f0c32ed2667de8dd1e31fca2af2f8926797e1976532f8293479bcab52f093e2ea1974cf2fc443479b31db117690b397c315d95ebd915d514197c94a93e524a779f447865cdd292450cfc0ee9232e4f8f3c6fa758dd95fa48c9fc1599978a35458dc9e0c3665d8746f858c7f864c7f8c8d53cb4e89ce3a56d565e5e887dd2a6e944165f0c5dd2a6e916565d4d17e25dda1c85ccd7c5c7c48193f1fa518991ff50126ed06e2f222064cfb0edc8ba9e38fd315d95dbd915b51419750a52a6f6d5c5f0964e5d949c70a66fd457c86e90da2fe76949be327c892a4dc9ac7f748fe533d937f5220de368bf975b231f3224b8fb290dacfe8d0047ae4e27e2be423b366a14b4db3d486d23b37532c7d219ecbd143265f8f48ec9e8746fcc5c57c57c7db68f750a5ec9f2332593f63e2dec6da49fb17320dae0f77a86933956265ca45a49f07ba99dcbf78a1a4dcab86267d5878fc34b3997e933793e222c2cf90edc8bb18aecaf5ec8aef0a0cbe208df500976418797ad22f9433ca7c88d24f8cda3d67b047863a7710cd65e8746f988feb071fd6063f94cd65f348bee51fc3d63ec82dfb27d05fc7f2ba4b711a49f6e8f5976557f97c24a93edd6672e6a300add35d027
theorem stop_l_7:LV stop_T 7 stop_d_7:=mkL stop_x_6 stop_d_7 1024 64 6370 0 0x1a17840404818695de6f36007dbcd90066de01064ea84819a989e1b1578541a9946fd57867fd6f776acbf433feaf036abc33feb7a9b7e867fd5e2496a81b600d0bc0c682f3791b4c100000e80196000d478de4f00c44034037803c3021bcd6d468005e01936086f342f364814069cfb780192de0359a44f8c9b2cac000d093cc65b52c01200042153489f18d9610402806b650d13c844114344f503411786cbadb26805e06c982f13cb05e4f20d9612f6a7bfc0a5ed802787a44f8c00c0009d093cc65b52c015d0184908ba44f8c9b2c2001095d0000361300db241e4f006044411400040036e5e03d9786483c9e00000300000000000a0d0178188b12353018d260003c9e406d25e01e03032f0685e12060405e01174da8202f15d3640022e8cf0c028ec0600000000005680bc8065006800bcde9966f2abcde00000504de58061a993cde981960000d227a60000180105d36415699e2020b0040574329462742803c08110e83780f4582ec627f60b082101028d05e40310042220d2007900c4068a01fa9966f100800522f69d20fe378b0077f86f222d50161794cde5abcde4e93792755c55fe022378b00ad4c383c03008290bf53064b008011050223c85804900a6abd4a5e01781a06ff8efb7913d32ecaaf36fd1b7912eed50deb788741bc63cd89e50f55de6f083503c240cd4c4f018abc2a0d4ca37803d63c3d0de54018b4c9066f6abc3275400600de02de0003bce19f405e000000002788c0bdd8ded4c9e6f114d55e4dfa26f52038abff46f55a3fabd45eee213249275426031a130f9e2f0cb480991de5c5797b15d150179bcaaf378083b00a00037fcde49315d80378006ff9b5a3f86d57917aedbce2aff22d50c0ad1fc9d50cdbda16313c1bc3152fd378442d0432a66f2983d4c52bc4001201407a06f134201874b189e0de18a97e9bc2228dec5e5227a646f0c52bf45e003a00f6053402f03bce193e82f0e7c7f3498c9e492495712bc045a44c80620345003c240f5313f544035328dfae7c7f0cd8c301a6f2d9435326f236a1b5940003d343c000f4c9b0c38ff801081e4c3600000000034953780600540342f54c0759400685e5d00337803402f3789b4c68000121b64f0be0f0ca7bff567fe5b7224e00f04c9b0c38ff8003c013686f00060d3793f4800f3782000000000342603000048d4c0634980001e4864b64f078653dffab3ff16dd3686f00060d3793c9bc0d24fccde340179bc0f414001e6f0031a0a04de00610b44079bc4da6000ae9bc00060005e6f003040a0d017a600601a50c2a0682f00066817c648d02fec0c068002f50cd90044114048d4c0634980003c9e34005ea19b358803540006340004000000013c00980dc41c7f0085a098018069300c809e86f0037fdbd4cde1a6d512bc0940c948a606a44f69313783000a89d4c36bbc0cd27c64ea66f77acbc2a0c8de6da574f04956866f1a06ff8efb7913d326caaf36fd1b7912eed54cd80016f04d864d9164a6866f0694c0cdbc8ea833423ffd8f1a4f63c01bfe2dade5a69e2b05e6d6f001d6a7917b4d85ed2ba78685e8c1953c425aa0db4d3d5a30204f045d227a64d96006801436fbd527a100201009b0e944340bc44014d264de0c6930da4f030908220a1807f93aa19b7b472c606f1688019041fc4004480503d24ef1bcad4c31e00c70e9489f193618a97e9bc2250d361780c71340f60a035ec60c4806889900c4048823402913d326c8a69bc00002828c84f00629b100a189e6f4c8800001803781ed6d6f019b7e89e182dfa54c9e6f4dde6f76af3793a4a9bc3b527600de02de0c1a4d96342300ccbc34009e0635b16f065434d842a689e1e805eede2b7b0a27865bcad09e061a09e981960813c439e343bc01afe268b79de00d7f2b53065bc04a203d280f6b6b783d13c305bf4a0c685e1b63030d04f243d8c19b180000193a599e1841fc09e066c4f18f02107f0000cb1a1180659e010e811864924ea8ec06344677dbc32d202322f21b8e51db545e18020a3489e99365841080004ea81f249018205f8f44f24b6195b0cabc8ed50f4236c0400d7f0000a8c1affcf234c9b0c0001d0a9dbd4278da4c031b1840000a4410008005b0c4f92a996c240302783c000000360cf00000000783633c03c1dff26c3000005209e4ea600000020000009e04083f800301a000e000000836a01a8c080d000700000080364009340a03000040014000000020006c9d509806d920f279b002913d31bd0820000206ca49e80014006786483c9e1788022050000000413080001806801324325b2783d4fa5b74c08018410281a49f99bc1753279bd326cb0008501a6f05466ce95dfa426f00803c31a6f282992034de418742913e3018468aef26f01a6d4685e2213414b2de5a14efd0914337946930ca88ea606421a02030800200ba13001800008000000027800b402a66f0d3052bc02008000c0084286804f4da6c215344f0cd02844368d87ad8b053489e980c234500090ca6d94c00db254c32b649fa98636af05411b2ad4c3d51c3d04d85227a60a579b5e7b4816c0a35313c19b2a257880240e9489e993618a57ef3c08000c000000028006780f693c005a01536c34c14af01b480a6c802ea6278336544af100296c127ea603512bc40004874142f0326c04379174d800002030280d013c526c01005d227a64d9628000068179365828c68005e064d83401bc19b539ed stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_x_7:=toC16 stop_d_7
theorem stop_n_7:208=stop_d_7.length:=by decide +kernel
def stop_d_8_0:=rdLv WT 1024 512 [] 0x21b6cbd2bb4a4fa1e98bda1b6cbd4a685eb23da5ed8963ded17e25f711c7dbc49ecbf6218fd748fb93c4b1cfe748f7f1552e787e3dd58764f996549bb4390b99af8976c371fc19f1fbc33f17ec2f1fc6c2b2bc0110e9dd0bf011672fa17e0235fe3f817e023fc627e2fc17e02dae57c48622fa61b72baabd27d2a2f650637e7d622fdfa3ea4ed2fdd23dfc7c56a38762fcf34d97e0e8df98a0bf2a8fb0a1d0afb09fc57c38682fca1433e7374d86623e1bea0e22fa814ff1f831fb15d611f8af870d05ecc7ca1caeb07c45ec903e3e848f0a5db06c7f059e14bbe0b8fd0a78fd96388be450e14be92d4ae8046fc70e14beda8fe7954bb450e14bf156be33f8263fb03c5fe058fe411be023f9547ed86fb28fef5f13f80e823aa01277ea82f7374823f4af13ff531b26f8063dda0c7edff8febfb1fa2149d0f9baf89760cf8fd9ab8ff0b18ff10abcbb87f123a09770fe1db412eb50f917e0fe31e395f0e8ff008904ef05f808fd8859caf4046be47f02fc047f6457657c037ee57c48622fa1fa414f2fc32a949d7bd1bb1e3917d0fe514197e9517e910597e0fd227795d988f79ad8adcfac45ec3f6047f89ec7ecb1c523f83e92d4ad405d647f07775b52ec3331fb21499773ac954fb22d4bdbf31f6fbc6e48fec5f8d2e3f64beb2be011bf1c31bf311ef35117775915a91ff8af870c7f850c7dcc7d123f83a37cc46fb28f7751be57e3ec3a37e6282be023f9547b9a8de9888bbbac8ae91f8fdf0fd3698df95f8ddcc505fc8237e1f701417f148f79a88badd6457a47e325f8da637e1fe2bf1ef9aa24329e8746fa8c4be19717c79e37d947ba9d524fa40cb93a411fc523f6c37ca312fc32e2fc79e37e9d622eeeb22bc47e3f9493e3e81de9232e4fc79e37e9d682f6411bf011fe291ef35917d23c5f83ed250327e912c7d4d7ce57c6221d3ba17e1fb3110b19fd0bf0fd98eab8fe85f988ff0c9b8af8c507967d876c7f05f8bf8fd98b0cbf0e8ee808d797b0bf014e72f617f1f7316195f008e94f9219907786f55e96e359527c6b637db3c7b482c7f487dc5f4d47f077a8d4c5cfb4a8bf20d6cbf0a47bcd685e7223de4d63fb7c63fdd23efe282fc4f636eca6a5ea1d1bf98a0afc047bcd7c57638682f663e3f88237e0222f357a14defa89fb658fe9878ff213fcadc05d4bf1998fa8746fe6282fe411bf0fb808ff90aa5fc523de1f7351177bac8af48fd05ed247cdaedc5f90a3fa492859f61dc89c65ddef8f34db1bef0ff428fbba8ff0afc8bf19fc7dcc9b657c81d2d7351fa8afc9c77a6237e0282fc523769be82fc323dc3ecd47fa837eca42fde1ee1eeea3fd0a3f6814f2be016d2f6bdb1bf4df41759a8fba83fd938afc57ccda77aaf5c9e211d93650a5f8f606f8a591d93f5e98dfde7a0adc047ed41fec9c57e2be3fa296da57c6282ee6a3ed41fe287852f66bcb2bd7a36fe282fa1d1bf311bf15f1f76d1ef14b3d2fbb2e2f26d3d2f778e3eef0d057944eee376efd04d8f8dc5e78d8e5e557765f0745f988fe67317f76e3deecc7f5d78efbab1fd74e3f9a5a4c9daae8cbe72b497ccde2ed573e4fb61988f528393c1eb692f897364d8746f98a0b9a924bd0b7a0baa0b49371db1faae5cb9f4420b49ba30bf95e5008e9bce3493d3e71f6616f2d652e52578cd7e5786f30febd292bbc1fca5032ec629693377bc2b6a0682f5c35b2eaa3516f3e566927cab932f8d22ee2de82f529a17ac88fbabc786f9a45ed945bd07e55c2c73e8d22fc4e52fc3d63dc5bd0566023de6be2fcae0a19f48569277ebc276a6bb2dc469276ea2de83e2ae1499f40efe3493f728dfb5ba0bd9046fc047f8a47bcd7923f41ee830f2fcae0c9f46917ee51fe1eb1f716f117ac9c5f886d2be4ee3dcf8f85e86b8f2be3110e9de0bf1631fd31d52d3f817e623fa5a78657c637165f82fe3ee62c32be011d29f2432d2faa3172f92a2fc5a6b65fae1c7f3a47dfc46fc70cb4bda898fe16a7f97e15c197c8d92f01d1bf51897e6917ee51fe1eb1fbe0b7969fc1ed5cd93e8d22fdca3fc3d63ee2de5a5fb647ddbf8fb4d71bef0fbbaa0be90df0bd199c7dcc9ae57c4365a3a73c6237e0237eca3efc1bf6b31ef351ef751bf21bdd2fcb7b1bf5359969bf6ee623edcd0554adf85e96de37f6d65a56e4363fc56fba57c6286af3f81d1bf312d2be4363dd46015b904e7
theorem stop_l_8_0:LV stop_T 8 stop_d_8_0:=mkL stop_x_7 stop_d_8_0 1024 256 44111 0 0x6000000000017614c2d854d6055e001a98007f3c075800150d2c030000000000681780eb002a001b9b600014c34000000200008364eb6c274f2007c4f4361d0400043c0049e41e2603369f3c34c3de26c024c0906d92a590f0d62d1bec32681b21a896d1b2c006d941b6a22060805ed96b169b06d6c50ce9b4c302131b25aa1c9130d9637ff12bc116cbec31bd16c5ebb006deb8bc6f54000099b2c627f64d8602ef13a5fc44a76000097916acdb12d3f8826fe176206c053c3c59800d814b0321fd8d92d0a04e8ff020337aaec1b6492d40b0fc030000000000222222220020000000000ba6ca330004021000092364804b13611610808006d476036a00000230f78d9476011800010806ca990800096c80656836420002e9986080104101009b299c60008040492364b4fe504dfc1b21626c116106c000a0b0000068478060004160008a000000d000da8ec0000365761b095e787bc6ca3b000036058fb01b1400043c39780093c2980000748a000000412f36165fdef1b200d7f23654db04160024f0a642408008000058000000000000000a00100080000004043616f78360b000000010f0001278530001b2800005800003650b09781ef1b28002d5df80000000021fd8045000003609787bc6c5002d59f8d94060000800000000000444444400004000a691e001e8cbe23f305832f91f22f0208f2162af0a80d4c494687dfc5e348f05c33fe18fe23d30b16a8b1dab4178b1011fd858b4305edec00000018000000000009305c9e09616b000100080000030000000000005310612c3a0014c3a0000296034001afe01f981f22f00d1bc0078220b4058cf0c0280780c000000001340005b01153f8051a58200788001285322208694d950084c9249d50980c09249d585ff8af0100009a0026a1956c5e044c9a500078000066a818f22f06a8378d0b2ff06bf864924ea8179c117f860492474ae87f11afe0d4c924f298bc2b78f06234a98bc6a62f11a40917a86e87f11affa02f547e113f11a54c5e007a8000066913e30a6cb00095a2f0ce3c3410a0bc8052d4c07400a980bc864811782868cf0c028ec0600000000000a612784b0b60a68ec004001e20004002ec627a88bff54b3640a83530c1afe9960d7f6abc3275400006001afe2dde6147ff6062a6fb06a1367b2eb69d80c4264924ea84c0604924eac2bfc578080009882d2076044c84a6820800200000020580740018c24f0810009002800005b9ffc45ffb4016e7ff117ffa1830f972f68bc0582341b0f9718bc6c72f000000011e258a23d3058a57e8bc200ec3a0404790812c7b2ef620001e20020005a2c627aaa3fc90d042c8150109800020000000204800001a00a1c91320a25780480946801350cd90d52c902027ca0682000000000008200050017a000290cf2c0281d90000000004580001736c0008b000a49edc65b65d6c00000090d49d06c1212c3ef13612c000140f12012d080f50cd9021be503530e0f1050abc4401028d2d40002107f0fbc786037ff30336c780cdee3c808127b0000c494ec0cb2b601783978d5003382a3400017e61f7f0bc04ea80180276348c3249275476031a2322f50e06fe339fca3b001197b1a0400076174d9fc6ec488005e4591b1f789b1531602913e3054bf45ea5bd8a7d179062b532a5804bc0400d7f00054f1e043058c4f5117fe3c29bd022ff0c8d814de00025e40407200200002f22c13608b2363ef1362f62c0519e18051d80c0000000009a020001d800fa833c300a3b018000000003a0020f093c2185b0534760000097828ec0600000000174000678430b60a68ec29a000cf0daaf208000300000ba06790609b201826c800cad033c300a3b018000568ec0003a002001d800961400600000000000004277e00000051a00bcaaf2080100ad4c0005ea22ffd50cda8680004bc040402bb000679064b0b61f789b2765033c300a3b0180051a0800000200076390019e020ec00010c58c4f20c5d3608616c05d82803000000000000000400040ae9600500000000000184e8953781020fe04830a8c0000b2042bbd80000000000c344a9bc08107f00049e14c3058dac1ab55e000000615301828d4c9bc81a800373027c1e066ca8a9e01a2a7f2479fa90580093c29e8058000000000000001e6f00c0a814c00de781868f3d53064b0104014d0cf037c1e066ca8a9e01a3b503097900c5a506d008305d4642780314d83029b06095d6c90a1b405e4031004240800101f520b2754001604924eab9dfc4f3fb4047a60b2d54cb105aa08fed3501606a3435265ba9aed401fa9966f100800010001254fae85e6f4cb37955e6f00028005e1010004903ea44cb00000280000132f9e2f2c011100984870000082c14d23cb14411e42c024817499010eb9f5018080455a05e4032814c910a0147a13c032a29788204f8891040dfa9a0982c00a1305b9dfc49e7f092e932cad04c10000a2cd02642c15320a0102602f49e0f4de0c260000000b0000004f060b00000000213c26403d8c26030400027808000004cd2c40f278887fc93c3157927e8347934278007530604b2080000000000880002000099a0000000000cb000009e6f02041fc182c8409e14c33443fe06d578060016989e14c3127853d213c49000000000000d160000f13cdee1a98030029bf020b0000000001a08f00c000a6427840b00002987082c000000000204f0a6402c887fc0abc1a004f00c00813c09d00982c0015e0c000001613064f378327cbc1708ff15e0c104100000004104c0b1a1305c21fc5783404b026162ffa262c413400980b0468326593c5e349fcf68026000b1a1305c1dfc57834000009808c59400000000008000046353006006b020b0000041322c00010132016443fe215e000400000000990593aa00b000003634254de0bac6c4164000365002c84a84c16a257880281a2622290995d02642c81206fc9020e50202c000010132016443fe215e00041322c000100040400009e82c00830a640200400002000000000000000282c0049e14c8058000000000000344af3c0308a05300a4fc082c000000000049e14c8059ac0abc34000023c0300082814c82c0000000004002002022222220000d0000145a6432167de26c21012c02913e305379e41610410061010a002c0019fd82c0e00000000000014479a957f0003d5be047e600602df7bec3e0411e42c55e107ff822c3531250428ffa7c12024927541ffe2578080e81489f182c2080820834511e1609bc960e8288fcc162a5fa6f029fdfe9bd4d4c9bc858abcba0fff074050166f22ec5b9bfc55fe591bc811fd82dcdfe1f668ff909bf97c9edfebb0479bd305aabc9bf41ffea6f163b2d25a9a12cde25e0353b00121aa55fc03e1ab2bfc37ff8192c490dea5b2bfc37ff887621858c016c0ec1633b0d4761882c020c2c606f00409240f86595fe237ff84580488314164ea8002c09249d5557f855ff0d12a6f05aabfc2aff840b507e0ebf2847c66f016aaff0abffa0c6dbe4e6ff4416002c606f020486ad557f88abfe2f658048830137aa60f4b07ff895e03a40d5a379208605227c6030a5e4de020d4497e378000000000006254de04083f809efc024f0a6006b02af000014c00c296018dea2378699bca60f4b07ff895e0c28b00c9e8003bfcde01041fc3238fa9bc00c50780040b4403c17c6f00180983e49a06f0441101602122e913e304208081aa19644e54d0126f0c9249d500f01812493aacf7f0dbfe0d01dfe6f0c96cde1b3dfc36ff90e3ea359c9fe892420a6f1a0a003c9bc00003091a1bc0c46f1a9890ded0921bd4367bf88dbfe03a0519f993618aa7e9bc0aaf4dead4c921bc17b682800fd4c9bc000033454fe0441bc1a98188de01a164fe6f24e80601e7022fe18007bbc1ebbc358ff86d7f0680eff06f0d63fe1b5fc81afed37a73fc7871fe94cde71e4f3781e0d4b66f04683ecde34e3d4de0022ff8f2ca9bc003c9bc18035de0184037ec64f37c698de4d960006326f1a117f01afe37ac7fca4fe1bda0077f837958ff866f1b5ff406bf9bc22ff8f379c5fe801dfe530de596af62526fd4d4de58a9fc6f0007ea64de0000184037e913e308bf8de0060d37c64de06a619bd32cded57865741ffe1a9163b0c5bb00018037f6d00effec0c54df60d32cec00cde82f7cf60407906bf864924ea8ec0604924eab93fc4dff88ef449279e4304041000076a359eca9a67835fc83d8f3ca64de4b01d0f6049279ea1b93fc49bff01d02833fb26c3154fdec0aaf7b204176313fb0584114082c0805691e957f2c017b01f20593aa000b0249275539fe141fc344a9bc05a73fc283f82689afc1b7e5023e337802c4e7f80a0ffa06371f23ebf383fd102c088f54c160fff12bc074051e09056913e3058a97e8bc0a7c7fa2f500164ea8002c09249d532ff8397f680011e00b0cbfe01cbf90a3476a299bdfe9423c1665ff072fe20298fc1a7e50016197fc72feec11e982c1ffea2f2bf45e142dd93d000bc047f60b32ffaf61cbfe91d7d49bdfef6a000002d36fe143fda00b4dbf850ffd0d4f8164b7ed17802c4dbf80a1ffa0ca7cb83f1f9f807e359b9fec62f000000008f0822c9e0fe122b423c162a9fa2f02abd179023c85807402004100058000569600000e800a61278408004b21014d4c051bd844b01d0a23fb058a97ef60536bfdec811e42c0240ba994011e2c9407b2957f1163541921a4b045d8205808891c8014d8c4fec1610404d14001fa9966f10000156a619536313fb3aff9ec04ea60063458f7b0000000c00000000000068ec030451ecc7bd80183cfd4c1e960fff12bc0480d012bcf00c4404851b189fd80c208a6aff7b0804903a2807e603082020124924902121004228d1bc25eba4c83ffc4af17b684421805227c64d86112f0136466fe095d24b14182c87a982c0008fd4c168e7f0aafed011e9858b4305bb5c026000b1a1305a39fc5783402600b473f86982abfe825907f8f88eeff4026162d0c0985ede7803f532cde2000400a20ded4d407f4dea6899602bc8992cea8e7f15e50000026772c578ee53202c02809802c00000000000a004c1609305008f0b06a3c1215a11e0b082020124924802422ebb0211412c004924ea83ffc4af0d002c884804d1489f182c2080820834511e16351e4b00a03fbd94411e42c0353240144164924ea80980115e2c912493aa8e7f15e2e0b2ba013005a39fc34c155ff44c950b684cb4a7ea68009802c4694985900468816a0d0000ccdf64da8008c25b5000000010d84c060000ac1a000004c93db8c9b2c9d50101b0b4fb0d324837a5b50f78301b164ae906df60d303c0cd066fe007e6006026efe8cdfc000fd5260944586a624a08b1a3784bd749907ff895e2f6d010c0a44f8c9b0c225e026c8cdfc12ba4962830979bc042c00a98000de2143405e6f2abcde0005000000bc2020b523ca64de24abc492e2d614fe2aff01bc92c3b08f3d8b17f603a3c4981012c00882ed423c20400b00000000a0d0004204c000015a0132c9d521d8164eac2dfd5e00841300009b2fb13619306ff9bec585e6f4cb37955e6f2ba0fff37a91022ec593a2bfdfc55fe500005fd80004d9ecbf7a91b212fa91bed4b762f07b01d0b189fd9037fc3152fdec0a6b7fa00bd4b1bc83ffc4af093220141a2d4760649249200a803400017f60308202020503401bfe420fe1803bc3b00c077f83786cc7f0ddfe107f0c76037ff1eef20be6f0d98fe1bbfc20fe40ef0699d93c34cefec35761abc3b0d3090a89de7600041fe6f2ec93a1977abca957e83ffca80003bfb0c682f2a6f4caea60de1a37fc313fe865bd80dff17b877eadbc8de1a37fc313fe865bd9beded00010000509bbc0f643bc001040000000001004028098077805d0980c688000042600000000a6800008d55f8f2abcde5778dea233bfb2ef37f78f38117f77acbdde44654cde54c9151bd18fe277fc254de46a1de00008cb650243c7bbc05f0b31fc46eff001841fdde0c037ff30336c780cdee3c30765b6d4fb29800caef4ef150645329d819656c00f06af1aa00636f22f710ef6a80346ff88c4fe0156a619b7b4de03f30a3fade0275400c013b1a001186127555e54abc913aa23779ecbbcf7a7022fe18d119532ba986f50d5bfe275fc569bc8d551fe258008da35ae846192493aa3b018d119e7a870f7f19afe51d8008cbd9a0047da7aef0eef55d95790ba9f6153d3d88c3249275472ef47a4c01de1a9255e5751803bc31a04645ea1abbfc3bff854caea62f12bbd8008c43b5dec35ab402f37bb26f2aaf07ff9bd42f24de76000179c0de51bfe1f6313fe9d871bd51bfe2aff17f610992493aa13018d0980c100013d57778904c8ef574ff8af02f62ad000080000af098bb779bc5de46f115fd800000004c22fe0dff533bf378117f20be6f77bbdfc15e4efec0260080ec100008402617787000a600000000041bcb189e06f0a5e4883780ad912f1bc83ffc4af0bb511f178057cde501dfe6f4c22fe6f1255ea006bf99f3792a980de4ef5227c6117f14c677e2022fe1c37a31fd4de4effcbcde287786f5463f949fc5b37b33f57af6e37aa37fc55fe2fedc30f6ed50c7bd08658c4f06f0c2979378a0cb02818978de41ffe25785d938bc08988e6f0096a01dfe6f4c22fe6f1255ea006bfb9bc954c1bcb5489f1845fc49e7c5303786adff53793affa6f15a19bf8b56ff949fcde35deaadff293f98f6a64d519bf86dec5e074b189fd8ef0c54bf7b0b47b0a3417a845fdde4e6f107ff895e1205fb28e0bc983bc95ea1ec0bc92996ac627f63bc3577faf63bffef602b55dfe77ff09ed45e012493aae9ff12bc004a7d4ca34132018800228804c924ae9d83837ff495cbe6fd20dff5237bbddefe41bfe0af277f6000132c0dff1537a2a589b037fcbf7860dff0af0c8bec131bc0430a44f8c9b0c26c9bc04d937a8325e37907ff895e176a2f40a0601dfe6f4c22fe6f1275400d7f3795d4c90dea8c7f293f8a9fcdea74b01bd4186f227c6117f1bc4b37a022fe26c6f0fdea46cde18d48d9bd4778de2a31fca4fe63d3d63c1bfeb2f37e9f259518fe527f6dd3577f9dfffb0916a87bd94000036f40000000043cde04200c14c41b698000600298831b01e6a60606c0abc0358001036000000000d05e6f70d4c04d0000100158019b4eb29e4a1f6a75b5326c3aca78088e0f4c00007a0000000043cde0d63600c21fe0531061158db55e00c9a0298830809800000da84f4d9d5ec0000000008249b000000406809800c00000000000004008096826000100158019b4eb29e4c5f6a75b5326c3aca780f693c856993c1e980000c00000360d254de0d63600d40a620db4d4566d5aaf0064d014cd8354c030002d80000000681780eb084354000f3485fe188ed8358157801a98700300000000000bb3530019ac0abc00d2579e03ac000f6053217ea64de0d5e08a1fc48d76180068000bcbef600668eddfbd800003453f81c7f010004d010c2d855931a7e811f20fc5f260e0f0d14fe071fc0400e41e26000c37b400eff37819b1bc066f48983e19bda99bc34da287f12bc3d82be086f2981b66f01936ce0f69313780000184af8ded4c0b4403c67c6f00301307c9bc41000000000000000801039225a000800000d84f40903d800000000d8000000004c9249d50980c69c260377ff8afd14ec80002d00026a0cab7d866b508067c9aed400000d14fe071fc04001340430b61564c69fa097c56f93c98d7a130707868a7f038fe00780024f20f1301a29fda0e3f8001a29fc41c7f00816802619b4eb241a993c95bfa02607a4001e9800c37b400effcc0cd8de0337a44b1f26f00da99bc34da0fff12bc1af622c09306252c25018b6ce0f69313780000c454fe55a58168de01f9845fc6f003012c7f48000637ab400eff378019bd37815a99bc34da287f12bc3d87043794c0db3780c9a81fa9937830000482585c6f6a605a201e71bc04ea60060d37c7a6f0300d00017f6006082900bf485fe1c31143f895e02070e2f69300c6f606003400017f600607d3b8cf6273a2607a5a895e20212493aaefff12bc120251a001350cd90d52c9020e50d76510992493aa13018d1ce026ef386faef0c3c3f815e414c67bd0009853400009a832adb86a1e1fc0afdad446f6409a8693ce89806a257802492754f0fe2578053215a001350cd9aca01a1328d25b0c1000000ef566c35558428ff079361929e21df596a601bfe0f21b0c94f103bcf58002107f06c7a6278930002a2ac1935d00dffc7801820fe4063c1b0d3bc0031a6f01e13eb7800c0346f1b0d474012d8601403c060174087f814d1de00000534067846c0084146961403c31b9782a08db43bc3605301fd0cde00fb783540c23786cbd46f00f87a6f4f433786fb5430d0043613018213d021fe6ceefe2bc23bc400002635e802643619ddfc5791356f13007ea618dabc83bbf8236d0ef0d86a80f87a400f234b781846f6abceefe37b81e9bd43db786f847c368567fb649d0c3601e05f0147f0c09db780a3f9b1ebf838ff08ef6a76f20dff27dbc0f10d8301c7f807afe1adbc6f76f4d5ede277eadbc851fe0f26c31ebf838ffd0daf917c8dbc6adbcb13e01e19cd8e3fc81ebf8851fc46da1de1b001f6fcd56f1b2c680c1deb7838e18681bfe0c78b7913d326caaf36fd1b7969455adea3d7f1c7f8d1fade354dbd301bff6f26c8f5fc3b7871fe405bc049fb186372f05411b687786c35470c03f30a3fade0060046f691864ea801de6b063423077831a04645ea1c11fc65bf8a5a98ef1cf8bc000004654d020ff77864ed60003bc31a05e3bc3643f86e7fdac0107f8bc7786c87f0dcffb5fdf1deb79a0ef0d7633bc304af5301de3e7f6f001e0c0acd087f83bda2fac818f36313cdd787a8db0686f28c780f07a021fed824fd8dde12b75e181ae7d6544018f6a800001e5de010ff0d01dfe06f64ff86c7f206bfb4de037fc1e0e7f03f8f64ff86c7fd0c780cb64f0db46ef6cbbf541b6bc492241b699ad8f3794ac0c7a8ac071e6f227c629b0cad4f263c4dfa63c1d74f06804649a7a88ce195ff1e54f2008d54f125dec788c837fd71f057f18dfe1c7a8cdfcad53c781021fe0046a2b0118a56063c46a6c356863cd6b8f34f1588c9b0cad4f263db1803db06dfa2f01b21fc46e7f0121ac1a2f01f993659584bbeb7810bda989e0c8a002562ad4c4946845fede0b624fd4c000c01520aca8a66f3c07e64d96561bdb1e35db1e02755cf0003c593fed1b1fc0060d3780fcc1cfec7818068de361a8846daa06d3241b6d57b64ea800f54883758064b64a929b61d637a6f21f984040186cb2b0d80637b408cbbccbd4461deb2f779119087fabbdc8fe22dfc2ef307c000235113f8004618896d41ded965e00001de1936446a9b6a986a087fb6a7786e47f116fe10d4de00000118326d40ef56000c6a31361929e2b02f80bc9b0c94f561be077c609b0c568c00bc13e324864b75800778326eb01dfe6f26c362ff86cff6eb77833780dffc7bbc087fb61b17fc367fb7587782436d580356e30db4c02000821fe085600000778634179bd596929d64d87594f217b4de037fc5e7ac9b0eb29e42de68efac41953c48ad8c4f50cd82a60bda042fd645ea0d38bd593077958a0eb53f45ea2b2ad227c64d8656a7e801795d3dcf0bc025b0c001586c10bf63018d11f3edf193618ac236f76f05f19361929e38402f05604649a7a88c9b795e7dbd4476f3cf087fdbcaf3ede401192bcf84ff8c67f50e795aa7cf00008ef8d410e6b2307795a811936196a88eba79ad79e2b11936195a9e4b7b6300031a22008d584d87594f25ed73e223ac4360cac53c855f268475e800000013c8f449c786b0b17fcd8d9fe007581b3790fcc0c3659586c031bda9b653003684ac54d914ca1030d843045e05043fc85b01265227c60a97e805e01e929974094817b64fdedb9e179b8c4f6cb58a9e1b24ea60bda4063613d10cb55301dff5785fa45eb58bf543000b60993658dffc1dff0af0dd90b0efff6063a583bfeed44d84c00030d60a82009a09801869a7fd6f06a967d6f0d26003210512790c260295e006002109900c4af10194ca06c8a09dfa00407900c4177c90856a627832600d620020ba8d3652279d2618081afe109f7781adc41801033c8b566d8969fc4137f0bb211160830284b6180500f01800000046c000014c405600024f58c03759d1c8779d1cbbc1080026cbbc506bf841fc338f6cb06bf86107fecbd07791265ecb2af217aa7a2a7f179daa19ec365e0035fd49e3c83276bf8e8b189e5f1eaaf4a19b2b400d7f25800a3bc5e20c9dbfe3a2bbf458c4f50cd813be1022f2ec2683d9419ed955ed8149d4db0eff85ac8420908426c2067a86d8ba2c106c3ef1362f62c5096c300a05e030011005580000000003d8000a0cb056a3213c018a97882465fa87a14efd009654f42819bca34986d518f030a3203e4f090a6dd787a087fb6358a9e346f0c3fc79504ef094d13201940f64b42800314bc044be75404f4084c063400e13c5784778800002d00132c2df278887fc3278579093e4d09e1684c000db5b64e96d7410ff00db001d04c202020821b00c9e98f16f0899741326c30857828009a1318f28aff295e4b7b4a6208a6821fe416c2e819e4591b20c4d94188ad4db29801b5b5ac400a1b24b081e524f319ac39a10ff6dbaf0c0020213a4b00a692d860149de780c0000000009a20158a0d4c0014deef083f921977b659bc3083f97de9de4914d7b2cabd454fe0bd53d0eff866de76a86dec0c9dcfe10ca44f8c9b0c2979378a0cb020326f04e2f008e6f04b503bfc006bf92606f3bbff4de5ab189e71561bc9b0eb537a9fa6f15a19bf8b72ff949fc355cbfe527f54c71ed4c92d519bf86248ea8325d17a6174bbc5e20c9d9fe1d2913e31de18a97e8bc2d1ec234a737801c5e24d426f0bc779430bceb7f22f27532d5227c64d875a8bd4fd17815aeaff697fb9e4f6a1ae9babfda5fe20248b543de7940c1200253ea629a132019437b102421440264924eab62a7fd2dad6017788090436099606ff837a2a581bfe03de0d917d89b0992493aa130182b09e843fc057a2ab682181314fd4c5082d0026a21b0d42057ab52c7c6f6a26349e744c03512bc40a0413d0a64420829a13201940342600514642780314d88050c67924316882f864d0472110865227c64d861364de026c9bd418cf1bc83ffc4af0bb517a080d40003337d936a0023096d4066ea7f11dfe00f9ec2800006618dbb0c436508cec4360c4362000000001196d43753f88eff05c353b0193b0a0b275400163400001182e1cfe323fc4161492492186c7646c018667620821b060661b64bf86f7f0066d4e9d8cc9b0d92fe1bdfdb0c04bec196c79be7819e02006bf800220910c58c4f20c5d3608616c026f0153c79bd30cdea00001006f2a28c9c9e0f5e6f0c74d81eebc4d87de26c1853637860678049e632e9b174ebff8f1365d7800080000140c00eff37893aa006bf93a2b99fca4fe2a7f0006f20d489f1ebc6f364032f5e26c6f0fdea46cde18d48d9bd440f00031a2f01f98018453eb7810bda989e0c840151566a624a375f6f1a6c89e9e886ad031e77e9c7ad78fd03bfea7536f9e0667fcc9b2c97f0f1e37bfb78f0c873ec7f601e9c7ebddab9e1d075e1b77bde1b3790fcc0fde48d831e379b13d4deaebc90828084600de843fc6b1b087f801de2b60d5ef6c6f064106cbbe336378a6b07ffd7a7ad79255b2cae67f293f9003c186bfc10a7f8f6428fe6bb0c00dccdbfb3affef64d9669dbbcf60ab79e19ec34119418ce0f63428fe0060d08c22fe6de0277b26cb0423095bcf0ca921a46192493aa000076196902322f50e0cfe31ffc1d5766abb00046d24f7fb0089f1e3c1afeec35ff6f2ba14ffb7af6428fe4108402de399b79041d9361807edfd9b00035ffbb7836fb0232ef32f5118c17fc076a1185de1c2a157f620464af3e09fe31dfc425d9532a76002312a031f62877927430077c6031a20ef1d8636300ec5a1a30ec17c63bc355ff870ffd01791deecdadd9ce9180637b081180d57fe2387f834023ec9b2c1047a0ec32ade7a92318d0a3fc1affcf72bfa41fc917a90a3fd31646f9e593614d79e585ea1873c254b227c6214ff5e7835ffbcf521dcfecb540da59a7fdcf7658324f58dcf033dc95dec035fc0177a8cf4c0c04b5ec9b2c004ef050c0019e0000020000800002ec0093c428fe00000a5f600cf0c02e93c05d0a3f8000005136f21f76f0c0e2ebbc0000001493f6301813bd80c0008779a9f76f4c0cb05bfbd8108022a0d1d818353eede9819668a9ef6019eca800a3d393c03214ff106bfc4408ba15bc83d893cc679e4300ea804dbfb26c300557bd9340a406bb508ce02147f111be3edeacc79361ab4006bf8b54df8f21919254681b77bde1b3790fcc3de71e0d907d8de6d313c6cb571e54559b12a60db4c9eda78f0abdb27546c9d2546edfa5b5ac096f25b3aa4a6de3fde1b3790fcc28feb7837a028feddbc1ef36f06c83ec6f363bede47781193619681557fe70ff73c5aa2f118ef2abff0e31c3ff4b7a32baec8d5d7956dcafe907f12d65e1dffb7f3d435bd30ca2f81ff9d19795f5e1fe907f2b411893ab19f1e4ef60851fd8f008d5de11b5f6f37d80ebc32376f0c9b508cd8001afe20d4de0b275400163400001182e0dfe341fc410a0000b56bf8457f6802d5afe115ff430596c6000023c9e0820002c00000000000093c48012c0280018200f8233477818a3fd9e1ab5fc22bf8cf685f21f025813f18ab5fc38c115fc811f21047a00000004f230000c10efd2300c920becf351801808f92404629e8027c649bd043fc00c6f4de43f3082086c031bda9b6530036cba2a2acd9229942061b227b49831b5782a08d8ab6b0d812544ea618d3780fcc28feb78018011bc40e748cef1563421fedb75e186c6778354afe19a178655a6f56c6060630ab451fe996d43083ff3c521dff6a61dff6a86e985e443a283decad04624ea9c92303d10cdeb5e241b7af064dac61e83e3c2a57f000192d8a4e9650c20fe4326f29ce918063630a8180f64268460658d008c032aded4d46000783978d5003002ade786d203fb0a3fef6006104f6d230c9d503bc46031a3b018d02322f50e12fe33fff405e0003b2bbbc3b6842f143067a966cfbc4d939e0a44f8c152fde7a96f6140180d02003c80620228a3d09e019514bc4012ea436000004444444a15781ac06800000000000014006c0001000000000000444444a10bbf810bff8006889fc10d9489e493d00000009236a5969fc4137f012c4d845846c280924b600337841f89f29b6530036c8a6ad86a9894d893f530c6d5e0a823655a98676a860a6d506c13783df89fd08db010035fc0225b00a9910241b037ca8c1affcf234c9b0c00004a8de7836f0a9dbc011f29e369300c6c6060011242150a6440808fae8201426770eff8000000421fe001778020130a71fc3855efe215e070e0291818688d3018029a8c120820249254853fda0d7f82121042109482009302d80202615096000000000340000004c0000000c686600000000030045a51981020fe00ca992060800800284dde1006000000000000005004c00160002b06800000130400ef0a3426031a4c000000000000080000000000003051a227f6c004d0000000141b000001279a986c259ac0abc00101b00000d4c001e0180150d2c000000000021000000600298da80000043c80c1b34f00d60040d80000002a1a98030000000000021b0780000003de3633c1b5f06c00081800a1e2786b034f0387400298542182000001e000000036000cf0007820c0d8003c064f06c6780f27800c694ffc305db0000001e0089fa019e0014ca80000000233c0793c00000002100000c1a000278616c3581a78000299aa09e000000000000000302a1a9800180000000f27800c68027801c3d9e19c7fc001e00009a0020788616c9e0eb52786da7801e266ff09edac0a61509e68530f07877fc0000000280800cf02782302185b0d6069e070e8480a6500000018d01f30186d6000000000008cc08107f04ec2595003224a400006c34a06b1b00602b3629e00c9a36234a9b61530606b1b0065aa19e9826c0030015868b6a1d653c3a53e14000066030002d8005d8530b612c00000000068cc0758420540961a4b6192492549dec060002b0d12790796d43aca78adec280662b5277b018000ac1a332da87594f15bd850000000001d668a000c8d86b114f000053d14000000003cd005800ada00baca7882c1000047949e0000000000003021fcf02100600003625e8006d400181b001ac0000d2c0000000000f50010800030002d800000000bb3530019ac355e00007f3c075812007b0d4c00000066b114f0000000d0800758420543530000000000780003620d7fe0000004801340400a8d803460a0030002d800318b6000000000685eb18060053031fd460000180006c000044003a000000004000d8041affc0000020159453c019340020151b00646c02031403c180016c0000000681780eb00177806889fdb0001a9800000000000000079bc00c01baf0831113f88004000d800010717f0020000a100fb600d01000d4035182800c00010002000000d1400000027c000003000000340bc030840a800000d4c00003000000000200000a006889fc30814086c000100000000000a1a227f6c0340a025b0c9249d503f63018d38aa7f8c36ae7f044fe0d4bcc65b50d5cfe089fc56b5f46a04440000000000c0000001b06937ac636a99236a08d80a300c00000000008014034046031573f88113f83400a0060000000000016c0068000000028060000000001000004000004014000020e2fe0400001434a7fe18807db06b114f068014000000013c21b00000473a1183612c85dfc085ffc0004444444a55cfe2044fe002000280688c0500c00001230a616c259ac0abc00000006800000000028000003d0000000043cde0d610065de0004d0048da601800000000000070681780eb00242760000000011129ac453c1a0000000201900204680a0300004000000000000888889435815780020005340000006c0002601ad4274f2007c3a150e8200021e0024f4c1e0d953e786987bc440003036506d84a9643db2d62d36bd864d6dd86d896d1b2c00062204226c16313db0569b06d2ef156f494d41b099125aa1c9130d9637ff12bc116cbec31bd16c5ebb006dea8bc6f5400492266ca44f249e8013ecf2b31b52cb4fe209bf809640c3b8ba2c2088236000024c001740e04000000281b000000000000cf5079b074a019b0cf0d32482e96a18d9610400242104200436014460001b0000029800740000000100180000003a002185b000a614d00033c00f0012790781100ba06790646c8032b419e1a60a578018004b20308200000000000820002000100052c33c30040076000568ec0000e800016c00a25e800401e50048d2c00f21168101e5f54019b21aa0018024c1eda2f10491740bd433640ef925437b2b48c300a23018000029bd800000016c0084005000000104c1aa000c2d86b034f000d09801801009807c93f42cfe078040000100f9d04c03096443fe215e001a098180002000800244004000011c904c16c259ada15e0000060003400000000002600030000080000000041aa00001e049e1a014060005b0000000000003400000280060000000002002000d000000014003027559dfe071fc1a01304d028616c4eb29a8d3ca7a053e5351aca7a5070786ceff038fe00780093c83c4c06ceff1071fc024081d00a19b4c208a87f53080574800f4c0060dead00effcc0cd8de0337a429f53780d5a99bc34da0fff12bc1af622c0d5a252c0db3780c5b6707b4981800d153f82801e71bc06104040d11626f0742913e3018a6f4823ea6f0827d00a00cde50048d2c01e6a61951a4079c6f00018228dfd378180682f0742913e3018468aefd1783860d039042f0300930685e18d4d46817c6006340aef22f10992493aa13018124972faa8aff15e11ded00000000260cdbdbc783115fe057e97bb7b428000039d1300d15fe25780543426090ba0260314008982146808050980c68e48260e5d77907ff88578175de53de930000e8000b6004d0020006022002ac000002191b0d6229e003e4205d000000009e05a5ac8244d9740cf50c91b1ac4d94188ad4db0d3052bc06d6d531024050da6a0d9140d640b4101ea59b358802f9210ad4c4f066ca895e0298812028d4d416c127ea603512bc4281ac8ad4c0322121d00203d43366b281eca812c90d0280325784a1a04c3369841175314d09a9a585690339d2300c29fe20d7f8387b22450d11a60302a66de025ef628d460900a02009b4001427a00d800000000000000a04c000b600000d000000000000005086f034cde530001913a500dff37801820fed9bc0bbc3378360081bda05e03e37800c01a6f1b0d47404b6180502f0180000025e11b002100000005680bc31b9782a08d81a179bc1aa0634a63790c80bf530c6d5e42c3fc11b03540ded05e6f06a60609bc342c1fdb24e861b02f01f03efe181b7e8bc3644ff07cfe0d05e6f26c3227f83e7f217b4df6f694cde45e4f37a62f10d8301f3f8089fe1a9bc6a62f5378d5b7a654de680bc339b1f3f9044ff046c0d002f37e6a378d96080c0680bc8b786f68179bc9b244ff0cde1f3fe816f37b53279bd326caaf26fd137911694d46f0049fa98636af05411b034005f987dfc6f003002efd017b6020b40bf326cb2b08a7c2f02ef22f6a6278322800d4c494688bfc5e0b624fd4c06001a039e007e64d96561bdb9e35db9e024a9e7803437801f9ebc6f03003afd378d86a2680369920db6abdb27540060096c954c037821f984040186cb2b040326f096c3249275446031a0000958011886c188d28008560465b50eb29fa1cf8c000200800ac026c3aca7e80be30ac21b065629e41ef93423af40000002791e8361bc10fcc0c3659586c0377b66f6a6d94c00dad9692299421025b0c9249d51180c68000008cb6a1d653f405e0008c4360c469404600aca0d90015a05e403102df24215a989e0c990000a34b2fea34d9489e749900028300025ea59b25a7f104dfc2ec858831745805017b6557b60201780042136040bc8b20d822c83de26c5ec58284c000008888888800080000000000000002b40009791646c8313650622b536ca6006d20050d92584100a13018000506800000002616c258010080280261b6992493aa8f53018d00001194cb6a1d653c3a70a00066cde410cb40fb66f6a6d94c00c1b2299441b6a49fa98636af05411b0002ad4c311bc1aa0602fe9bc001800000000236004215f15a00cf01ed279300174020046c2267cad4db0d3052bc06d0810a86c00d0136108ef95a989e0cd9512bc02042a16c00127ea603512bc0d001361090f84095a13015ea133ba71fc5790000026754e3fabdfc57872e008050980c68e48260e5d4e3f957bf88578070e00000016c003a0010008000000000832361ac453c027c840ba000000004f05d1014d804bd43246c6b13650622b536c34c14af01b5b293112013641a8360201156817a966cd6201be4842b5313c19b2a2578049889008247d416c127ea603512bc001a980644243a02007a866cd6503d9505d92040ad040284c06341311156157bf942bc0455974022224cd6229e029a4c0ad000985b0966b10af0146f600002b4004c8da8132360c9b5009886c1886ca000461122226c4000000261492492186c7646c018667620821b060661b66ff8707f089066d4e9d8cc9b0d9bfe1c1fdb23b01af69b1e6f9e04c0a7bd39e004088088135073fe3c136141cfe191b01201010109974d8ba0e7fc789b2839fc00062000002800980001b509e80442bf80000000100000016d350bdb0105a05f98018433e178177917b5313c1914006a624a341cfe2f1a6c89e9e886ad0c79b2ba009be78667fcc9b2cdff0f9e383fb7cf0c83bee7f601e839fdcf531fcf0e81b0de087e607ef26f1b39e0cde10ff26f36279473db126503601783578d0e7f8018068002fed51ffbd936584ec068232838dec00308ad4c3d1bce88c45fe45e0277b26cb08a034098392ba4f60028009965fc8bc50064d96005039d1300c39fe2578387b250344c4417404c0605722f013bd8a003402f76af1795d0e7f8bd4005bc90005e410764d860bc4b7d86d9e369300c2501bd819514f7b3a47d9365840a41d8d0980c14c400292655a13032c6899406804c4a93e3c9def1e73c046500009839ff1e2f37d80839fc32362f0c8826ca651b0de087e61ef26f06c83ec9bcda6278dab5cf6cb4a6a03202f0abdb274b6a0178096d4ea606f3605f987dfc6f06f407dfc6f07bc9bc1b20fb26f360b2754001608008c1a0013104282c9d50005820023010000000980016c000000000000200000045368361bc10fcc20821b00dded9bda9b6530036b65a48a6508186c93f530c6d5e090004956a606f6817e61f7f1bc00c00bbc9bda04c49d50983d10cde839ff1e241b60e7f064dae83e3c000325b140000260309400400b413032c20280127ea64de0d5e35400c0d0017f61f7fdec00cd1dbbf411781043fc1bc190c7836989e1bd4af73cde45350deef063d405e126f255e4dea21bc5e4de4aa606f3aaef00de102de1a000132036a13778010ff0caff8f26d4000000980000046a6c132754003bc18d0980c6800000026000002324d stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1:=rdLv WT 1024 127 [] 0x2b30cbecbf17cacbb27f2dc5e98f7cbe0cf8e94f3558fe989ef97bcb31fc16319f2be6a71fe18a058cf2d3e1b31f4f6c7d067c7ecd5c7f91aa2c67783ed03fa1f746a8d99fd0fe313dbd53f22476eb2ee1f6dde48e5f8dd6825fb2bc7f32ad04bf6538feca31fa9f637cd463fa029f65dcd93e56c0491caf07f1eb8f7e4d8ff0bf8fb9618b395f009eb97e4f71fc17f1f72c31fe1af1672be014f72fc1631fdd5552fb92e3fb24c7f0746fcc47f9046fc90c6dcbe8746fcc47fb23c6fc90c7f853c6dcbf1035e5f236eaa5ec3f453ca4be901aa97a0db9497d364595ebd5529e011fe32a96f2971bf7a64653a023fcaa3fc6c872de52e37d57a3c66f320c7f63f8fe95c7b2f858ee4f07d137397cac732f08419536a6a29e574ac6f2fc4172a4f8a412fd2a2fc43e4165f5aa3fc8b0d79fc1ec962ed44065aad2a4f880c7eac43e5f71ac7f6338fd6318ff22c36e7d4d47f40949790a7d0bf62f8fd0f1d0bf07f29b8cbf4a8be905d0bbe2d8fb40d0be87f36fd0bd93cc7bf15e44bf13cc7ed18a743ea6a3165e9189e5e8316525e68b742f5911ef51358c59fc6011023d36
theorem stop_l_8_1:LV stop_T 8 stop_d_8_1:=mkL stop_x_7 stop_d_8_1 1024 256 11480 175 0x410005824614c8059ac0abc0804082000000000002802c0056d005929e208ac16000483c9e08200080208000205800014c24f08100096420029a00800021305c05fc578305800001325b0c0280780c00440055824f0a616c25855e22b051bd80000000280000001a330c000000d001b0000002c42fd4c31b57835823601cf7e3789d4c33417e61f7f1bc0575300800000f0c6e9e0a82362adac36003edf992a0d0a3fade3658203004ea99afd98fc3006c00001233530d84b35815780020100010000000281a5b0b0d66061a330582030ce7e4de043321632f0a8099efcde42251a1f7f378127ec618dcbc15046d9cfc151a000bf30fbf8de0275400c004de365ea378beff49bcc2fc3342602bd4261de2bd400009800046a00086c26030000560d00001ac132d8161acc0c346600600cb7ec87e04332162af0867fc011335fe63f2260851fd81f8258167a982c33fe25781a330302fbf06a66718018022c77e0897df80aea63305c07fc55fecc16b23f378cc2c537a5fa6f168a58cff4dea0cd30b06af26fd0cff864166f17df80a7a45e4fd4c2087f877b64e86af20067fca80001de18d05e54de995d4cde4d8619ff0c5fe42f69bc06ff8bd8df877eadbc9b0c33fe18bff409bede127ea618dabc15046c6de45f96fc43bdaa06c33fe2317f8055a9866ded3780fcc28feb7809d5003002379a017855e6f0067fc420bc8778de6c017951bc9b219ff0cde317f905ed194fc6fc97e19ff157fdbc6abce43f1bf1df867fc55fe5bcdea19a6f607e2fbf0c0079a98181b02af00d600040d80000000034179bf19f86a600c000417ea618dabc8563f8236001a179bc0031a05ec67e3780180177e9bc3d8a66de000009cf13b12834c89f1801820ffb6f0202808cf0c0049e14c2d84b01424f60303a06324000000000000f60127ac6007b065a8ec26de0182990c00000bd902080419489f1966f4537a6f00a00699243302ff295e00c2984311308182082000800000081600e800a61278408004a82f40010408b1d1489f182c537a6f00406ad4c86ad813f895e296d0a610c44c21080000060000020000000984b0e800530000200000000000c4a9bc03020fe100c2a6ec29801ac0abc000a60061486082000b00000049e14c804008058000003a01401fa9966f240004b0e23f1bc4ea6184dfa44f8c22fe37809d4c00c00c7a6f00007880068093cc628088bff541600804c27e45a5003001278530b612c00000010000000000140000020400d11830022834000004604d018f807186926f0c9249d50afff10a3f8ec302492755d8fe233fc25a12437a86ec7f119fe0e976153093c2585bec188d0299ed43d9168a766788241437e867e64d8600aaf4de05153f84921bc01d0140c57e0f6b300cd3da501e0000c0a22a7f2146926f206a0f64902834cc01b437591de34664d96186fc9bc1a0778660c8a000e23f37908946845fcde341980c001a6eb0a809bda3326cb07b26f029937809d50003c3379401ec37e0f63428fe0060400dfa44f8c22fe3780a7bd93659a2c64de00409e810980c684c06feff15e0d0000000099616fb04683135269d84c6b320686c05e68cc9b2cac260bf0bc0bbc8bc343307acdb000499613f52263445fe2f0467a980c001a6eb0a8239e68cc9b2cac37b73c092a024a679e1a3363eb02d826f2ac46602a9e4c7b4de22b50664cd829bc42ea650000f06182fc6f60018f6a61e8df8fd227c622ff22f015decb36a08de000d4792ca1b189e42d436b280208f21600701f92028d0fbfa822c1a478186913e300300319e78104790b00d4c5fbfe79131a147fe7812d860149dec06000141a6614c2d84b00146f60002d80056f60100000030000000b60000021984b0b5b602af05ac061d000a0005b0610fcc0208061b6a6d94c00db2d24a261030d85fa98636af06b046c0180fca89d4c30d05f987dfc6f013a980180680d804185227c636584100436ad4c864aca5780da14c21889840c2a64836daaf6c56000006d92a4a6d875b60c21f981836a00c36595820000036f3e7e3f300002402490032a6d58060946c195b00f0c6e9e0a8d1b0001f6fcc9506851fd6f1b2c001254bf7fbcf0c0d0b679e73086c2042073d40cf6c0bdb5b04b2451241929ed93aa0000190fb7e62c836a10400060925b50b61d6d831a1563cf2996c860ad20576684bede4d862a9fb6f005001ad8854d227c601002284017e839fc3d66d8d625781a98bb7ea44c688bfc5e0d66913e326cb2b00009250005f3f68ef0c0293bd80c0000adec00015bd80001755800049e632da9600a8117edbc064025400017afc41603400047c60bac00000001047840b0002f9f8bd7e02d8080454d227c64d961040050802fd2cbf86578fdb1ac4af0353174fd4898806fc5e6810a000b1a00001185320166b15aaf020164011822c003a00500820004008160068118060048408c20580002f1f914d0465000d04614532222e846280a7aa0baca01b194688c2c3518242e8460bac44146bb2841190b00d4c9174992046850000016000008c004581d002008cacdfc56863fc08000598c0040214001634000046081600e8010046402c85dfc5685ffc080598c56889fc4004620004a275ff9a118a0222ffd505d62004a351825dbf253630141a1182eb1000a9a11888a204642c0081bf2408374fce8042f39814bf789b082c217812c1489f182a5fa2f2082100a000002c00000232b37f15a18ff020001640118008b03a0020104001600015a58008c80590bbf8ad0bff8100b0ad113f8846081600e83180500580000003de04104401b0580091e27800dbd9fcb60bd000b97e2e1f8021e011e0004f132f17c01fc65ff83c5e080800008f012c2d86b0e851e1d000a3c09e21e011e00027a3ffd0f17bfffc667f83c5e0800000123c4b0b615609f4fd051e1d0891fc0d6051e04f005800ada00b253c4162b00001982c9d500058000ac1a6642d54f2b52da041040016000141a066402cd6229e0402c00866102c0abc45612c8400534026000b00015834000002600000855bf9b6802eb06c17180566c53c00009b060000013c82096c3000561b0277b019a079e45e5b50c015f6ad7605e5b50c94f015f6a2ecd0bdb4796d969ed80808020102593625841790400420a002c0056d0016414f101010040100580ac000000011e408b26c741489f182c208021b56a6432562578a5b42984311308185005800ada002c829e202b8fc0200b0829e1005971f8056000000008f1211654f1d156508f058aa7e8bc022b2047908296217532801047ea60b0cff895e1a11e060b9e0d4c89f180180253cf1a573c054a6004924ead625781ad88408d1489f1804008820808a20b276b0580008f8c16ca7f0a9ffb5808f21005bbf5b3f20b00000222ec8059653f882a7f8341180604082ec000000d25b2c9249d200008cb6a5d653ca047a59b0056afca000000800166b114f034017580108c68000000004f0580d0230058010232016594fe20a9fe003402305d61140e7c904046102c0000000029914258009249d5ac4af0d059109008d1489f182c208008208342000000c1000008c2985b0966b05578000c0005b00400c050000330180000005b000010cc2591b000f6420010012493ab0eff12bc0d6c11a2913e300801082083451b0012493ab5895e080442345227c64d9610400020d14018000000000000001a17ac6018001a3b00c0000000002002002100006800016cf3ca616c258439e027bc873d40cf6c154f36bdb5b0432540360243e7800000dbbc087f3c3de0873c14c24f00000a8740025848d885ea982297ef136105842f048960a44f8c152fd17904280164b640002c92d90b547bf83dff10b502f0a8b47bf83dff105854c924f298bc058288f7f00f7fdb1005886ca009b2c00bd30b07bd45e1b20b526005ed8a8f7f10f7fcda8586c8b2800000d80b07bc08206cbac0d3c1b05e800480082c102f1279478d812c9b12c20bc840858280bdb0553cd904105a800049e14c0000800004000006c1605e07bc08002c3679e532da97ef29b0008048830a44f8c14de780675ff73c0018000000000093c2985b229ac0abc0000d095e78060041434b01b69f3c34c3de0c000d941b64a9643db2862d360dad96850c6e313fb221915370dff86bf826dda8000bd3162f66d8bcb1bff862f2bdb17869960df600bca600d8017f600a9ec40182ec8000bc362001791641ef1362a62c058c4f6c152f36bd832459bf116c3aa9924145a64321ef136108096016313db0569b20b15a6c28a6d2080000006d446011400006c0230f7806d53017d60001b51d800001b2bb1b0230f78d94760118000360a9806ca5908081102113624c2c627b6052f505e0ce896c92980ad92f21ef101026c0b189ed82a5e6d7b06d83a4a842600022f36a2f0da84c6cb1bff895e02587b08b05d8200002600000da81b61300c4405a1b521b020013000400560066d3aca792ed4eb6a64d87594f01ed278ad32783d3 stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8:=(stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8:LV stop_T 8 stop_d_8:=(LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8:=toC16 stop_d_8
theorem stop_n_8:639=stop_d_8.length:=by decide +kernel
def stop_d_9:=rdLv WT 1024 278 [] 0x1b1c7da258fe29b1fa6cef2bc623a5782fcc467cbe85f989ab97e0bf311632fc17e63aa5ec3f891d04bb87f0eda097e0fe4c3412fa1fca1e825f82fc045fcbd85f98b0cbf0e8fe01412bc17e022ce5f82fc046bcbf0746fcc47f95504bf6758df0fe243552fc1fc36eaa5f43f853d54af80505f483dc3bccaa5bca5ca4af19afcaf0de61fd7a525783f8c8ca4be87f2878ca4fe0de6b2a4f8d6c6fb678f72104bf1154bd1a949760ef3520b2fc1de6a43e5f43a37e6237e0282ee41f61ee6b62fd9ce37c3f4fac85f83bd0aa5fac525e83eedfa5ec3f606c5f8aa3fa523de6a3f76a17b0fe91a1770fe26ba17d0fe18ba17b0feeda17e0bf65e92f617ecbe25f82fd949ecbe85f9638ff2a8ff148fb9a8fe9ac5f99685783a37e623fc8237e023fcaa3fc523de6a3f761fea0dfb2f8bf07ef9bccaf87f0e1f8bf07f0a18ff78f9cbd87f18f8ff78a1cbf1046fc047f5547eec37eca22fa41f61deaf429be1fbd6149f6718df6cb1fa1fc5ef0a5ec3f8c6e14bf27f8dfcdf1ee411bf01752fc1deea6665f43bca4c7f9547f6c3fd41bf65117e0fd278bf3ac29760e8df988ff208df808ff2a8ff148f79a8fdd86fd9445dc83f43ddd645f964c6f87f11f90bf077a25e3f83da07e87ba24327e87d40fe0fb49117e94297c0e8df98a0bf208df0fb011fe42a97e291ee1f66a3fd41bf651fdf0ff428f7ba8fec9c5f942c6f87f0afb8be87f36b8bf66d8f70fe14b717e2871fc1d1bf311fe411fe291fbb0dfb28fef87bdd445f503ec3ddc7a5f92fc6f87f13b9e97b0fe32b3d2fd9ae3dc3f8f8cf4bf6698fb0e8dfa8c787f077e3493e0f7e7295f6b71fc7ce3f83df83d65df33c7d87b8b7a0bf07da104af808fe0fb414977351f9b0ff506fd947fbc3fd0a3deea3fc2917e0fd438bf70f4bd0746fcc46fc047f9547bcd46fd947fbc3deea22f681fa1f7c2d2fd99637c3f886cb4bf07e96ee97ecc71ee1fc56e5a5f90d5e5f04e2f4a300882d3d7
theorem stop_l_9:LV stop_T 9 stop_d_9:=mkL stop_x_8 stop_d_9 1024 1024 38851 0 0x592d90000b24b6a0581194802300b50bbf82d41eff585a84bfd5e00401182df9fe311fca0b8c261f896a99c022b00058d1cfefe17a157f4c0080200811602b681657a1fdff305929eac1c17a492bf0ac0100004260b7dbf8af06082080258010abf81d3000583dfeb0584bfd5e000c617584c0b0cf50058012190b56aff87fff10b5184fe2d530016aaf16b5800b5ac598c99eb980b6aff87fff10161598164e86000b0d1985f0b6b59fc403f834660b6b3f8807fd0c1691bf6882fd983af000016096fed962b37a591fb982f8187f2c057b980ac216d096ff99365929e2f53f6b38fc1025bfd69e8b3315e84bfc57a0f7f5663d0b5645e90f5a7a06613638b034f00d620000400408216000346637c087c0180010cc31880b0218ff021eff01a038704b6592493aa2305812574cc119a16047a9a964cf4b507bfd647a12ff57c649af42c01196d4b353f86aff15acdbf08d49f5353336309b0590357f900d4fe200004002001600008199ac401643dfe0431fe001a066a033e00c0008cbf0074ff4cc33d4b66a479cc16b2f2c92f52d9a885fc0ebf8c9efc590647f2499a96217f03afe10b334fd227e0407ea0647f67a6a2332d403afe010bfaa6cd3f008ff98c93598d4000cc08075fc80217f2a0000163466e0bd502c42fe075fc1a0cc00cf805885fc0ebfe8602d217e903f687efcde0334c67c00b00ebf8042fe1802dcde08cbf7340265990982c2bc265996407f057c9cfc6237e04cb33002111f7e00098b334c583dfeb0984bfd5e0847fc8585e305eb09800198164e86af20101fc867fc00002c68cdc0e05901fc25ff8341981f0000b203f84bffd0c05a3cfd1d7ed0f9f9bc06611ff38016101fc04bffd0600b77771cfa1d3f3783346420fe03319ecb8fb2ccc0180c9fe9862ccc31759255e6b0c08c30fe31f0cb60bf85dff0322e33598c305864ff8cb32d82fe177fc20fe196fdf8b661ff6f43f27774c9071924b2491b508c32362d5b2d4230310d8b104412da9600000008c08107f01977e1ca848402321f06db05fc4177fc308ca8b46194b0088346a0b274304478bd4c005eabc5ed60bd8c02c681182d85fe175fdb582f630b6908f8c16c2ff0baffa1b82f53032cfcb461f9100ff630592493aa046005aeb62cae8460161089d52c00000011806041fc50381957e5903008d4d617f882ebf80d430fe0c58080441a3501301a84c00c8990356b7f8af00c84d4cc0018c0004cb5331307bfd626a12ff578384b13d7c626b58132000000018000016c00063002220c2d84b256ff050c7f8000cc60436fe00a62220c5adfe0aaf0006046053086dfd4330cf01a8e5fe63002490353e7f834ff00c81cbfd5196b9875a96187cff00d3fcd67a1fa924e196533598c99e63266a19f3fc1a7f8432ca3f2111a800000006000004616c2592b7f82863fc00064b021b7f0016c0006300111110627cff281a7f8003014c104628478b276b00160011fb982daefe20bfcac023f305b5dfc417fed60b45dfa20fc3ebfd0e5f823c02f42efe0bdac5eabc0b31e958bd4c38bd0019892c00000d642c6999000004580008ccef816fe82eb0022cfc0866113bf9baf2f466580000070e699964926b25927bd3316081a5ff53ecb267a2eb24abf45603f7307a5b61fc413f846b10b3598f434bf92ccb6c3f8827fdacb4ef3fec9f53ed0f7ed0e1f800cc0600000d00336c004cc3192c3636c6ebc800000258000008ccaf812fe9365d600775f81887e455f86800012c0868cc5eb63fc40ff834066d8ff103fe43799f8c8bf451fa1cfc3e3fd0ddf8ccb6c2eff9892f6306f5f998c497b1924b6c564951a080010001185653c56b20fc958230d75f580388d6b00cc33d69ecd435bfe635eaa789249ad5b2fe205fc26b267ae60d7b65fc40bf8f2bf37afcc7bf635f92b281adfd9e9ab5e332cd649579acbb925bbbcfca64acc6a00066d8650057aa00703999af0c0041982b068cc008fd646d43aca78f23f56b1cfcdfaf05650671aa623f5830d9640ad5cde35dd7e6b201af534260af67584c039fc57d61300e7f7b7f8af127eb889f81330078df804ac00259331307bfd613097fabc1c2586309ebeb098000040056007039980e7f0c0041982b068cc0f80ac4361d653c9e27e0d7f6b18fcde89bf01580cf5e7ac4360c20a7ab3e3c6b10fcdfaf226fc02b001b002c800000db4b0087a3c0306c16010f3640bdcc0037a5808f843e6f4888003600e8822226c17b1b602eb25911e6c61360b034f00d6200005800000003411ee07006000411e689dfc00000037c1df000003000001b695160466d4bac6c019081180006f42023ed8a088336a2b3629e00004419b52096cb159b2593bd82c000560d199365929eacb7b0403300af44eff5917a987000336cb112dd612ff2af19b60f7f3580662e36c266061fc5b2c8ceb31b60b235b65b67fc407f8030719b69998187f2db3fe203fdbaddc7e2d877e86bf0367e444031b2c053db02b00000018000000db4b008783c82236065d63600c021e6f40b056000300df077cde84c057d6133b965fc579099eb2cbfbe5fc5785be6187e0003b6fc04ac004b0e6260f7fac2612ff57821cff09618c9581325b0c561b277b018000077c2bd077ffcf26c3253d58b5d82b00effe3b7886c18414f2b11aec056680effeb4f4b2fe1c00430fc0047eb26d247d581e7f0cf24d3d40f3fb3cee69ff553c4924d6ad37f0fdfe12be78fd6403cfea9b3cb27cd469ffac92af3598c9bb7e5a853fcbf7f19ac9653219e855fa9a7fda6fe1fbfc719f9bb7e619fb0afc8455a92d86492495277b018000057cacae8079fd63e79646d418159ed46bb02b1279e5b50eb29e3dab5d9094d00f3fabd34ff87015e8a69f57a981f1c0ada002316500000000000022c2152fe1a008d40fa0bac0090811844efe6ebcb1b9960d6229e0043be16f80593b582c00047c60b6d7f8767fdac04790b028ce3d3f3b9000001d7dcbd25b2c9249d200008cb6a5929e00000acba00008c2ef9fae320b01a04600b002046402cb6bfc41d9fc097a008c1758450308fc904046102c0000e4508466861fc017cb06b114f00037c1df1f7c13aa000002c046d02c011b6dfc5c7f940103c3f02317adb7f59bf85e831fe17a177f048c23e12f80593aa000b1a000008c16fd7f176fe5040eefc08c5e85dfc2c1eff585e84bfd5e048cbd4c38332c0bbfc659923cc60b0177f119665902ffe177f2e2c8bbff8cb32c817ff05dfdda7e2d837e863f14cfc767e383f8c003302c4b6190411980000004118cd608cc2c2efe05ffcd82cce32082330b0bbf817ff6c305a16fc8757edc60b2754001608008da401182c2efe05ffca081d1f8118bdd784177f2c05ffc2efe048c1be10f8bd132c057a84c12bcb2264b3ab6ffc578b8b20004c50b18c0002589e6a2c1eff589a84bfd5e26423fea16260fff8c4d6b1320104001600015a5808c0003a0902008c80590bbf8ad0bff8100b318ad11ff94008c381cb175b7fe1755e4084208b56951fc5094fe19e4b32f523cc60b5979648c96752a3f835ff17164094fea8cb27cd458547f00d7fcd6423fe42d53609fc6533598c8253f98d09bf52ca8fe0d7fc2165827e43190082000b0000ad2c0023201642efe2b42ffe0402cc62b447fe211800074120a00461c0e58ba547f1035ff20585d4c2800bac80d3c877eb2db8fe1f9fcac9be841fbdcfcb6e3f87e7fa79765f8b5fdfa04fd5868fce8f2eba79208fac237f3a3dc00200800400080902c94f13be04be050a7e04162b0abf80008f0592dd600002330d62daafe1f7fcd823305b55fc3effb7582d097e80bf0dcfdb0cdf9985302cc24003586311103e617a157f0330581097fab05e83dfc40000580001583466e70394c0b253c41421f8560b2492754725846000d8bd5002cd14000853bf81b100460bac6c500df02e3011066d456229e1b50c3f80004419b5045608000000023c164a78802cac8586ebc4581ebd05800000002b690460baca79417195940005b75e2acb0ba0c3fc33c9669ea11e0b5a79626b259ad5a9fe18ffcac5933d51e597d45b53fc063ff08597e7e4aca030ff67a6a2cae6e59ac92af35aa6bf3f05847fca64acc6a0164924ea8e8f2c0c3fd1e004562f5400b3450000ac05a823c05d60a794004f805a0efc159408f8c805902b54c27c016a159a247fad077ea6899015e426095e59099eb2de2fe2bcac52f8258130a5ff5782160958004b0e698b07bfd613097fabc108ff90b0c613143fd613008ac11d1e17a4c0080200010000202eb04780b20a7881f0000b419f80ac023c0161053cac61fe7002c48fe419f80560000000000000222ec301cce858d1fc196f431fe0326f410a3fd1e04083f8316102417619117602c6a802417aa05d640bd8c824b57640023c160453fe010d3f880001600000004011e1cc861fc401643dfe0431fe068047a81c018017b7e02adf80047fa00236cb28000000000000960004023258d46d9a8cb1ac453c1a011903e96d4bac0090841464164ed600000000b13bd82d6efe15dfc5cb7d5611f182d6efe15dff6b02c4553f243fbd92d96000000000400047ac0232da964a782b00a0b00473a11801601a04600b002008c80595bbfb415dfc02b20011900b3588a781c680460bac21039502f4fc9041051e924b24a8d893d82d5b2c8000008cb6a5bcbfc5abf84b3d8500ce36c1eff591a84bfd5f19ad430ff1862d530e0006648db2743578cf6b033d8cb35e84cc13bf963446166b25b1b7b196c57f0b5fe020e33d4f326cb62bf85aff21baefc5797e5a0011b659400000000000000001008c963411962c57f105aff068046a070060040828f496c3249274800000001196d43aca780140015eebe32b2896cb0022d76003002000464ac1117616c259ac453c34b0232da9758450440f634046003000961c8a10593aa000b040046d208c16f57f17afe505c605f280000bdd7c65852132492754260302492755bcfe2bc1a0003acfc0c60013d2c9ee6a5e83dfeb13d097fabc4c8e1fc9d2c9ec64f6b04d4060000000000222222252de7f02af010002801a04653530444444a10d3f8114ff800006895fc2b433ff864924ea81fb180c1033ffea32f4879e961887ff0095fc935924b224ff12493aa87ff04afe02f9c53259acc7a6798c97d4343ff8257f1c07ead5e1faeefc46ad8d40600003408c0612c869fc08a7fc000000000022222225287ff10257f01a987000a00680232b51974006c497cf000003658043f9e0c3f83de1b0e78043c3af039800113bf9b0b4c3808780d6069e07b6c5e800d85d6121c2984164b640002c92d90b54cbf84fff296c16a05e450b4cbf84fff105a00fc1a1f94131fe2d75e0b5cc16a2e7ff785aabdb0089dfcb54c38b58c5e5b278be36c5132fe027ffb65005c673ea4d1fdbbed880b525339c5e80003c3c164c000080004000080b640bc583de0db814c0b3fdf8021e0d97581a781cd80125302f41df035812124b24a8d893cf05ab6592491b533bf82cff042d9609a7f0d3510d96a19dfc02cff3ef51b162579e428b33bf82cff21cf02a5f92754c9796c9f0f8db1433bf8059fed97be782fb6ca4eb63192fa9d273864a6a1332c37ff57a6598f653266125f6031bf931198b0dffc2bebec218dfd32ccb2167fc37ff22cd7d97ade3ec26599637ff0b3feaf3d9164c23ffd88b0fe7e19df80263642646c5857804c4362c02bc04c6cb1bff8af1b17cf17179b23fcf04b0000000100cc98dffd5e982cffabc0220442be1af8980590f5304478bd4c005eabc5ed60160008fd4c16a67f0b0fedac16630d0982d4cfe161ff5308ff82f530b6a659fafda004101300202bc00020260b533f8af1b038104800000000094cb533f86982c3fe84c23fe48b0015f0e8985a36c99246d48d31af26ca64ab666001c08db4d4b266d96a0f7fac8d425feaf8d6b3b654b464024aa6e0ff0e7fe124aa61194cd64b20036a1300000038da80980d96a2e7f10af009636ea016c000000000985c1fea9839ff9070e086c26b5b604c36d357a986c0fd4c063475fff95e855fcd6997b9abd2db07bf8af425fe0af4b0e5653dcc003ab6809866d3aca792eabf6a718af4ab2d10004100472413001173f8857804b0e00003820120000000010d93adb09d3c838744e30d8004c164e860002c064fe23f7305a8ffc193fb4ef8047e60b51ff8327fd0dd47e059f6fda18bf047800bdac5eabc0bd8c5ed62f5317baf17a00199625b3a433aa18033200002c496d7599d15f216aa3ff064fe360b5044660b51ff8327f081614330b09ffe6002ca36580a3659532284ccb026fe4b3127b2662c026ffd8095fe9f623316009bfd659f612bfc9665969fc026fe87c9af966becbd6f1f612bfc9665969fc026fee9bf2675f9ec1609ffa7d9f4fca57e333f0c1f800336c0009bf8012c19a846c595b2ca033010d8b10d94005f1988f86d4b4fe04dfc156cb2226ca08b19813ff2cb4fe04dfc12d40d7f0595306bf8525b0c9249d503f730181257730158692f3996d43aca78ad5d9f9f2fcac4126fea9e96a6600ace4e9615ea6a5eebd53d03301b000a019e81c1b043316b0020000202000013614cc6053090009626c00288c9246d44601cfe449255b3300008db4d4b266d96a0f7fac8d425feaf8d6b3b654b004601cfef37f170fe1ba7e5757f1831bf12ca675e532662c6036001403370383600a0cc06c0014c4d8b5806c2197f050c7f81b09600081b00000050000000043cb97b9d039ec0000001b12a104bc586c0c3fbde36a00d7f0087871baceae66d6b00006c142d3211b1278632092000400001000000120001458000012f0e42c3990b175e585ccb0432fe0431fe40b0005000000003c3c179a602f35087000361500bd03b60058a000000d80825e21b0b7bc6c21654c0b3e1f8d824f0c6a4b65a89dfc000025fa07b20800000050b025e1c318730c612c8d8432fe0431fe05b00004b00000040000664d913057e3f8af096d433000009ebf30000130b23c841fc300000b163fc347823e2dc2fe1f5fc182c2c7fa3c16e17f0fafe107f0c47659eefc1f3c0b1fe760399ecb030b6069fec1b6105d85305abb0905abb0902a04812602f3510008f02c9d0c52fe55e0bd0aff95000020047b82f540b70ff87b7f68047a8b2ba9816e1ff0f6ffa181647e59ecfda2f023f3ec27fe700b046832d647ecbe2f04ab7fd9a00025e0802400000004b00063093c5d7961736c00284ffc00012f0847fc42bfe0452fe07b216000384870c62800197f835fcb093aaaf2a55e489d500f2cf64b3de9c08ff9604ea82f44b2b8bfc3dff8692f20f772a6575dd301afea5b8bfc3dff94dbbf69667e0d7f3d5f82f3f280cbfe5f19ddc1aff59535b4febb945956c1afe59ad46d6a13ff599f835fe351b1a9a8f20d7f2c9249d51d82c09249d569ff8837f69517a1e79479e7a96d3ff106fe26d1f876140b7feed45956fb2cd6a680b9f8fb51af4ed4d02dfff69e96ece197aaecabc8522f5d3128f9ed53d8dda936873fceeb568208002c0002b4b00000740018c24f0810009603d3f29b184023cba11ff03962e857fc2e8a5fc810002fafd40592493aa3a3c2f437fe9800b5d578bd5002c2112493aae37f112fed7602d411e0b71bf8897f14595d4c058df967a3f05d7e5023e320166b51b5ab02fce2c6fcb8d6b3d9a553f8fb5689796014760b00001742c09784b0e10aff85d14bf90ec00003a000e2af818c24f09606f829a3b18c107c0a61acba387f2ec629a26580af50982579644d4b035fd5fbfe2bcbcf16a090001160004d45956c5e59015e44d0f925b152fd45802610affa84c52feaf265ec8584874ca01600113000019e5a6e4b001f3d9040000000000900a58000cf0ebc39840b175e585cdb00053000524964951b127b05ab6592491b5713f889ff1b164665b52dc4fe227fc259ec280336eb6655e6b509ffe7dc649acc6a219e58051d820000000014b00019e2847fcb2e6d8011d80400678423fe010fd8008162800001097f9578cdb07bf9ac033169b6133023fe2d97ef19d66335b7199811ff2c98fe0b1fc6c5b8211ffcd36c5811ff336cb263f82c7f6fde11ff16b03f3cdf9b0bdf80018ff835fcb1402c7f004c7f12d65e2491111247b2d7b2c92f2e1dff263e2f12c81afe5263f82c7f2f62c8179531782c45e52c98fe0b1fc5a7c59595ff614063fe2fcd405e6da823fe58fbc92dafbcb03f595ff657c92d9af916a460265ea233b88bfca5e40007008cea22ff7cff8bc7f197d55f7e05c7e0234d4b46b9c65a83dfeb235097fabe335a873fe32a5846532592a3faa625e4028122f200005ec00004df00009784b0e10aff8114bf81ec258000c61278445fe1c002befc03e06301ac519e18051d80c0002b476000174000678430b60a68ec70d60a686ffc0ecf17423fe583b80102fbfec0e18c525b0c9249d500f018d16bfeaf5352f7357a580aca6492f470fe00001cac9790796d43aca78ad579f8c3fd5325ea63c9f9584bc300a4ef603009784b0e005d4cba58000adec00000ba0000012f08616c002bcfc6303580be2b419e0080200002080003d800c612784ebfe1c011d8c6072006784b0e10aff8114bf9030dff6070d62800000000018689537806041fc4b203c5f8195185ec5f278005e95bfd42f431fed9642ec6a17ba7db2cae84ffc58c4ff034d4d103f8356abc0e20b000db7e0ca6a17b187062f540001e2480000000000068b00001e6f70d4c018057c0783f0dcc0f7c1e0e42c3590b375e58dccb06b034f00a3e06b0d09ff80b01a478016000001a08f00c03be00411e102c0000a61cd0fff81cfa3c00b0d6069e0000f66df2020800b0000002008f0a6402c881fc0abc0d008f00c05400543f02994635ef93c00b0869fc08a7fc00034f87b68000133a433a432000001644c91b6fce9c85abd3fc57885a820b00262481617303df4c104ffc005865fd41618ff6c40a16d84c0590f530580011fa982d48fe1d1fda023d30b16864cb76f6000001747ee226580af2264b3aa91fc578800002649c0144000001717ee4c164924ea80980115e2c912493aaa47f15e2e0b2ba013005a91fc34c1d1ff44d4bd04cb3bdfa9a004d40581a8d0d4996e422a1fa9a1bff025f4c002f42bfea17a297f5797a050e7c05b1fb899cb0087fd5e48f2982c087fcee99dcb215ffc21ff71704a6e5887fc2bffabcb88ee7e169f8026000b1a1305887fc578340004b0010abfa6005e887fd5e582bffabc0827c15f00026000b1a1305bddfc578340000042afe074c02c1eff585e84bfd5e02f6317b584c0cc058261b699040000000b66da6319ac13316e07f10efe6c10991982982dc0fe21dfdb4c1676bf36991964924eaa3d4c160807046685811ea6a5a35cf4b507bfd647a12ff57c649af42d1e804a6a5b7ffc39bf8ad2a9846a99af53504000001160000809900b2207f10af000200080800009ec6074c00b0b7ffc41cdfc80208b0d7a04cb65abd4cde9647ea60b1a27dfd5e932f7357a2c1efe2bd097f82b217b180e02b085b404c9b2eb29e4bb538c57a55969305800002026402c881fc42bc00008b0000400101000013d4fbf81d3002c3581a7803182004da00200002093316df7f10cfe6c104998b6fbf8867f6c3059d6fcd85afccc29816612001ac3188883317a9802c9d5097f95782f41efe6b00005813ab582cc62755bdfe217fc1a33211ff02dbdfe217fc41041600ba4f2ec6008020001024000000000101600a620c5342dfe2b46cfe0710165d8c45934000a0001e2ca000001e6c62c3590b0e1b996375e4000000000034580000007a86a600c0423fe02e4fc753f0d25b2c9249d508f058000ac217a4bca3cb6a5d653c56adefce97e562097ff54f4b57b9802b31e85ab22f5357a1e7f54c82c06808f00400000000040b002000020200444444a0018c004014d232c9249d51182c100119a16047a9a968d73d2d41eff591e84bfd5f1926bd0b004613ea5bd1fc5cbf8ad5b9f8159f91aa644affa9a82c0049e6c60080000000004058008888889485bfc08d9fc0d600800000808000a4160088f3630058000000000000d04780605d80b6bf0208f0816001c00a645082c0049e6c600b00000000000001111111290b7f811b3f81c100000202000ba02642d404c0080af0005902642d5e4fe2bcad81c16a096004ca48b00002610b7fa84c6cffa4ca11ff298016a1d4ca1633c299054b00000cf153161cc85875e0b996175e40080b3a0720008000000000011001010282c9d50000000162492755bbfe1d5fda0023c8582ebc847fc589f904160088f2ea600805002c6a62c0000040023c80596eff883abf810589f9600208f0816002a6400a0b2754001604924eabebfc57834002652d30500016dd7901302c8f2107f0c176000163b7f868f0b7c5b75fc41ff8313b2c077f9bc16dd7f107fe107f0fb02c743f066f03b7f9d80e67b0b1a3f863b0c7fb6015d7eac3f760d417ed820bb0a604444088884ec0a605e7d809310008f02c9d0c95782f4907ff8123c00413ff20047b81c0b4b7f84eff687df08f37b82f5302d2dfe13bff43591f81639dfb4de047e7d847fce005896ff013bff419647e5ab8fd577ea9bf535f8a03f26efc808ffb68966f12f018835fcb9780121a827fe43e196a687f057fe062c490dea59a1fc15ff850b0e67e0a2fc4bc9bc9e0eff8cde2c96cde2c343f8057ff2f03194c7e44e9f92c7e1942c12cfe1a6a13ff43e18687f00affc83ffd5fb70c7397d91648da7e72549838d457e577064ca0005dfe05f09ff9274357907ff957e83ffc0f4807967b259ef4e04ffcb000f03813ff2d2bfe13dfc1a03bfceee6f2149fe9d306f2d2bfe13dfc9667e0d7f197c72bf391f8507fa6f0177f83bfe33bb9bc94cd64b5fe9d3378b25b378b12bfe027bfe8308ffaccfc1afeab3f8d4b7ea53f1ac95bfd8cde6a3c835fcb2481e96062fe2957f1d96007ea3c1e96dcff108fe21be3bd062fe01afe5b73fc423fe86ec69f1c6fdbcf018bf84b0b7d8b57d8634fd00aaafe3763591d9a0317fed3d2dd9c32f41ffeef55e1d917a20eeecea61afb6853fcec9882c9d20002c8489249d549ff84e7f69c011e0b49ff84e7f04d0e27e09efca047c7d802c49ff809cffa063292fc89cbf254ff4a011e2f427fe0705e81ffe17a5780bdecbd4c38770164e8608e8f0bd260017aaf17a0fff08010008f05a51fc267fb5d8047c11e0b4a3f84cffd0dc17a9b4f816385f9c0fc273fd17811f1f600b128fe0267fe8373987cb551fc6a43f509f8d64a5fec7d847906bf964924ea83b38b2122492755b4fe213fc7b216e4129ffa9a96ed5f4b503ffcef4af077a2c79e51e79ea5b69fc427f82680f6a4939f5358c24f090d7fb161a7f3da88a7fcf7a0633da89c3f3de96376a4a7a24ff77a4a6a6800996000057a84c5f64b5ec1afe095e591338da7e149f9d4b1bd5f4fe2bca0d7f16a082c009850800081616d316197f509863fdb1065f5053d7ed93280590f5305800000023f5305a4bfc2dbf8034260b497f85b7fd4dce41f2d527ea3bf266ff426580af50982c113259d525fe2bc040007be00000ee026a0164924ea809801602bf404c008af17aa16249275525fe2bc5c0e70595d009802d25fe1a60b6ffa26a5329f2a0b26fbf534004c01616ff29a88d9fca7a57299622f94d44f1fe800098d909816cbec26365bf9fc578d8bec000004033260f7fac2612ff578211ff178c17ac2658000066da6af19b7581994cb66d84cc09ff8b65fbd9b69d6633598c365a87fc2e3f8d8b84cb19b625936996a1ff0b8fed93be2c9bcfcd80013200005790988889224497d84dca8afc96bf37b8cdfc8de5a87fc15e45f6000000210001020132d43feaf4c171fc815f2afa8cfc14c9fb6002602bc899607f9d5affe2bc4000000000026581fe7002989f5d7908ff84cb015ea013607f8776415e5889a9606bfab5ffc578bb272ca00004e40004874c5857fd426297f578907c8262fd287e4ca58013521fb2d415e1c3bb216a21bfd3000fff10dfe99dc22fe01ffe0845fce983ffc12ffabca7ce48d308bf9e307ff825ff578c87e23e53096fc0464957a91a67708bf92bd411a6a117f0e8d40fff8c097fd5e0e1d1904954c1ffe097fc25538d484b7e011a6a5a35ce32d41eff591a84bfd5f19ad429ff1952d1a84d19ad40402bc26117f3915fd80000e002117f0e260fff57a604bfeaf07004cee117f07ff82bc47caff608a1fc93bf04c057a84c22fe7ec57901322e5dc22fea03ffc02bc8b972bfda80000e00002117f0e260fff54c097fd5e2103cffdf000099045fdcbb96a03ffc02bd5d952dfb201325ad6dbe41abf93aca64abeb06afe99dc85fe4aface0d5fd33d642ff143f83c7f047eb20df8242ff3a6287f078feaf2df39375fab261b69abd4c3607ea6031a38d5fcaf42afe6b4cbdcd5e96d83dfc57a12ff056492c893ff41abfabd4c3abd217fb6287f103c7f00eacfa02619b4eb29e4bdf6a718af531bafc57a02015e13217f9c8afece133b90bfc50fe0af25f53fd80000e000242ff0e26287fad303c7f5783883ffd2f8009e810980c68e70132ce1be9618287f00af3d924b3de804c85fe70df485fe18287f00af24e73d9000009a0000002185b0ab2634fd0718c2f8ee0000098002c684c16f7ff15e0d000120130000161baf4c592492d808a3fc387813ed78064b78f08bfafbbe6d30fe137fc6c77832147fc3c9b0d30fe137fc8f77e0ce87e291f8d806ff1e099ff06ffe78f35e18e633dfb60c4c3f809bfed83ef1e03ec839fc037f8f1b4c32d93c34cebc4f9524abcab6d7871abbc96deb77956d30cb6a1a6d96a0f32f5f9b2dc1c6a6c000bffc03faf6c02d7f00417f506c03c0e6bc30276df5ec655a7ddf595d1af36417f05afe68ef0851fe0f77574caebba6e4d86417f05afe433d9f873bf146fcd009fdbc05ffe0dffcceef6f2ca92c58bfd8dd6de21b06105fc02d7fd0c663f268ab7e41cfe013fb79a0464d7a88c6bca5ea231af7c3f8bf7f078bf2733f2352c00046a1b7f08d75e001e354c46532594d75e8ca0079ffaf08c9204d3eb079ff1bb9af9738d7953eb079ff1ebcab4dc6bd7bfe17bfe9f5f5f3c1f9d4fce57e23073fbb8d7971af7fc2f7fd3c5f3f160fc958008db0ca00ac913aa237159f4e6bc31a010ac11957bfe20bdfe022ac08ca995d4eb2da87594f15a723f056008d41cfe63ac186cb52b14f2065bf26846a096c3249275446031a022004ac08cb6a1d653c569c6fd58008d4186cb52b14fd8d5af64d08d7408eb4f75e1c05642e891fd5ea75854f4327e6b011977997a88c3bd65eef22331f577bd7fc5f3f85de4e27e000194fc11a88ffc00770232891fc5301194d41ffe8ca091fd19249a7d67048ff19ce778ac247f31877953eb08247f8c87defbbd80fe17dfe9e5cab4de2f89c2fc1778ce7f1b01fc2fbfd3eb77731df976fcef2a9fc6564b6192493aa39ac46983abdd782b2ba23018d00111568d580fe20befe0158008cb6a1d653c2a65753ad5a703f056008d4186cb52b14fd20357f58633f26846a680991b5098d793644d46bdb54fff8af0b976d41d7800009b0026ad786cb513ffe015e4c57e5d3f24b2bdf952fc935360098429fea130d7fabc1c38540d60086dfdc98019ed84000033d370391af00700c61040038002d780010019e1d78630d6286bcb0b9b60865fc0863fc0623f09614000033d33b877fc003800700179ff88503f811f00089849e1d787000a63181c8006784b1c7c215ff02297f0261bfec12d5f96003584b08c3fc318a132492754260302492e5f5541fe2bc23bc40007005a004d4a6fb4fe3cb5141fe057e86301fdbc6950fc9353630384f75e1c9e853fd44f435feaf4f40a13dac004d7ee233d3005d2797530e5dd780501fa980c69300700702ec6568ef00000097cba0033c258abe10b7f8ad1b3f810f3f84b2e965d8c184fcc17e512c80a684c057a84cee2a7f15e44c8a9fdceeaa2ff15e3b9dd41153f8130a17f57807008cfc003af0e2614ff50986bfd5e4c0c6a0bd60004c854fe27ca9f7be5a8a2ff00af5ecb97e54b2b9ff6a0233f0b2fce980000cc9b5001184b6a0337dff8c3ff0e70a019c6d83dfeb235097fabc1dd19572c11a86dfc0000336e3578cdbac0671960709afcc9bf788cb299ac91231b6a4ff083fe12d9338f5f9a66b6cd7866a4ff083fedfbddddc9b00023112daabdb2abc90da88dd37df7cf8f38d7936404656bc08d5af000704654db16bc5b56bd49fe107fc38f2e289f8008d435e0465527ffbe3041ff6c28f8fbe11936a0bdfe30029fe147f017bf912e147f2053ffb0428fe78c81aff0a7f92e09f1bf1f6017bfa7d828fe7bcdcbec014ffaca3ec1ffe78ebecb774fb05eff19dc28fe40d7f829fee13eefd89e7e22bf8ebecb70f3fba7d8119c7997a8230a3fb1f6f0a3fe3d65f6f500e00013e0047af3e3dedfafc7952f57dbca00448fe70233ae3c29fe06bfc1b7881f61f118a9dbca9b811a851fc3a35053fe301aff0a7f802df02352d6f822bf8d4164ea8002c6800002305be3fc5b3f941008c5eebc0e0bd07bfd617a12ff5781232f4a8fe02c9d0c11d1e17a157f4c002f55e2f6b11e002c681182d4ffe103fdb582f630b6908f8c16a7ff081ffa18c3fc17a99c0b2d11864924ea8e7023d79c37dd786a495795d046a57f07aa57f0c6800e00235d123fbbc08d4ef0233a86a7ff081fe1532ba981f12bae6be0023521e32d54ffe1c6081fe63d0d429fe07c700235d08c04cbd48c9d7fcfd94bc80001c119d4ebfef1ff169fe1d7b00469a968d738cb507bfd646a12ff57c66b50a7f88d44aff1a80000dbd000000010f37811b0061be008780365e8d1fc37a18ff0064e960de839fc53106da60001800a6151b24bdcc258533601e6a60606c0abc0358001036000000034179bd43530060011f0003c38484b35300d843dfe0431fe000341cfe00000c000800000000008881b14bd2b7f85d0c7f8174b29bd0dbf80a620c22b15aaf0064d000286dfc00c0000000020000000088888942177f0217ff000223ff1008cd2b3f8623b60d6055e0d00281adf8018000000000088888894d6055e0200000000011111128434fe0453fe00080defc2b400040001427a0706c00000000041000200099073f824c2590cbf810c7f804b11100201426030000a0d260003a01001308616c00298015a0089314bd0aff85d14bf8174b1100163f50101a0260030000008000000000040400444444a10b7f811b3f802e7e00340986da64924eaa3d4c0608000000046d52600000415bf8eb50980af5099dd73fe2bc8000026573fe7571ff8af1ceaac008f80033e0091fb808050980c6826222ac2e3ff2857808ab2e80444499ac453c05349ad7a002610c8d86b10af0390815a0088949e853fc2e86bfc04444003cfd40043613018000ac1a00000080664c1eff589e84bfeb13393a58ac4c0cd44c36c132daabc66b581986996cd4b38064d94cb66b319ac96b5b6b5b6abaff0b9fe12da84cb199222a4d75fe173fc24970447e42650000000000c1b00000000000000050004f4b0a026d5d7f882e7f808893088fc0a1a3fd324924a9ef530182068ffd4d4bd2b9e96b5915e6b24c4924eaadffc1c3f8448d64b3598f4125535bff8387f14b49847fd5325ea65104c0000088888888008000000000000000088888942b7ff10387f20412612c680026000b000158340000010abf81d3000bd07bfd617a12ff205958980b2492754478bd4c005eabc5ed600016249275579fe179fcac1663dac2da1305af3fc2f3f9423fe0bd4c2da996ea10df90203404c006000001000000000000000022222250af3fc4179fc08e1fc101021bfd00021b0980c000560200000009e964f734cbd07bfd627a12ffac4f470fe9e8a1feb04c00006de80013f0f1bd66002347f0de863fc0de9609be0038f8000c010f078108033af002a7e53106da600018961acd924bdcc38db6b0298546c079a98181b034f00d6001a06c004f83c166358484b0e1b9b608b10f7f810c7f804b049f007df36b01b0000001ea1a9803001d78014bfd35d3c7729ff953cb3f594ffd4dfe109fc0e2feb1b1f86a7e32bf29ffa9bfc213fd3c313f16df8b0fc557e253f56113f3b94ffd4dfe109fe9e5dddcd61c167f0018017d5e94ffdb537f88213f8033e16f8c7c0049f0562da87594f15a2a3f094fc15850fd49b0eb29e0078167facb5433c921924926eb021b7f33064d91991acdb07fc2fff8030436fe66d86c1ff0bffe430bf0629bf125f9b085f8661a655b60f7faccdb097fabf36eb3865b2d992c9598db2c38db0dbf869b600000f4003c3c6f598158160ff9b05fff0001806d58000c0de99e41ea06b0803092fc0d84efd531061159b14f0064d0963654cde81b7f36a99146c7ccaf42afe004005601996af4b38060000560d19d7af16d43aca7874293f0a4b6192492549dec0600001efab699e41e5b50eb29e2b7b0a039d3fd5a7baf2caf5f3002bd127f8af43cff5a82c9dac0002cdac11e0b5f7f8607f2b004782d7dfe181ff6b181f816243f6840fc11e002f41eff585e84bfd5e02cc7a562f5317a547f16018006b6000e0f1a4780612cafbfda0c0fe0acd2c000c003558000f01d668a0090fc0099f801e032361ac453c01127f814c088ffc2991420b249275474785e855fd30020080005800056008f05d653ca461fe058506efe1924926b277b39c190d6406effa9f65e90f3d2c3111fe0127fe8ac01e03447f824ff094f9b3f58a654f97a287f7acc7a0ddfc1ecbfe7c3447f824ffdac5f7e42bbfd31f65912bfea7d88efc07df80c0035b000707e81bbf83c003288ff68127f808d560079a9800cd6229e034b000c000ab00223ffd2b000780eb08404477e50298012bfd248649236a443f98c064da9c443fc659b52db543f843ff0069798cb6a1aa1fc21ff843228bf46490d55b6a87f087fe12f9c32e567f2429a80000c363472a118365d2c95bfc2e863fc0006226ca15b60aa1fca087fe0226c00000111802988308aca29e00c9a12b3f80014014dfdb0c86dfc2b00d807b95b4e06dfc30056594dbaf056de960ac1a14dfc1e029d64d864a78f5f68a0fcebeb0cdfe192493aa07ec6031a70cdff180d53fe08ffc70fa9798d07d4354ff823ff15a27bf046739ddc3d54ff823ff25677d22a60180000239d08c0309642efe042ffe000222222252a9ff6811ff80564000280688ca20119a1b7f0c476c1ac453c0470014d25b0c0003ab36001e030223ff0000565368a1fc01ebd174fe0f26c3253c014cbdf6f9f2247fac06000008e742300c2590d3f8114ff80020100000222222253588a78039a23ff0000000002e800da84c06d472413001173f885781b52c380000e36a0120000926c000986b509d3c838744f5ed8a81d0098cf1486c4c000067869e81c1b01d9e1734c4b0c61ac3af05cdb0baf2c432fe0431fe012c382d601c02002200103600001419e980503f530180ecf17437fe983974b215ff0ba297f02eb962ebf6007000e08cf0001d0001019e10c2d8005312a3f86b2e965d8c38adac142080000239d04c03096440fed0af00000300004002602a024413d0b3f81d300c2d86b034f00704468130000079a9800c0000007078d47a60184b216ff02367f0358484b0895fc096072014006b00e010000020214040992493aa13018d1ce02659c37d2c3146fe015e7b24967b124972faaa37f15e1ced00004c29a1df0ef80008616c4eb29a8d3ca7a11dc5ca6a3594c94d25b0c9249d51180c000158340440042b00008dabafac46a986da60151ea6031a39511a60e5dd790a7f85d0d7f8070e011002ab6a640230b610cd6229e01d0e6b1004610c8d86b114f03934500992493aa130180002b0680000d6007002676ebeb09a92492d8090f9e02f81cfe0192de3c1cfe2df369aff09afe00c077f9bc9b0d35fe135fdb73c19bc037f8f187db04bbf837ff33780e7f0c7302cfdb0626bfc04d7f6c1f7cf01f66fd7806ff1e369865b278699073f85f2a4957956c0e7f0d4935956d30cb6a1a6d96a0f3035f9b2dc1a6a6c000c1fc03e0e7f6c02dff00437f506c0bc0e039fc3036fd17d654d7aa0d90dfc16ff83417977537a6574e99bc9b0c86fe0b7fc85ed37804fede28fe80c1fc5f99ddcde595258077fa9ba9bc4360c21bf805bffa18157e2f1a023f37ebc027f6f340046d8650056489d511b8acfa701cfe1800ac00004654caea7596d43aca78ad3790ac046baf31d60c365a958a790051f9351aebd1a825b0c9249d51180c680004ac08cb6a1d653f439e42b011a830d96a5629fb1ab5ec9a11ae811d69e839fc380af4515ea75854f5e3564b6192493aa3c657a4c1d5e839fc1595d1180cd140000ac01196d43aca7854caea602f215808d4186cb52b14fd21eb0107e4d46a247f46a680008000109b81c8073f8000000000820000404c2567f09646c2197f0218ff071f096080260140917f3c00000021310a27f20800404c258a3e10aff8114bf81ec2582004c20e7f0e0012000710200809872e839fc02e84c063440000000000084c29a02612c49f085bfc568d9fc0e38f93428130db4c9249d547a980c00000000560d4c000236abd62350980af5099dd0afe2bc9c267542bfb51fc578757000018c00b7c006df1dc008050980c68e48260e5d073f90e7f885780729f4131115616a3f942bc045597400444499ac453c053499119001308646c3588a7818f9087029a00003326d4004612d90000026500cc983dfeb135097fabc1d32a588c4c0000336d3578cdbac06699607080e7fcc9bf7a36d32cc66b2448c6db0dfc307f84b7184cb19b6599364d86fe183fdb39d3c3f19db00013000af2436a13729f41f39380e7fc7936a000008c25b200000009a8d8026a00e7f0132b0dfd5e98307fb6077c3df147e309a8447f4c0073fc223fa61f7f3f61cff2bfb234c3efe78c39fe187fd5e4837e3ec10fbf9d30e7f861ff579ec1be31970088fe4c1f7f3de6e5f60e7f857d7d8475f65bc7d9308fff65b813015ea048bf9e2bc8000232800002118026a1f7f0e4d439feaf4c187fd5e0087c11800260e7f2fcf717839ff9e0578804650048cfa60b2754001608008c1a000004ca157f03a617baf0382f41eff585e84bfd5e05918980b21ea6088f17a9800bd578bdac00b0423d4c16b6ff0c2fedac17b1858c7a1305adbfc30bfea611ff05ea616d4cb4bf19c8264924ea804c1cfe70df41cfe182bcae84c060800118d654d648915d00000004d4d004d4874cb55b7f869830bfe89a873fc0f8e0023f1802602bd426a8ff3f62bc80004640000001352c9ae6996a0f7fac4d425feaf1350e7f9307ffc600980af5099dccafe2bd4000000e001c4c00008d538d75e8c1324927542603000158080009b549000015a7baf26 stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9:=toC16 stop_d_9
theorem stop_n_9:278=stop_d_9.length:=by decide +kernel
def stop_d_10:=rdLv WT 1024 18 [] 0xe8df311fc8237c047f2a8fe291ee6a3f6c3fa837d947f787f428f7751fd21fce1fc7a3ef83f946011022d7
theorem stop_l_10:LV stop_T 10 stop_d_10:=mkL stop_x_9 stop_d_10 1024 512 1978 0 0x332c347f0c7f92cc87efe5e6093f88f9d796068fe0fdff3093f965fccb21ebfc347ffbe2da8fc1fbf92ccb21ebfc347f55bf13c3f2f3f233f193f0abf01fbf96157fcc24fe47c83dfcb3984bfcb07bfe6d79cbcdf972ce7e5ca85f972cd8ff30002b7f00f849fcb0127fc001eff2cc91e5e607024fe580f7f82b7f2eee77e6e3f3b96659093fe0f7fddf16d37e0adfcbba35f90cfcee5996424ff83dfeaa7e2ceefcbafc8afc62fc28fcce3099fc31ff1967af0a2ff1967af0267f11824fe5afe7af8cadfe099fc31fea3e6dbf2145fe32cf5e56ff0133faa5fa5dfa15f9d9f971f888fc4afc48fc8145fc855fe3093fb5fcc2b7f804cfe18ff07bf9dfef9dd9cfcb5e7727bf3b829fc60004dfe15f093fb334f212ff20f7f212ffac1efea7b3ac137fe6eeb7cdc7f5bb9c093febca9e426ffaf3038127fd7b43fc3cbf873f5b49f826ffcddc76fc2c7f5bb967af687f8797fa7950fd2cfd08fceafcb6fcb4fc237f584df81fff0c3f924934fac07ffcee187f2a7901fff3d6187f68bf878ff10fa5f53f97eb65bf653f01fff311fac1f861fda2fe1e3fe9e53bf4abf3fbf3a3f2cbf56127e00fff855fc830fee5df5e41efe49097f907bfd61a7f65bf653f11bfd9f3b8adf9dc66feb0a3fe8c2efe17ff8cb0bbf85ffc91e630217ff2c2efe098dcb393f8497f0bff97777be5fdf2147fe330dfabdf96727f092fe17ff0bbfa99f8b39bf2c3f10df889f885f9028ffc6157f2c24fe5ce7773af2c393f8092fe17ff07bf911bfa9f2c34ffa7e377253f3b815f9608dfc8f34f25d74f2c738046fe8f2739d7907bf966b097f960f7fac23c0d3cbac4f9c9fcb08dfca3cf596d27f0f3fe207c3ffe7adcb3be87d2f8237f47acfab9f96d27f0f3ff4f2ee367e143f3ba95f8b393f2bbf2b3f081fd6117e0edfe3001a7f076ff19dc4efe034fe089dfcf19053fe1a7f19f3be87cbbb80edfc855fc84efee5df5f184029ff0d3f83dfe30fffbb9c9fdc83b7f8c77f6f89dfc829ff069fd48fd28fcfcfce2fc427e1f7e23bf3bbb809fc666985cfe5357b3d7852ff4cb3d78173f852ff4cb3d7908efe173fbbbb84c127f347f3d7a62e7f08efeaf75f1f5f8aafc1e7e40a5fe42afe9849fe8fe60b9fc0477f5783dfcee8d7e77363f3b8edf9dc14fcb5e980e9fc855fc831f093fe600032fe59ebc1d3f9deaf90cfcbb967af0197f074fe7727bf0b1f9772cf5e43d3f832feeeee0e9ff3038127fd790f4fe0cbfa5fc3e7c7e707e547e417e1d7e107e06ffc8015ff2037fe7708ff80aff80dff9dc23fe414bf82bfeeeee037fe7708ff9052fe0affbdf83f17cf6fcf4fcd2fcd0fca6fc80fc38fc1efc006ffc7777047fc0057fc67fe697e687eee2b7eeee477ee16ffe3fd7c1f7f960103fabc91e53058103f83eff4cee59091fe103fb8b825372c40fe123fd5e5ddecf965f7e293f06df901c7dfee9855fc939cebcb040fe0247fabc1efe42dff27cee367e7702bf2c67fe5f7e983aff2005bfc80ebfcb0abfa3c9ce75e5800b7f84782c05bfd8f881fcb075fe8f3b9641b3f82dfeee4a7e143f3bb8b7075fe8f3b9641b3f82dfe07c2bfe17dddcb4bea7d6f945f8fdf869f839f833ff260fff2992af07ff833ff4cee13ff25783ffc19ffa67709ffa49fc22ffabc1ffeeeee084ffce9a49fc22ffabc67cefc1f3bbf1f065f9019ff90abf904ffdcbbebd3124fe022ffabc1efe42bfeeeeeee337e7777013f2207f74c1cffc6009fff5e0e7fe33bebc13ff853fc1d7b9de3211ffc4ffe773b9073ff19df5e423ff89ffc29feeeef17e4fcdf0c3f0bbf00bf2039ff2157f22e5df5f184047ff13ff83dfceee77723fff00bf8c2cfe187e177e0dbfc9d653255f5836ff4cee567f25790dbfca67acacfe90ff08cfe1eb704acfe74d21fe119fd5e7397770b3fac00fc80dbfc855fc8acfee5df5e9890ff0119feb07bf9ddceee9859ff8fd63fff003f4c059fc9249a7d602cfe770dbf953eb1ce0059ff5e777ac1b7f122fe0237f907bf9ceee5dc059fceef586dfd22fe11bfc3bb9743e36ffac059fcee1b7f48bf846ffa79777703e27ff0beeef5a1f4bea7c1fff930e7f94c873fd5e0e7f07ffe99dc1cfe4af0e7f91a60e7f3c691ff090feaf39e3041cfe74d23fe121fd5e73963f1b5f2eee03fff2157f2073fb977d7a6247fc0487f5783dfceee7774c4ffef18dbfdd3 stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_x_10:=toC16 stop_d_10
theorem stop_n_10:18=stop_d_10.length:=by decide +kernel
def stop_d_11:=rdLv WT 1024 1 [] 0x146011026
theorem stop_l_11:LV stop_T 11 stop_d_11:=mkL stop_x_10 stop_d_11 1024 32 64 0 0x4003dfc055fcee127f00f7f0157f3b849fc812ff03dfddddc055fcee127f204bfc0f7f77777777 stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
theorem stop_L:LowN true R6 stop_T 12:=lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 6867527964805478568
def wit : Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [0,6]⟩, ⟨.and, [4,2]⟩, ⟨.or, [5,8]⟩, ⟨.and, [2,0]⟩, ⟨.or, [4,2]⟩, ⟨.and, [10,9]⟩, ⟨.or, [3,0]⟩, ⟨.or, [7,9]⟩, ⟨.and, [11,13]⟩, ⟨.not, [12]⟩, ⟨.and, [14,16]⟩, ⟨.or, [15,1]⟩, ⟨.and, [18,17]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 12) (p1 := 14) (p2 := 15) (p3 := 31) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true R6 stop_T 12; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127851__k14_aux

theorem PEqualNP.Outside.V_meta_127851__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6867527964805478568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6867527964805478568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127851__k14_aux.upper, PEqualNP.Outside.V_meta_127851__k14_aux.lower⟩
