import PEqualNP.Defs
-- Generic level-certificate engine reused from BeatWolf (PR #143394, V_meta_127919__k14.lean, Apache-2.0).
namespace PEqualNP.Outside.V_meta_127222__k13_aux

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
theorem z143 {u d} (h : allowed u d) (a b : Sig) : bin d a b=bin (flipOp d) b a:=by
  rcases z17 h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bin,flipOp,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem z168 {u d} (h : allowed u d) : allowed u (flipOp d)∧flipOp (flipOp d)=d:=by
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
theorem z37 {a b : Sig} (h : ∀ i,bit i a=bit i b) : a=b :=BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig:=if u&&bit 0 a then neg a else a
theorem z177 (a : Sig) : nrm false a=a:=rfl
theorem z197 (a : Sig) : bit 0 (nrm true a)=false:=by
  cases h : bit 0 a <;> simp only [nrm,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,bit_neg,Bool.not_true]
theorem z155 {u} {a : Sig} (h : bit 0 a=false) : nrm u a=a:=by simp only [nrm,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem neg_neg' (a : Sig) : neg (neg a)=a:=by simp only [neg,BitVec.not_not]
theorem z159 (a : Sig) : nrm true (neg a)=nrm true a:=by
  cases h : bit 0 a <;> simp only [nrm,bit_neg,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,neg_neg']
theorem z154 {a : Sig} (h : proper (neg a)) : proper a:=by
  refine ⟨?_,?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem z151 {u} {a : Sig} (h : proper (nrm u a)) : proper a:=by
  unfold nrm at h
  split at h
  · exact z154 h
  · exact h
def z50 (d : Bool) (a b : Sig):=if d then a ||| b else a &&& b
theorem z48 (i) (d : Bool) (a b : Sig) : bit i (z50 d a b) =(if d then bit i a||bit i b else bit i a&&bit i b):=by cases d <;> [simp only [z50,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and]; simp only [z50,bit,ite_true,BitVec.getLsbD_or]]
theorem z180 (d : Bool) (a b : Sig) :
    ∃ e,e < 4∧nrm true (z50 d a b)=bin e (nrm true a) (nrm true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply z37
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
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply z37 <;> intro i <;>
    simp only [bit_bin,bit_zero,bit_one,Nat.reduceEqDiff,ite_false,ite_true,Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma neg_laws : neg zero=one∧neg one=zero:=by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : z21 w a) :
    a=zero∨a=one∨a ∈ w∧proper a:=by
  by_cases hz : a=zero
  · exact Or.inl hz
  by_cases ho : a=one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)
def z66 (u : Bool) (w : List Sig) (z : Sig) : Prop :=∃ d a b,allowed u d∧a ∈ w∧b ∈ w∧proper a∧proper b∧a≠b∧z=bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : z21 w a) (hb : z21 w b)
    (no : u=true→a≠one∧b≠one) :
    z21 w (bin d a b)∨z66 u w (bin d a b):=by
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
theorem z91 (a : Sig) : nrm true a≠one:=by
  intro h
  have:=z197 a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem z118 {u w a b} (d : Bool) (ha : z69 u w a) (hb : z69 u w b) :
    z69 u w (z50 d a b)∨z66 u w (nrm u (z50 d a b)):=by
  cases u
  · have e : z50 d a b=bin (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold z69
    simp only [z177] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=z180 d a b
    unfold z69
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨z91 a,z91 b⟩)
theorem z51 {u w} {v : Sig} (h : v=zero∨v=one) : z69 u w v:=by
  refine Or.inr fun hp => ?_
  have:=z151 hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : z69 u (w.map (nrm u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact z51 (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem z194 {w a} (h : z69 true w a) : z69 true w (neg a):=by
  unfold z69
  rwa [z159]
def z22 (g : Gate) : Bool:=match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)∧g.inputs.length≤2)
    (mono : u=false→z22 g=false) :
    z69 u (w.map (nrm u)) (gv w g)∨(z22 g=false∧z66 u (w.map (nrm u)) (nrm u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d : Bool) : z69 u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (z50 d) (if d then zero else one)) ∨ z66 u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (z50 d) (if d then zero else one))):=by
    have unit (v : Sig) : z50 d v (if d then zero else one)=v:=by
      apply z37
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
          exact z118 d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact z51 (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,neg_laws]))
    | cons i l => exact z194 (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : z26 u target k S)
    (hz : z21 w z∨(c=1∧z66 u w z)) (sub : ∀ a ∈ S,a ∈ w ++ [z]) :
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
    (mono : u=false→∀ g ∈ gs,z22 g=false)
    (hp : proper target) (hout : target ∈ (z47 gs w).map (nrm u)) :
    ∃ k S,k≤gs.countP (fun g => !z22 g)∧z26 u target k S∧∀ a ∈ S,a ∈ w.map (nrm u):=by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},Nat.zero_le _,z26.stop hp,fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : z21 (w.map (nrm u)) (nrm u (gv w g)) ∨ ((if z22 g then 0 else 1)=1∧z66 u (w.map (nrm u)) (nrm u (gv w g))) :=rep.imp id (fun h => ⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : z22 g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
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
def z14 {R} (isOr : Bool) (a b : Wire R) : Wire R :=if isOr then fun r => a r||b r else fun r => a r&&b r
def z88 {R} (d : Nat) (a b : Wire R) : Wire R :=if d=0 then z14 false a b else if d=1 then z14 true a b else
    if d=2 then z14 false a (inv b) else z14 false (inv a) b
def z8 {R} (a : Wire R) : Prop:=∃ b : Bool,a=fun _ => b
noncomputable def z46 {R} (a : Wire R) : Nat:=by
  classical exact if z8 a then 1 else 0
noncomputable def z97 {R} (xs : List (Wire R)) : Nat:=(xs.map z46).sum
def z4 {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=v ∈ pool∨z8 v∨(u=true∧inv v ∈ pool)
def z106 {R} (u : Bool) (pool xs : List (Wire R)):=∀ a ∈ xs,z4 u pool a
def z13 {R} (u : Bool) (roots : List (Wire R)) : Nat→List (Wire R)→Prop
  | 0,b => b=roots
  | p + 1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R),z13 u roots p bank∧z4 u bank a ∧ z4 u bank b∧c=z14 op a b::bank
theorem z13.start {R u} {roots : List (Wire R)} : z13 u roots 0 roots:=rfl
theorem z13.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : z13 u roots p bank)
    (ha : z4 u bank a) (hb : z4 u bank b) : z13 u roots (p + 1) (z14 op a b::bank) :=⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem z13.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank,z13 u roots p bank→Prop}
    (start : motive 0 roots z13.start)
    (two : ∀ {p bank a b} (op : Bool) (h : z13 u roots p bank) (ha : z4 u bank a)
      (hb : z4 u bank b),motive p bank h → motive (p + 1) (z14 op a b::bank) (z13.two op h ha hb))
    {p bank} (h : z13 u roots p bank) : motive p bank h:=by
  induction p generalizing bank with
  | zero => obtain rfl:=h; exact start
  | succ p ih => obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩:=h; exact two op h ha hb (ih h)
def z15 {α : Type} (save : Bool) (x : α) (xs : List α):=if save then x::xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat→List (Wire R)→Prop
  | 0,zs => List.Perm [goal] zs
  | s + 1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)),allowed u op∧(a::b::rest).Perm zs ∧ Run u goal s (z88 op a b::z15 ka a (z15 kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal]:=List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs:=by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩:=h; exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (z88 op a b::z15 ka a (z15 kb b rest))) : Run u goal (s + 1) (a::b::rest) :=⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws,Run u goal s ws→Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs),motive s xs h→motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (z88 op a b::z15 ka a (z15 kb b rest))),motive s _ h→motive (s + 1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h:=by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩:=h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem z60 {R} (a : Wire R) (xs) : z97 (a::xs)=z46 a + z97 xs:=by simp only [z97,List.map_cons,List.sum_cons]
theorem z115 {R} (a : Wire R) (xs) (k : Bool) : z97 xs≤z97 (z15 k a xs):=by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem z32 {R} {a : Wire R} (h : z8 a) : z8 (inv a):=by obtain ⟨v,rfl⟩:=h; exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a:=by funext r; simp only [inv,Bool.not_not]
theorem z138 {R} (a : Wire R) : z46 (inv a)=z46 a:=by
  have : z8 (inv a) ↔ z8 a:=⟨fun h => inv_inv' a ▸ z32 h,z32⟩
  by_cases h : z8 a
  · simp only [z46,h,this.mpr h,ite_true]
  · simp only [z46,h,show ¬z8 (inv a) from fun x => h (this.mp x),ite_false]
theorem z59 {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : z4 u bank a) : z4 u bank (inv a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (z32 h))
  · exact Or.inl h
theorem z110 {R} {a b : Wire R} (op) (h : z8 a) (g : z8 b) : z8 (z14 op a b):=by
  obtain ⟨v,rfl⟩:=h; obtain ⟨w,rfl⟩:=g; cases op <;> exact ⟨_,rfl⟩
theorem z111 {R u} (op) {a b : Wire R} {bank}
    (h : z8 a∨z8 b) (ha : z4 u bank a) (hb : z4 u bank b) : z4 u bank (z14 op a b):=by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x; simp only [z14,Bool.false_eq_true,ite_false,Bool.false_and]⟩)
    · simpa only [z14,Bool.false_eq_true,ite_false,Bool.true_and] using hb
    · simpa only [z14,ite_true,Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true,by funext x; simp only [z14,ite_true,Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x; simp only [z14,Bool.false_eq_true,ite_false,Bool.and_false]⟩)
    · simpa only [z14,Bool.false_eq_true,ite_false,Bool.and_true] using ha
    · simpa only [z14,ite_true,Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true,by funext x; simp only [z14,ite_true,Bool.or_true]⟩)
theorem z35 {R u} {bank v} (w : Wire R) (h : z4 u bank v) : z4 u (w::bank) v :=h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem z149 {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : z13 u roots p bank)
    (ha : z4 u bank a) (hb : z4 u bank b) :
    ∃ q next,z13 u roots q next∧z4 u next (z14 op a b) ∧ (∀ v,z4 u bank v→z4 u next v)∧q + z46 a + z46 b≤p + 1 + z46 (z14 op a b):=by
  classical
  by_cases c : z8 a∨z8 b
  · refine ⟨p,bank,hp,z111 op c ha hb,fun _ h => h,?_⟩
    by_cases ca : z8 a <;> by_cases cb : z8 b
    · simp only [z46,ca,cb,z110 op ca cb,ite_true]; omega
    · simp only [z46,ca,cb,ite_true,ite_false]; omega
    · simp only [z46,ca,cb,ite_true,ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬z8 a:=fun h => c (Or.inl h)
    have cb : ¬z8 b:=fun h => c (Or.inr h)
    refine ⟨p + 1,_,z13.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h => z35 _ h,?_⟩
    simp only [z46,ca,cb,ite_false]; omega
theorem z101 {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : z4 u bank a) (hb : z4 u bank b) :
    ∃ op x y,z88 d a b=z14 op x y∧z4 u bank x∧z4 u bank y∧z46 x=z46 a∧z46 y=z46 b:=by
  rcases z17 hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,z59 hu hb,rfl,z138 b⟩
  · exact ⟨false,inv a,b,rfl,z59 hu ha,hb,z138 a,rfl⟩
theorem z145 {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : z13 u roots p bank)
    (ha : z4 u bank a) (hb : z4 u bank b) :
    ∃ q next,z13 u roots q next∧z4 u next (z88 d a b) ∧ (∀ v,z4 u bank v→z4 u next v)∧q + z46 a + z46 b≤p + 1 + z46 (z88 d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=z101 hd ha hb
  rw [e,← cx,← cy]
  exact z149 roots op hp hx hy
theorem z79 {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ z15 k a xs) : x=a∨x ∈ xs:=by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem z92 {R u} {goal : Wire R} (nc : ¬z8 goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : z13 u roots p bank) (hs : z106 u bank ws) :
    ∃ q next,z13 u roots q next∧z4 u next goal∧q + z97 ws≤p + s:=by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p,bank,hp,hs _ (List.mem_cons_self ..),by simp only [z97,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,z46,nc,ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : z106 u bank _:=fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [z97,← (eq.map z46).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=z145 roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : z106 u T (z88 op a b::z15 ka a (z15 kb b rest)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases z79 hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (z79 hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have hlen:=z115 a (z15 kb b rest) ka
    have hlen':=z115 b rest kb
    rw [z60] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [z60,z60]
    omega
def z6 (a : Sig) : Wire Row:=fun r => bit r a
def z49 (f : Wire Row) : Sig:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem z40 (f : Wire Row) (r : Row) : bit r (z49 f)=f r:=by
  simp only [bit,z49,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem z55 (v : Sig) : z49 (z6 v)=v:=by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact z40 (z6 v) ⟨j,hj⟩
theorem z112 (f : Wire Row) : z6 (z49 f)=f:=by funext r; exact z40 f r
theorem z205 (a : Sig) : z6 (neg a)=inv (z6 a):=by funext r; exact bit_neg _ _
theorem z164 (d : Nat) (a b : Sig) : z6 (bin d a b)=z88 d (z6 a) (z6 b):=by
  funext r; simp only [z6,bit_bin,z88]; split_ifs <;> rfl
theorem z134 {α β : Type} (f : α→β) (d : Bool) (a : α) (l : List α) :
    (z15 d a l).map f=z15 d (f a) (l.map f):=by cases d <;> rfl
theorem z65 {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (z15 k a l).Nodup:=by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem z78 (k : Bool) (a : Sig) (l : List Sig) :
    (z15 k a l).toFinset=if k then insert a l.toFinset else l.toFinset:=by cases k; rfl; exact List.toFinset_cons ..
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
theorem z142 {u} {T : Sig} {k S} (h : z26 u T k S) (v : List Sig)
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
    let mid:=z15 kb b rest
    let tail:=z15 ka a mid
    have er : rest.toFinset=(U.erase a).erase b:=Finset.toList_toFinset _
    have ar : a ∉ rest:=fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest:=fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup:=Finset.nodup_toList _
    have bm:=z65 kb b rest hr br
    have am : a ∉ mid:=by
      cases h : kb
      · dsimp only [mid,z15]; rw [h]; exact ar
      · dsimp only [mid,z15]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd:=z65 ka a mid bm am
    have ht : tail.toFinset=U:=by
      change (z15 ka a (z15 kb b rest)).toFinset=U
      rw [z78,z78,er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bin d a b::z15 ka a (z15 kb b rest)).map z6) at progress
    rw [List.map_cons,z134,z134,z164] at progress
    have perm : (a::b::rest).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j=a then Or.inl ha' else if hb' : j=b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem z169 (f : Wire Row) : z49 (inv f)=neg (z49 f):=by
  rw [← z55 (neg (z49 f)),z205,z112]
theorem z135 (d : Bool) (f g : Wire Row) : z49 (z14 d f g)=z50 d (z49 f) (z49 g):=by
  apply z37; intro r; rw [z40,z48,z40,z40]; cases d <;> rfl
theorem z57 {u} {bank : List (Wire Row)} {a} (h : z4 u bank a) :
    z69 u ((bank.map z49).map (nrm u)) (z49 a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply z51
    cases b
    · exact Or.inl (z37 fun i => (z40 _ i).trans (bit_zero i).symm)
    · exact Or.inr (z37 fun i => (z40 _ i).trans (bit_one i).symm)
  · have:=z169 a
    refine Or.inl ?_
    rw [← z159,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem z105 {u} {roots : List (Wire Row)} {p bank}
    (h : z13 u roots p bank) {T k S} (run : z26 u T k S)
    (sub : ∀ a ∈ S,a ∈ (bank.map z49).map (nrm u)) :
    ∃ l V,l≤p + k∧z26 u T l V∧∀ a ∈ V,a ∈ (roots.map z49).map (nrm u):=by
  induction h using z13.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,z135] at sub
    have rep:=z118 d (z57 ha) (z57 hb)
    obtain ⟨k',S',hk,run',sub'⟩:=pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def z23 (a : Sig) : Bool:=!(bit 0 a)
theorem z158 {u} {w : List Sig} (h : w.all z23=true) : w.map (nrm u)=w:=by
  have e : w.map (nrm u)=w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact z155 (by have hw:=List.all_eq_true.mp h a ha; simp only [z23,Bool.not_eq_true'] at hw; exact hw)
  rw [e,List.map_id]
theorem z148 {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : z23 T=true) (nR : roots.all z23=true)
    (h : z13 u (roots.map z6) p bank) (hit : z4 u bank (z6 T)) :
    ∃ k S,k≤p∧z26 u T k S∧∀ a ∈ S,a ∈ roots:=by
  have hm:=z57 hit
  rw [z55] at hm
  unfold z69 at hm
  rw [z155 (by simp only [z23,Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem:=hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=z105 h (z26.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map z6).map z49=roots:=by simp only [List.map_map,Function.comp_def,z55,List.map_id']
  rw [e,z158 nR] at hs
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
theorem z89 {u roots T L} (hp : proper T) (nT : z23 T=true) (nR : roots.all z23=true)
    (essential : ∀ a ∈ roots,z87 T roots a)
    (noRun : z7 u T L roots.toFinset) : Lower u roots T (L + 1):=by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩:=z148 hp nT nR h ha
  have he : roots.toFinset=S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact z76 run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem z29 {v : Sig} (hv : proper v) : ¬z8 (z6 v):=by
  rintro ⟨b,h⟩
  have hr : z69 false [] v:=by
    apply z51
    cases b
    · exact Or.inl (z37 fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (z37 fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig:=BitVec.ofNat 64 a
def z38 : Nat:=18446744073709551615
def tbF (w p : Nat) : Bool:=beq (mod (div w (Nat.pow 2 p)) 2) 1
theorem z152 (w p : Nat) : tbF w p=w.testBit p:=by
  unfold tbF
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2==1)=(w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem z157 (r : Nat) : beq (mod r 2) 1=r.testBit 0:=by
  change (r % 2==1)=r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def z127 (w m : Nat) : Bool:=!(beq (land w m) 0)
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
theorem z62 (a b i : Nat) : (xor a b).testBit i=(a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a≠b) : beq a b=false:=by
  cases e : beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem z52 (w p : Nat) : z127 w (Nat.pow 2 p)=w.testBit p:=by
  unfold z127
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
  apply z37; intro r; rw [bit_bin,z10,z10,z10]
  by_cases h0 : o=0
  · subst h0; exact z16 a b _
  by_cases h1 : o=1
  · subst h1; exact z34 a b _
  by_cases h2 : o=2
  · subst h2
    change (xor a (land a b)).testBit r.val=_
    rw [z62,z16]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0,nbeq h1,nbeq h2]; simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [z62,z16]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem z182 (u : Bool) (o : Nat) (h : (u||blt o 2)=true) : ∃ e,allowed u e∧∀ a b,bin o a b=bin e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩; simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o≠0:=by omega
      have h1 : o≠1:=by omega
      have h2 : o≠2:=by omega
      simp only [bin,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem W_full : W z38=one:=by
  apply z37; intro r; rw [z10,bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a=W b) : a=b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def z25 (R : List Nat) : List Sig:=R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop:=Lower u (z25 R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64)&&!(T.testBit 0)&&(E.map Prod.fst==R)&&!R.isEmpty&&decide (z25 R).Nodup &&R.all (fun i => !((xN i).testBit 0)) &&E.all (fun e => decide (e.2.1 < 64)&&decide (e.2.2 < 64)&&(T.testBit e.2.1 != T.testBit e.2.2) &&R.all (fun i => i==e.1||(xN i).testBit e.2.1==(xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=T < 2 ^ 64∧z23 (W T)=true∧(z25 R).Nodup∧(z25 R).all z23=true ∧ (∀ a ∈ z25 R,z87 (W T) (z25 R) a)∧proper (W T)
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
  · have : bit 0 (W T)=false:=(z10 0 T).trans h0; simp only [z23,this,Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have : bit 0 (W (xN i))=false:=(z10 0 _).trans (by have hp:=pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [z23,this,Bool.not_false]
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
  exact z89 b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : baseOK T R E=true) (h : K + 2≤R.length) : LowN u R T (K + 1):=by
  apply lowOf hB
  intro k hk run
  have b:=z31 hB
  have:=live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1,z25,List.length_map] at this
  omega
theorem z54 : ∀ (i : Fin 6) (q : Fin 64),(xN i.val).testBit q.val=q.val.testBit i.val:=by
  intro i; fin_cases i <;> decide +kernel
def z28 (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=bin d a b::z15 ka a (z15 kb b ((ws.erase a).erase b))
theorem z114 {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset=l.toFinset.erase a:=by
  ext x; simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem z178 {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws,∀ b ∈ ws,∀ d,allowed u d→∀ ka kb,a≠b→bin d a b ∉ ws → proper (bin d a b)→(z28 ws a b d ka kb).length≤cap → z7 u T (cap - 1) (z28 ws a b d ka kb).toFinset) :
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
      rw [show rest=(ws.erase a).erase b by rfl,z114 (hn.erase _) b,z114 hn a]
    have her : ((insert a (insert b U)).erase a).erase b=(U.erase a).erase b:=by
      ext j; simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩ => ⟨hbj,haj,hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,fun ⟨hbj,haj,hj⟩ => ⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke : (z15 ka a (z15 kb b rest)).toFinset=U:=by
      rw [z78,z78,er,he,her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup:=(hn.erase _).erase _
    have ar : a ∉ rest:=fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest:=(hn.erase a).not_mem_erase
    have nk:=z65 kb b rest rn br
    have ax : a ∉ z15 kb b rest:=by cases hkb : kb; exact ar; simp only [z15,ite_true,List.mem_cons,not_or]; exact ⟨hab,ar⟩
    have nd : (z28 ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,z65 ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (z28 ws a b d ka kb).toFinset=insert (bin d a b) U:=by
      change (bin d a b::z15 ka a (z15 kb b rest)).toFinset=_; rw [List.toFinset_cons,ke]
    have sc:=live_size tail
    have len : (z28 ws a b d ka kb).length≤cap:=by rw [← List.toFinset_card_of_nodup nd,eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool:=u||blt o 2
def bl (b : Bool) : Nat:=bif b then 1 else 0
def z41 (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig:=W z::z15 ka (W a) (z15 kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool:=l.any fun x => beq x z
def z27 (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=z::(bif ka then a::(bif kb then b::rest else rest) else bif kb then b::rest else rest)
theorem z73 (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((z27 rest a b z ka kb).map W).toFinset=(z41 rest a b z ka kb).toFinset:=by
  ext v; cases ka <;> cases kb <;> simp only [z27,z41,z15,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem z104 (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (z27 rest a b z ka kb).length=(z41 rest a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [z27,z41,z15,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem z146 {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ z27 rest a b z ka kb) :
    x=z∨(ka=true∧x=a)∨(kb=true∧x=b)∨x ∈ rest:=by
  cases ka <;> cases kb <;> simp only [z27,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl,h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl,h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem z117 {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (z41 rest a b z ka kb).Nodup) :
    ((z27 rest a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((z27 rest a b z ka kb).map W).toFinset.card=(z41 rest a b z ka kb).length:=by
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
theorem z186 {l : List Nat} (h : asc l=true) : l.Pairwise (· < ·)∧∀ x ∈ l,x < 2 ^ 64:=by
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
  obtain ⟨h1,h2⟩:=z186 h
  have nd : l.Nodup:=h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=∀ s ∈ Ws,z7 u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k []:=fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2):=by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z≠zero) (hnot1 : W z≠one) (hfresh : W z ∉ s.map W) :
    (beq z 0||beq z z38||mem1 z s)=false:=by
  cases h : beq z 0||beq z z38||mem1 z s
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
theorem z109 {R S : Type} (rows : S→R) (k : Bool) (a : Wire R) (ws) :
    (z15 k a ws).map (z5 rows)=z15 k (z5 rows a) (ws.map (z5 rows)):=by cases k <;> rfl
theorem z70 {R S : Type} (rows : S→R) (d) (a b : Wire R) :
    z5 rows (z88 d a b)=z88 d (z5 rows a) (z5 rows b):=by unfold z88; split_ifs <;> rfl
theorem z131 {R S : Type} {u} (rows : S→R) {goal s ws} (h : Run u goal s ws) :
    Run u (z5 rows goal) s (ws.map (z5 rows)):=by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons,z109,z70] at ih ⊢; exact Run.two op hd ka kb ih
theorem z98 {R S : Type} {u} (rows : S→R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬z8 (z5 rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : z13 u roots p bank) (hs : z106 u bank (ws.map (z5 rows)))
    (hl : ∀ q bs,z13 u roots q bs→z4 u bs (z5 rows goal)→L≤q) :
    L + z97 (ws.map (z5 rows))≤p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=z92 nc (z131 rows h) roots hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev SliceD:=Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=(∃ (f : Row→Row) (roots : List Sig),(∀ r,bit (f r) (W s.1)=true) ∧ (∀ a ∈ z25 R,z4 u (roots.map z6) (z5 f (z6 a))) ∧ ¬z8 (z5 f (z6 (W T))) ∧ ∀ p bank,z13 u (roots.map z6) p bank→z4 u bank (z5 f (z6 (W T)))→s.2.1≤p) ∧ ∀ v ∈ s.2.2.1,v ∈ R
def z132 : List Nat→Bool
  | [] => true
  | x::xs => !(xs.contains x)&&z132 xs
theorem z176 {l : List Nat} (h : z132 l=true) : l.Nodup:=by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [z132,Bool.and_eq_true,Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1,ih h.2⟩
def z85 : List Nat→Nat→Nat→Nat
  | [],w,_ => w
  | v::vs,w,r => z85 vs (lor w (if beq (mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem z72 (v i : Nat) (b : Bool) :
    (if b=true then Nat.pow 2 v else 0 : Nat).testBit i=(b&&decide (i=v)):=by
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte,Nat.zero_testBit,Bool.false_and]
  · simp only [↓reduceIte,Bool.true_and,show Nat.pow 2 v=2 ^ v from rfl]
    by_cases h : i=v
    · subst h; rw [Nat.testBit_two_pow_self,decide_eq_true rfl]
    · rw [Nat.testBit_two_pow,decide_eq_false (Ne.symm h),decide_eq_false h]
theorem z183 (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs,v < 6) :
    z85 vs w r < 64:=by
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
theorem z58 (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (z85 vs w r).testBit i=w.testBit i:=by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i≠v:=fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs:=fun h => hi (List.mem_cons_of_mem v h)
    rw [z85,ih _ _ hni,z34,z72,decide_eq_false hne,Bool.and_false,Bool.or_false]
theorem z125 (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs,w.testBit v=false) :
    (z85 vs w r).testBit vs[j]=r.testBit j:=by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not,nd_vs⟩:=List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [z85,List.getElem_cons_zero]
      rw [z58 vs _ _ v hv_not,z34,z72,hw v (List.mem_cons_self ..),z157,decide_eq_true rfl,Bool.and_true,Bool.false_or]
    | succ j =>
      simp only [z85,List.getElem_cons_succ]
      have hj' : j < vs.length:=by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs,(lor w (if beq (mod r 2) 1=true then Nat.pow 2 v else 0)).testBit x=false:=by
        intro x hx
        have hxv : x≠v:=fun h => hv_not (h ▸ hx)
        rw [z34,z72,hw x (List.mem_cons_of_mem v hx),decide_eq_false hxv,Bool.and_false,Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw',← Nat.pow_one 2,← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=(!flip||u) &&blt w 64 &&R.all (fun i => blt i 6) &&vs.all (fun v => R.contains v&&!(tbF w v)) &&z132 vs &&(List.range vs.length).all (fun j => blt j 6&&R'.contains j) &&(List.range 64).all (fun r => let q:=z85 vs w r; tbF d q&&((tbF T q ^^ flip)==tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E=true) (hB' : baseOK G R' E'=true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip=true) : SliceProp u R T (d,L,vs,flip):=by
  have b':=z31 hB'
  simp only [sliceChk,z152,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true',Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu,hw64⟩,hR6⟩,hvs⟩,hnd⟩,hR'⟩,hr⟩:=h
  have hv6 : ∀ v ∈ vs,v < 6:=fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup:=z176 hnd
  let f : Row→Row:=fun r => ⟨z85 vs w r.val,z183 vs w r.val hw64 hv6⟩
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
        rw [fe,z10,z54 ⟨vs[j],hi6⟩ (f r),z54 ⟨j,hj6⟩ r]
        exact z125 vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : z5 f (z6 (W (xN i)))=fun _ => w.testBit i:=by
        funext r
        change bit (f r) (W (xN i))=w.testBit i
        rw [fe,z54 ⟨i,hi6⟩ (f r)]
        exact z58 vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i,e⟩)
  refine ⟨⟨f,z25 R',hdom,hav,?_,?_⟩,fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : z5 f (z6 (W T))=z6 (W G):=by
        funext r; change bit (f r) (W T)=bit r (W G); rw [fe,z10]
        have hq:=(hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact z29 b'.2.2.2.2.2
    · have hu : u=true:=hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : z5 f (z6 (W T))=inv (z6 (W G)):=by
        funext r; change bit (f r) (W T)=!(bit r (W G)); rw [fe,z10]
        have hq:=(hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq,Bool.not_not]
      rw [obs]; exact fun hc => z29 b'.2.2.2.2.2 (by rw [← inv_inv' (z6 (W G))]; exact z32 hc)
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
      have ha':=z59 hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def mapRowChk (u : Bool) (R' : List Nat) (fTab : List Nat) (i : Nat) : Bool :=(List.range 64).all (fun r => tbF (fTab.getD r 0) i==tbF (fTab.getD 0 0) i) ||R'.any (fun j => blt j 6 &&((List.range 64).all (fun r => tbF (fTab.getD r 0) i==tbF r j) ||(u&&(List.range 64).all (fun r => (!tbF (fTab.getD r 0) i)==tbF r j))))
def mapSliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs fTab : List Nat) (flip : Bool) : Bool :=(!flip||u) &&beq fTab.length 64 &&fTab.all (fun q => blt q 64) &&R.all (fun i => blt i 6&&mapRowChk u R' fTab i) &&vs.all (fun v => R.contains v) &&(List.range 64).all (fun r => let q:=fTab.getD r 0; tbF d q&&((tbF T q ^^ flip)==tbF G r))
theorem mkMapSlice {u R T E R' E' G d L vs fTab flip} (_hB : baseOK T R E=true) (hB' : baseOK G R' E'=true)
    (hL : LowN u R' G L) (h : mapSliceChk u R T R' G d vs fTab flip=true) : SliceProp u R T (d,L,vs,flip):=by
  have b':=z31 hB'
  simp only [mapSliceChk,mapRowChk,z152,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true',Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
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
        rw [fe,z54 ⟨i,hi6⟩ (f r)]
        exact hconst r.val r.isLt
      exact Or.inr (Or.inl ⟨(fTab.getD 0 0).testBit i,e⟩)
    · have e : z5 f (z6 (W (xN i)))=z6 (W (xN j)):=by
        funext r
        change bit (f r) (W (xN i))=bit r (W (xN j))
        rw [fe,z10,z54 ⟨i,hi6⟩ (f r),z54 ⟨j,hj6⟩ r]
        exact hpos r.val r.isLt
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : inv (z5 f (z6 (W (xN i))))=z6 (W (xN j)):=by
        funext r
        change (!bit (f r) (W (xN i)))=bit r (W (xN j))
        rw [fe,z10,z54 ⟨i,hi6⟩ (f r),z54 ⟨j,hj6⟩ r]
        exact hneg r.val r.isLt
      exact Or.inr (Or.inr ⟨hu,e ▸ List.mem_map_of_mem (List.mem_map_of_mem hjR')⟩)
  refine ⟨⟨f,z25 R',hdom,hav,?_,?_⟩,fun v hv' => hvs v hv'⟩
  · cases flip
    · have obs : z5 f (z6 (W T))=z6 (W G):=by
        funext r; change bit (f r) (W T)=bit r (W G); rw [fe,z10]
        have hq:=(hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact z29 b'.2.2.2.2.2
    · have hu : u=true:=hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : z5 f (z6 (W T))=inv (z6 (W G)):=by
        funext r; change bit (f r) (W T)=!(bit r (W G)); rw [fe,z10]
        have hq:=(hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq,Bool.not_not]
      rw [obs]; exact fun hc => z29 b'.2.2.2.2.2 (by rw [← inv_inv' (z6 (W G))]; exact z32 hc)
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
      have ha':=z59 hu ha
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
def z147 (u : Bool) (P : List Nat) : List (Nat × Nat × Nat)→List Nat
  | [] => P
  | c::cs => z147 u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def z139 (d : Nat) (vs : List Nat) : List Nat:=vs.map fun v => land (xN v) d
abbrev RF (f : Row→Row) (v : Nat) : Wire Row:=z5 f (z6 (W v))
def PS (u : Bool) (f : Row→Row) (bank : List (Wire Row)) (P : List Nat) : Prop:=∀ v ∈ P,z4 u bank (RF f v)
theorem z63 (f : Row→Row) (v : Nat) (r : Row) : RF f v r=v.testBit (f r).val:=z10 _ _
theorem z123 {f : Row→Row} {d : Nat} (dom : ∀ r,bit (f r) (W d)=true) (v : Nat) : RF f (land v d)=RF f v:=by
  funext r; have h:=dom r; rw [z10] at h; rw [z63,z63]
  have : (land v d).testBit (f r).val=(v.testBit (f r).val&&d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem z120 {f : Row→Row} : RF f 0=fun _ => false:=by funext r; rw [z63]; exact Nat.zero_testBit _
theorem z184 {f : Row→Row} {d : Nat} (dom : ∀ r,bit (f r) (W d)=true) : RF f d=fun _ => true:=by funext r; exact dom r
theorem rf_xor {f : Row→Row} {d : Nat} (dom : ∀ r,bit (f r) (W d)=true) (m : Nat) : RF f (xor d m)=inv (RF f m):=by
  funext r; have h:=dom r; rw [z10] at h; change RF f (xor d m) r=!(RF f m r); rw [z63,z63]
  have : (xor d m).testBit (f r).val=((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row→Row} {d : Nat} (dom : ∀ r,bit (f r) (W d)=true) (v : Nat) : cn d v≤z46 (RF f v):=by
  change (bif (beq (land v d) 0||beq (land v d) d) then 1 else 0)≤_
  cases h : (beq (land v d) 0||beq (land v d) d)
  · exact Nat.zero_le _
  · have c : z8 (RF f v):=by
      rw [← z123 dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,z120]; exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,z184 dom]; exact ⟨true,rfl⟩
    simp only [z46,c,↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row→Row} {d : Nat} (dom : ∀ r,bit (f r) (W d)=true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v=true) : z4 u bank (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← z123 dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,z120]; exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,z184 dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e:=hP x hx; rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e':=z59 hu e; rwa [inv_inv'] at e'
theorem z193 {u} {f : Row→Row} {roots bank p P} (o a b : Nat) (ho : opOK u o=true) (hr : z13 u roots p bank) (hP : PS u f bank P)
    (ha : z4 u bank (RF f a)) (hb : z4 u bank (RF f b)) :
    ∃ next,z13 u roots (p + 1) next∧PS u f next P∧z4 u next (RF f (nb o a b))∧∀ v,z4 u bank v→z4 u next v:=by
  obtain ⟨e,he,heq⟩:=z182 u o ho
  have hn : RF f (nb o a b)=z88 e (RF f a) (RF f b):=by unfold RF; rw [W_nb,heq,z164,z70]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=z101 (d:=e) he ha hb
  refine ⟨_,z13.two op hr hx hy,fun v hv => z35 _ (hP v hv),?_,fun v hv => z35 _ hv⟩
  rw [hn,e1]; exact Or.inl (List.mem_cons_self ..)
theorem z166 {u} {f : Row→Row} {bank P} (hP : PS u f bank P) (i : Nat) : z4 u bank (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,z120⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem z167 {u} {f : Row→Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : z13 u roots p bank)
    (hP : PS u f bank P) : ∃ next,z13 u roots (p + cs.length) next∧PS u f next (z147 u P cs):=by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next,z13 u roots (p + 1) next∧PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho : opOK u c.1
      · refine ⟨_,z13.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => z35 _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩:=z193 c.1 _ _ ho hr hP (z166 hP c.2.1) (z166 hP c.2.2)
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
def z94 (d : Nat) (ka : Bool) (a : Nat) : Nat:=bif ka then cn d a else 0
def z126 (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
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
theorem z75 {u} {f : Row→Row} {d : Nat} (dom : ∀ r,bit (f r) (W d)=true) {bank P} (hP : PS u f bank P) {v}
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
          · exact z75 dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (add (bif beq (land v d) 0||beq (land v d) d then 1 else 0) (sumc d vs))=s0
          rw [hc]; simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add]; exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=z74 dom hP vs (add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact z75 dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (add (bif beq (land v d) 0||beq (land v d) d then 1 else 0) (sumc d vs))=s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem z204 {f : Row→Row} {d : Nat} (dom : ∀ r,bit (f r) (W d)=true) (l : List Nat) :
    sumc d l≤z97 (l.map (RF f)):=by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons,z60]; exact Nat.add_le_add (cn_ok dom v) ih
theorem z119 {f : Row→Row} {d : Nat} (dom : ∀ r,bit (f r) (W d)=true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    z94 d ka a + z97 l≤z97 (z15 ka (RF f a) l):=by
  cases ka
  · simp only [z94,z15,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem z163 (f : Row→Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((z41 rest a b z ka kb).map z6).map (z5 f) =RF f z::z15 ka (RF f a) (z15 kb (RF f b) (rest.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [z41,z15,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=∃ (f : Row→Row) (roots : List Sig) (bank : List (Wire Row)),(∀ r,bit (f r) (W c.1)=true) ∧ ¬z8 (z5 f (z6 (W T)))∧z13 u (roots.map z6) c.2.2.1 bank∧PS u f bank c.2.2.2 ∧ ∀ p bank,z13 u (roots.map z6) p bank→z4 u bank (z5 f (z6 (W T)))→c.2.1≤p
theorem z170 {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o=true)
    (nd : (z41 rest a b (nb o a b) ka kb).Nodup)
    (h : z126 u k rest a b (nb o a b) ka kb c=true) :
    z7 u (W T) k (z41 rest a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩:=hc
  unfold z126 at h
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
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka&&ca then 1 else 0) + (bif kb&&cb then 1 else 0))) =(sumc c.1 rest + cn c.1 (nb o a b)) + (z94 c.1 ka a + z94 c.1 kb b):=by
      have e1 : (bif cz then 1 else 0)=cn c.1 (nb o a b):=rfl
      have e2 : (bif ka&&ca then 1 else 0)=z94 c.1 ka a:=by cases ka <;> rfl
      have e3 : (bif kb&&cb then 1 else 0)=z94 c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3]; omega
    have key : ∃ q bank',z13 u (roots.map z6) q bank'∧PS u f bank' c.2.2.2∧z4 u bank' (RF f (nb o a b)) ∧ (∀ v,z4 u bank v→z4 u bank' v) ∧ k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (z94 c.1 ka a + z94 c.1 kb b)):=by
      cases hz : cz||avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨next,n1,n2,n3,n4⟩:=z193 o a b ho hr hP (z75 dom hP ha') (z75 dom hP hb')
        refine ⟨_,next,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,↓reduceIte,Nat.blt_eq] at h
        refine ⟨_,bank,hr,hP,z75 dom hP hz,fun _ h => h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp : z106 u bank' (((z41 rest a b (nb o a b) ka kb).map z6).map (z5 f)):=by
      rw [z163]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ z15 kb (RF f b) (rest.map (RF f)),z4 u bank' v:=by
        intro v hv
        cases kb
        · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact z75 dom r2 (hkb rfl)
          · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact z75 dom r2 (hka rfl)
        · exact kb' v hv
    have bound:=z98 f (z142 run _ nd rfl) nc r1 supp lo
    rw [z163,z60] at bound
    have m1:=z119 dom ka a (z15 kb (RF f b) (rest.map (RF f)))
    have m2:=z119 dom kb b (rest.map (RF f))
    have m3:=z204 dom rest
    have m4:=cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,z147 u (z139 s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,SliceProp u R T s)
    (hC : C.all (fun c => blt c.1 Z.length)=true) : ∀ c ∈ C.map (mkCut u Z),CutP u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi : q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps : PS u f (roots.map z6) (z139 (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [z123 dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩:=z167 q.2 (z13.start (u:=u) (roots:=roots.map z6)) ps
  exact ⟨f,roots,bank,dom,nc,by simpa only [mkCut,Nat.zero_add] using b1,b2,lo⟩
def z71 (_l : List Nat) (v : Nat) : Nat:=v
theorem z172 : ∀ (l : List Nat) (_hl : ∀ i ∈ l,i < 5) {a b : Nat},W (z71 l a)=W (z71 l b)→W a=W b:=by
  intro l hl a b h
  exact h
def z165 (_T : Nat) (l : List Nat) : Bool:=l.all (fun i => blt i 5)&&l.isEmpty
theorem z156 {u T k} (l : List Nat) (hT : z165 T l=true) (s : List Nat)
    (h : z7 u (W T) k ((s.map (z71 l)).map W).toFinset) : z7 u (W T) k (s.map W).toFinset:=by
  rw [show (s.map (z71 l))=s from List.map_id s] at h
  exact h
def only (l : List Nat) (p n a : Nat) : Bool :=blt p 64&&blt n 64&&l.all (fun x => !(Nat.testBit x p)||Nat.testBit x n||beq x a)
abbrev KwD:=Empty
abbrev KwM:=Empty
def mkKwM (q : KwD) : KwM:=q
def kwOK (_T : Nat) (_q : KwD) : Bool:=false
def z187 (_l : List Nat) (_q : KwM) : Bool:=false
theorem z191 {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length=k + 1) (lt : ∀ x ∈ l,x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q=true) (h : z187 l (mkKwM q)=true) : z7 false (W T) k (l.map W).toFinset:=by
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
theorem z53 {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (land a b) < 2 ^ K :=Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem z43 (a b i : Nat) : (Nat.sub a (land a b)).testBit i=(a.testBit i&&!(b.testBit i)):=by
  change (a - (a &&& b)).testBit i=_
  rw [Nat.and_comm a b]
  have he:=z108 b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem z90 {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem z121 {K v : Nat} (hv : v < 2 ^ K) : land (2 ^ K - 1) v=v:=by
  apply Nat.eq_of_testBit_eq; intro i
  rw [z16,Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0 : v.testBit i=false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem z96 {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i=!(v.testBit i):=by
  conv_lhs => rw [← z121 hv]
  rw [z43,Nat.testBit_two_pow_sub_one]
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
theorem z80 (N : Nat) : ∀ (m x : Nat),x < 2 ^ N→mul x (z24 N m) < 2 ^ (m * N)
  | 0,x,_ => by simp only [z24,Nat.zero_mul,Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1,x,hx => by
    have ih:=z80 N m x hx
    change x * (1 + z24 N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (z24 N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * z24 N m + 1≤2 ^ (m * N):=ih
    calc x + z24 N m * x * 2 ^ N < 2 ^ N + z24 N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _=z24 N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _=(x * z24 N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (z24 N m) x,Nat.add_mul,Nat.one_mul]
      _≤2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _=2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem z77 (N : Nat) : ∀ (m x : Nat),x < 2 ^ N→∀ i j,i < m→j < N → (mul x (z24 N m)).testBit (i * N + j)=x.testBit j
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
      exact z77 N m x hx i' j (by omega) hj
def z36 (blkM pow2N : Nat) (w : Nat) : List Nat→Nat
  | [] => 0
  | m::ms => lor (bif z127 w m then blkM else 0) (mul (z36 blkM pow2N w ms) pow2N)
theorem z144 (N w : Nat) : ∀ P : List Nat,z36 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil,z36,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p::ps => by
    have ih:=z144 N w ps
    simp only [List.map_cons,z36,List.length_cons,Nat.succ_mul,z52]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change z36 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem z133 (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),(z36 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j)=w.testBit P[i]
  | [],_,_,hi,_ => by simp only [List.length_nil,Nat.not_lt_zero] at hi
  | p::ps,i,j,hi,hj => by
    simp only [List.map_cons,z36,z34,z52]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
      have h2 : (mul (z36 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j=false:=by
        change (z36 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j=false
        rw [show z36 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =z36 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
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
      change (z36 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j)=_
      rw [show z36 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =z36 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft,Nat.succ_mul]
      have hge : i' * N + N + j ≥ N:=by omega
      rw [decide_eq_true hge,Bool.true_and]
      have hsub : i' * N + N + j - N=i' * N + j:=by omega
      rw [hsub]
      exact z133 N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi; exact hi) hj
def z12 (w : Nat) : List Nat→Nat
  | [] => 0
  | m::ms => lor (bif z127 w m then 1 else 0) (mul (z12 w ms) 2)
theorem z64 (w : Nat) : ∀ Q : List Nat,z12 w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil,z12,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q::qs => by
    have ih:=z64 w qs
    simp only [List.map_cons,z12,List.length_cons,Nat.pow_succ,z52]
    change ((bif w.testBit q then 1 else 0) ||| (z12 w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2=2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem z93 (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),(z12 w (Q.map (Nat.pow 2))).testBit j=w.testBit Q[j]
  | [],_,hj => by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q::qs,j,hj => by
    simp only [List.map_cons,z12,z34,z52]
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
      exact z93 w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj; exact hj)
theorem z102 {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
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
def z100 : Nat→List α→List α→List (List α)
  | _,acc,[] => bif acc.isEmpty then [] else [acc.reverse]
  | 0,acc,x::xs => acc.reverse::z100 15 [x] xs
  | n + 1,acc,x::xs => z100 n (x::acc) xs
def toC16 (l : List α) : List (List α):=z100 16 [] l
theorem z175 {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},b ∈ z100 k acc l→x ∈ b→x ∈ acc∨x ∈ l:=by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold z100 at hb
    cases he : acc.isEmpty
    · rw [he,Bool.cond_false,List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he,Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold z100 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold z100 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem z174 {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l:=by
  rcases z175 hb hx with h | h
  · cases h
  · exact h
def z95 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (div i 16) with
  | some blk => nth blk (mod i 16)
  | none => none
theorem z86 {l : List α} {i : Nat} {x : α} (h : z95 (toC16 l) i=some x) : x ∈ l:=by
  unfold z95 at h
  cases hb : nth (toC16 l) (div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact z174 (z99 hb) (z99 h)
abbrev Tabs:=List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV:=t.1
def Tabs.kws (t : Tabs) : List KwD:=t.2.1
def Tabs.perms (t : Tabs) : List (List Nat):=t.2.2.1
def Tabs.mts (t : Tabs) : List Nat:=t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat:=t.2.2.2.2
def z122 (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=bif blt i n0 then (match z95 cuts i with
    | some c => z126 u k rest a b z ka kb c
    | none => false)
  else bif blt i n1 then
    if !u&&beq (add rest.length (add (bl ka) (bl kb))) k then
      match z95 kwms (Nat.sub i n0) with
      | some q => z187 (z27 rest a b z ka kb) q
      | none => false
    else false
  else
    let d:=Nat.sub i n1
    match nth perms (div d nl),z95 nx (mod d nl) with
    | some l,some s =>
      let kd:=z27 rest a b z ka kb
      beq kd.length s.length &&(bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (z71 l w) s))
    | _,_ => false
def z19 : List (Nat × Nat × Nat × Nat)→List Nat
  | [] => [0]
  | (_,_,_,kw)::ws => match z19 ws with | [] => [kw] | sf::sfs => lor kw sf::sf::sfs
def z81 (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=if blt k (add rlen (add (bl ka) (bl kb)))||!(beq m allM) then some hs
  else match hs with
    | h::hs' => if z122 u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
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
def z42 (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=bif u then
    let z0:=land a b
    match (if beq z0 0||beq z0 z38||mem1 z0 s then some hs
      else z20 true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (xor (land ua ub) (land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1:=lor a b
    match (if beq z1 0||beq z1 z38||mem1 z1 s then some hs1
      else z20 true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (xor (lor ua ub) (lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2:=xor a (land a b)
    match (if beq z2 0||beq z2 z38||mem1 z2 s then some hs2
      else z20 true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (xor (Nat.sub ua (land ua ub)) (Nat.sub va (land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3:=xor b (land a b)
    if beq z3 0||beq z3 z38||mem1 z3 s then some hs3
    else z20 true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (xor (Nat.sub ub (land ub ua)) (Nat.sub vb (land vb va))) prefWs bsWs hs3
  else
    let z0:=land a b
    match (if beq z0 0||beq z0 z38||mem1 z0 s then some hs
      else z20 false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (land (land ua ub) (lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1:=lor a b
    if beq z1 0||beq z1 z38||mem1 z1 s then some hs1
    else z20 false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (land (lor ua ub) (land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat)→List Nat→List Nat→Nat→List Nat→Option (List Nat)
  | [],_,_,_,hs => some hs
  | (b,ub,vb,kbM)::bs,_::bsWs,_::sfs,prefK,hs =>
    let sfAfter:=match sfs with | x::_ => x | [] => 0
    let kRest:=lor prefK sfAfter
    match z42 u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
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
  let uw:=z36 blkM pow2N w PM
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
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=(∀ c ∈ t.cuts,CutP u R T c)∧t.kws.all (kwOK T)=true∧t.perms.all (z165 T)=true ∧ t.mts.all (fun p => blt p 64&&T.testBit p)=true ∧ t.xts.all (fun n => blt n 64&&!(T.testBit n))=true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=t.kws.all (kwOK T)&&t.perms.all (z165 T) &&t.mts.all (fun p => blt p 64&&tbF T p) &&t.xts.all (fun n => blt n 64&&!(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts,CutP u R T c) (h : tabsRestOK T t=true) : TabsP u R T t:=by
  simp only [tabsRestOK,z152,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem z150 {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next,z7 u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o=true) (nk : (z41 rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ z27 rest a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi : z122 u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i=true) :
    z7 u (W T) k (z41 rest a b (nb o a b) ja jb).toFinset:=by
  unfold z122 at hi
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
          have hall : ∀ x ∈ z27 rest a b (nb o a b) ja jb,mem1 (z71 l x) s=true:=by
            cases hel : l.isEmpty
            · rw [hel,Bool.cond_false,List.all_eq_true] at hall0; exact hall0
            · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
              have hl0 : l=[]:=by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym:=List.all_eq_true.mp ht.2.2.1 l (z99 hp1)
          have hlt5 : ∀ j ∈ l,j < 5:=by
            simp only [z165,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym; exact hsym.1
          rw [← z73]
          apply z156 l hsym
          have hsub : (((z27 rest a b (nb o a b) ja jb).map (z71 l)).map W).toFinset ⊆ (s.map W).toFinset:=by
            intro v hv
            rw [List.mem_toFinset,List.mem_map] at hv
            obtain ⟨y,hy,rfl⟩:=hv
            rw [List.mem_map] at hy
            obtain ⟨x,hx,rfl⟩:=hy
            have hm:=hall x hx
            obtain ⟨y,hy,he⟩:=List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y,hy,by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((z27 rest a b (nb o a b) ja jb).map (z71 l)).map W).Nodup:=by
            have hgen : ∀ kr : List Nat,(kr.map W).Nodup→((kr.map (z71 l)).map W).Nodup:=by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
                refine ⟨?_,ih hd.2⟩
                rintro ⟨_,⟨y,hy,rfl⟩,he⟩
                exact hd.1 ⟨y,hy,z172 l hlt5 he⟩
            exact hgen _ (z117 nk)
          have hcard : (s.map W).toFinset.card≤(((z27 rest a b (nb o a b) ja jb).map (z71 l)).map W).toFinset.card:=by
            rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true hlen]
            have hle:=List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (z86 hn1)
    · rw [h2,Bool.cond_true] at hi
      by_cases hkwu : (!u&&beq (add rest.length (add (bl ja) (bl jb))) k)=true
      · simp only [hkwu,ite_true] at hi
        cases hg : z95 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← z73]
          obtain ⟨q,hq,rfl⟩:=List.mem_map.mp (z86 hg)
          have hqok : kwOK T q=true:=List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true,Bool.not_eq_true'] at hkwu
          obtain ⟨hu,hlen⟩:=hkwu
          have hlen' : (z27 rest a b (nb o a b) ja jb).length=k + 1:=by
            rw [z104]
            have e:=Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [z41,z15,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map,bl,Bool.cond_true,Bool.cond_false,Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact z191 (z117 nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1,Bool.cond_true] at hi
    cases hg : z95 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact z170 (ht.1 q (z86 hg)) ho4 nk hi
def z84 (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=x.2.1 < 2 ^ (P.length * Q.length) ∧ x.2.2.1 < 2 ^ (P.length * Q.length) ∧ x.2.2.2 < 2 ^ (P.length * Q.length) ∧ x.1 < 2 ^ 64 ∧ ∀ i j (_hi : i < P.length) (_hj : j < Q.length),x.2.1.testBit (i * Q.length + j)=x.1.testBit P[i] ∧ x.2.2.1.testBit (i * Q.length + j)=(if u=true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧ x.2.2.2.testBit (i * Q.length + j)=(if u=true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i]&&!(x.1.testBit Q[j])))
def z9 (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=mask < 2 ^ (P.length * Q.length) ∧ ∀ i j (_hi : i < P.length) (_hj : j < Q.length),∀ w ∈ l,mask.testBit (i * Q.length + j)=false → if u=true then w.testBit P[i]=w.testBit Q[j] else (!(w.testBit P[i])||w.testBit Q[j])=true
theorem z107 (u : Bool) (P Q : List Nat) : z9 u P Q 0 [] :=⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw => by cases hw⟩
theorem z18 {u P Q m1 m2 l1 l2} (h1 : z9 u P Q m1 l1) (h2 : z9 u P Q m2 l2) :
    z9 u P Q (lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [z34,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem z33 {u P Q x} (hx : z84 u P Q x) : z9 u P Q x.2.2.2 [x.1]:=by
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
    z84 u P Q (w,z36 (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),vw',bif u then xor (z36 (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else land (z36 (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length; set N:=Q.length
  set uw:=z36 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=mul (z12 w (Q.map (Nat.pow 2))) (z24 N M)
  set vw':=bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N):=z144 N w P
  have hvw : vw < 2 ^ (M * N):=z80 N M (z12 w (Q.map (Nat.pow 2))) (z64 w Q)
  have hall : Nat.sub (Nat.pow 2 (mul M N)) 1=2 ^ (M * N) - 1:=rfl
  have hvw' : vw' < 2 ^ (M * N):=by
    cases hu : u
    · simp only [vw',hu,Bool.cond_false,hall]; exact z90
    · simp only [vw',hu,Bool.cond_true]; exact hvw
  have hkw : (bif u then xor uw vw' else land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=z133 N w P i j hi hj
  have etv : vw.testBit (i * N + j)=w.testBit Q[j]:=by
    rw [z77 N M (z12 w (Q.map (Nat.pow 2))) (z64 w Q) i j hi hj,z93 w Q j hj]
  have hlt_idx : i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _=(i + 1) * N:=by rw [Nat.succ_mul]
      _≤M * N:=Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j)=(if u=true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu : u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,z96 hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte]; exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,z16,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,z62,etu,etv']
    simp only [↓reduceIte]
theorem z116 (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),(∀ x ∈ ws,z84 u P Q x) → z9 u P Q ((z19 ws).headD 0) (ws.map Prod.fst)
  | [],_ => z107 u P Q
  | x::xs,hxs => by
    have ih:=z116 u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx:=z33 (hxs x (List.mem_cons_self ..))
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
theorem z103 {u : Bool} {P Q : List Nat} {z kz : Nat}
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
theorem z130 {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),uz.testBit (i * Q.length + j)=z.testBit P[i]∧vz.testBit (i * Q.length + j)=z.testBit Q[j]) :
    z9 u P Q (bif u then xor uz vz else land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
  set K:=P.length * Q.length
  have hk_lt : (bif u then xor uz vz else land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K:=by
    cases u
    · exact Nat.and_lt_two_pow _ z90
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _=(i + 1) * Q.length:=by rw [Nat.succ_mul]
      _≤P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [z16,z96 hv_lt hlt_idx,eu,ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm; exact hm))
  · rw [z62,eu,ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm; exact hm))
theorem z30 (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z::z15 ja a (z15 jb b [])).map W).toFinset=(z41 rest a b z ja jb).toFinset:=by
  ext v; cases ja <;> cases jb <;> simp only [z41,z15,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem z83 {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next,z7 u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o=true) (nk : (z41 (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ z27 (prefWs ++ bsWs) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq : s.length - 2=(prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb)≤k)
    (hmc : z9 u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset=(z41 (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : z81 u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs=some hs') :
    z7 u (W T0) k (z41 (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
  unfold z81 at hbr
  cases hc : blt k (add (s.length - 2) (add (bl ja) (bl jb)))||!(beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : z122 u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact z150 ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact z102 ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem z129 {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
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
    z7 u (W T0) k (z41 (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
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
  have nk : (z41 (prefWs ++ bsWs) a b z ja jb).Nodup:=by
    have n1:=z65 jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ z15 jb (W b) ((prefWs ++ bsWs).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [z15,ite_true,List.mem_cons,not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,z65 ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a::b::(prefWs ++ bsWs)).map W:=by
      rcases z79 hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases z79 h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ z27 (prefWs ++ bsWs) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases z146 hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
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
        · exact z83 ht hn opk nk sub rlen_eq hfit (z18 hkR hkz) (z30 (prefWs ++ bsWs) a b z false false) hchk
        · exact z83 ht hn opk nk sub rlen_eq hfit (by have h:=z18 (z18 hkR hkz) hkb; rwa [List.append_assoc] at h) (z30 (prefWs ++ bsWs) a b z false true) h3
        · exact z83 ht hn opk nk sub rlen_eq hfit (by have h:=z18 (z18 hkR hkz) hka; rwa [List.append_assoc] at h) (z30 (prefWs ++ bsWs) a b z true false) h2
        · exact z83 ht hn opk nk sub rlen_eq hfit (by have h:=z18 (z18 hkR hkz) (z18 hka hkb); rwa [List.append_assoc] at h) (z30 (prefWs ++ bsWs) a b z true true) h1
theorem z136 {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next,z7 u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a::b::(prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb)≤k)
    (ha : z84 u t.mts t.xts (a,ua,va,kaM)) (hb : z84 u t.mts t.xts (b,ub,vb,kbM))
    (hkR : z9 u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b)≠zero) (hnot1 : W (nb o a b)≠one)
    (hpk : z42 u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs=some hs_out) :
    z7 u (W T) k (z41 (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    z129 ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (z33 ha) (z33 hb) (kz:=kz) hkz (hs:=hs1) (hs':=hs2) hchk
  have ha_u:=fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v:=fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u:=fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v:=fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold z42 at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true,↓reduceIte] at ha_v hb_v
    cases hr0 : (if beq (land a b) 0||beq (land a b) z38||mem1 (land a b) s then some hs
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
          change (beq (land a b) 0||beq (land a b) z38||mem1 (land a b) s)=false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=z103 (u:=false) (z:=nb 0 a b) (kz:=land (land ua ub) (lor va vb))
            (Nat.and_lt_two_pow (land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [z16,z16,z34,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _=(if false=true then _ else ((land a b).testBit _&&!((land a b).testBit _)))
            rw [z16,z16]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=not_skip_of hnot0 hnot1 hfresh
          change (beq (lor a b) 0||beq (lor a b) z38||mem1 (lor a b) s)=false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=z103 (u:=false) (z:=nb 1 a b) (kz:=land (lor ua ub) (land va vb))
            (Nat.and_lt_two_pow (lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [z16,z34,z16,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _=(if false=true then _ else ((lor a b).testBit _&&!((lor a b).testBit _)))
            rw [z34,z34]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if beq (land a b) 0||beq (land a b) z38||mem1 (land a b) s then some hs
        else z20 true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (land a b) kaM kbM kRest (xor (land ua ub) (land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if beq (lor a b) 0||beq (lor a b) z38||mem1 (lor a b) s then some hs1
          else z20 true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (lor a b) kaM kbM kRest (xor (lor ua ub) (lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if beq (xor a (land a b)) 0||beq (xor a (land a b)) z38||mem1 (xor a (land a b)) s then some hs2
            else z20 true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (xor a (land a b)) kaM kbM kRest (xor (Nat.sub ua (land ua ub)) (Nat.sub va (land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o=0∨o=1∨o=2∨o=3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=not_skip_of hnot0 hnot1 hfresh
            change (beq (land a b) 0||beq (land a b) z38||mem1 (land a b) s)=false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=z130 (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _=(land a b).testBit _∧_=(land a b).testBit _
              rw [z16,z16]; exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=not_skip_of hnot0 hnot1 hfresh
            change (beq (lor a b) 0||beq (lor a b) z38||mem1 (lor a b) s)=false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=z130 (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _=(lor a b).testBit _∧_=(lor a b).testBit _
              rw [z34,z34]; exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=not_skip_of hnot0 hnot1 hfresh
            change (beq (xor a (land a b)) 0||beq (xor a (land a b)) z38||mem1 (xor a (land a b)) s)=false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=z130 (u:=true) (z:=nb 2 a b) (@z53 ua ub _ ha.1) (@z53 va vb _ ha.2.1) (fun i j hi hj => by
              rw [z43,z43,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _=(xor a (land a b)).testBit _∧_=(xor a (land a b)).testBit _
              rw [z62,z16,z62,z16]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=not_skip_of hnot0 hnot1 hfresh
            change (beq (xor b (land a b)) 0||beq (xor b (land a b)) z38||mem1 (xor b (land a b)) s)=false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=z130 (u:=true) (z:=nb 3 a b) (@z53 ub ua _ hb.1) (@z53 vb va _ hb.2.1) (fun i j hi hj => by
              rw [z43,z43,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _=(xor b (land a b)).testBit _∧_=(xor b (land a b)).testBit _
              rw [z62,z16,z62,z16]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem z162 {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),wsWs=ws.map Prod.fst → (∀ x ∈ ws,z84 u P Q x)→z9 u P Q prefK prefWs → goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (z19 ws) prefK hs=some hs_out → ∀ w ∈ ws,∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),(w.1::(pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧ z9 u P Q kRest (pW ++ bW) ∧ z42 u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs'=some hs_r:=by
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
      have hsuf:=z116 u P Q tl htl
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
        cases hpk_eq : z42 u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs,tlWs,lor prefK sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : z9 u P Q (lor prefK hd.2.2.2) (hd.1::prefWs):=by
              have hc:=z18 (z33 hhd) hkP
              rwa [show lor hd.2.2.2 prefK=lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1::prefWs) tl tlWs (z19 tl) (lor prefK hd.2.2.2) hs1=some hs_out:=by
              rw [hst]; exact hgo
            obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1::prefWs) (lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,kRest,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem z200 {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),wsWs=ws.map Prod.fst → (∀ x ∈ ws,z84 u P Q x)→z9 u P Q prefK prefWs → goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (z19 ws) prefK hs=some hs_out → ∀ x ∈ ws,∀ y ∈ ws,x.1≠y.1 → (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),(x.1::y.1::(pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧ z9 u P Q kRest (pW ++ bW) ∧ z42 u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs'=some hs_r) ∨ (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),(y.1::x.1::(pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧ z9 u P Q kRest (pW ++ bW) ∧ z42 u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs'=some hs_r):=by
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
              have hc:=z18 (z33 hhd) hkP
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
    have lt:=(z186 ha).2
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
    apply z178 ndW hTm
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
    have hpairs:=z200 winfo s [] 0 hs hs_out hfst.symm hwinfo (z107 u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},z84 u t.mts t.xts (p1,u1,v1,k1)→z84 u t.mts t.xts (p2,u2,v2,k2) → (p1::p2::(pW ++ bW)).Perm s → z9 u t.mts t.xts kRest (pW ++ bW) → z42 u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs'=some hs_r → allowed u o→W (nb o p1 p2)=bin d (W a) (W c) → ((pW ++ bW).length + (bl ja + bl jb)≤k) → z7 u (W T) k (z41 (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact z136 ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,kRest,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,kRest,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e1:=(hperm.map W).erase (W a); simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length=(pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb)≤k:=by
        have h:=hlen; unfold z28 at h
        cases ka <;> cases kb <;> simp only [z15,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (z28 (s.map W) (W a) (W c) d ka kb).toFinset=(z41 (pW ++ bW) a c (nb d a c) ka kb).toFinset:=by
        unfold z28 z41; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [z15,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e]; exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a); simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length=(pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka)≤k:=by
        have h:=hlen; unfold z28 at h
        cases ka <;> cases kb <;> simp only [z15,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=z168 hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (z143 hd _ _).symm) fits
      have e : (z28 (s.map W) (W a) (W c) d ka kb).toFinset=(z41 (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset:=by
        unfold z28 z41; rw [W_nb,z143 hd]; ext v; cases ka <;> cases kb <;> simp only [z15,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e]; exact r
theorem z82 {u R T E t k next} (hB : baseOK T R E=true) (ht : TabsP u R T t)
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
      · exact z82 hB ht hn ss hs' hl st hst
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
  exact z82 hB ht hI Wpart hs h
def fOf (T : Nat) (x : Fin 6→Bool) : Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat:=if T.testBit 0 then T ^^^ z38 else T
def z11 : List Sig:=z25 [0,1,2,3,4,5]
def z56 (r : Row) (i : Fin 6) : Bool:=bit r (z11.getD i.val zero)
theorem z196 : List.ofFn (fun i : Fin 6 => z11.getD i.val zero)=z11:=rfl
theorem z203 (r : Row) : List.ofFn (z56 r)=z11.map (bit r):=by rw [← z196,List.map_ofFn]; rfl
theorem z190 : ∀ p : Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i)=p:=by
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
theorem z113 (r : Row) (i : Fin 6) : z56 r i=r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩ => exact (z10 r (xN 0)).trans (z54 0 r)
  | ⟨1,_⟩ => exact (z10 r (xN 1)).trans (z54 1 r)
  | ⟨2,_⟩ => exact (z10 r (xN 2)).trans (z54 2 r)
  | ⟨3,_⟩ => exact (z10 r (xN 3)).trans (z54 3 r)
  | ⟨4,_⟩ => exact (z10 r (xN 4)).trans (z54 4 r)
  | ⟨5,_⟩ => exact (z10 r (xN 5)).trans (z54 5 r)
theorem z179 (r : Row) : PEqualNP.MetaComplexity.tableIndex (z56 r)=r.val:=by
  have he : z56 r=fun i : Fin 6 => r.val.testBit i.val:=funext (z113 r)
  rw [he]; exact z190 r
theorem z137 (T : Nat) : ∀ r : Row,bit r (W T)=fOf T (z56 r):=by
  intro r; rw [z10]; simp only [fOf,z179]
theorem z160 (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((z47 C.gates z11).getD i zero)=(C.wires (List.ofFn (z56 r))).getD i false:=by
  rw [← b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),z203]; rfl
def z161 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) + (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem z124 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    z56 (z161 b0 b1 b2 b3 b4 b5) i =(match i with | ⟨0,_⟩ => b0 | ⟨1,_⟩ => b1 | ⟨2,_⟩ => b2 | ⟨3,_⟩ => b3 | ⟨4,_⟩ => b4 | ⟨5,_⟩ => b5):=by
  rw [z113]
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
    z56 (z161 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))=x:=by
  funext i; rw [z124]
  match i with
  | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((z47 C.gates z11).getD C.output zero==W T)=true) :
    ∀ x : Fin 6→Bool,C.eval (List.ofFn x)=fOf T x:=by
  have heq' : (z47 C.gates z11).getD C.output zero=W T:=eq_of_beq heq
  intro x
  rw [← z140 x]
  change (C.wires (List.ofFn (z56 (z161 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false=_
  rw [← z160 C h C.output (z161 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',z137]
theorem z192 {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ z38 else T_raw) [0,1,2,3,4,5] E=true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u=false→∀ g ∈ C.gates,z22 g=false)
    (h0 : T_raw.testBit 0=false∨u=true)
    (computes : ∀ x : Fin 6→Bool,C.eval (List.ofFn x)=fOf T_raw x) :
    ∃ k,k≤C.gates.countP (fun g => !z22 g)∧z26 u (W (if T_raw.testBit 0 then T_raw ^^^ z38 else T_raw)) k z11.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ z38 else T_raw
  have b:=z31 hB
  have goalEq : (z47 C.gates z11).getD C.output zero=W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row:=⟨j,hj⟩
    exact (z160 C legal C.output r).trans ((computes (z56 r)).trans (z137 T_raw r).symm)
  have hnorm : nrm u (W T_raw)=W Tp:=by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp=T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw : bit 0 (W T_raw)=false:=(z10 0 T_raw).trans hb0
      rw [ht,z155 hbw]
    · have hu : u=true:=h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp=T_raw ^^^ z38:=by simp only [Tp,hb0,ite_true]
      have hbw : bit 0 (W T_raw)=true:=(z10 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw,Bool.true_and,ite_true]
      apply z37; intro r; rw [bit_neg,z10,z10]
      have hfr : z38.testBit r.val=true:=by have:=r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor,hfr]; cases T_raw.testBit r.val <;> rfl
  have out:=get_rep (u:=u) (z47 C.gates z11) C.output
  unfold z69 at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=extract (u:=u) C.gates z11 legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold z11 at sub
  rw [z158 b.2.2.2.1] at sub
  have eq : S=z11.toFinset:=by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact z76 run z11 a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem z189 {u : Bool} {T L : Nat} {E} (hB : baseOK T [0,1,2,3,4,5] E=true) (low : LowN u [0,1,2,3,4,5] T L) :
    ∀ k,k < L→¬z26 u (W T) k z11.toFinset:=by
  intro k small run
  have nd : z11.Nodup:=(z31 hB).2.2.1
  have steps:=z142 run z11 nd rfl
  obtain ⟨q,bank,built,hit,_⟩:=z92 (z29 (z31 hB).2.2.2.2.2) steps (z11.map z6) z13.start (fun _ h => Or.inl h)
  have bound:=low q bank built hit
  omega
theorem z181 (g : Gate) (hg : g.op=GateOp.and∨g.op=GateOp.or) (a b : List Bool)
    (hle : ∀ i,a.getD i false=true→b.getD i false=true) :
    g.op.eval (g.inputs.map fun i => a.getD i false)=true → g.op.eval (g.inputs.map fun i => b.getD i false)=true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq]; rintro h1 _ ⟨i,hi,rfl⟩; exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq]; rintro ⟨_,⟨i,hi,rfl⟩,h1⟩; exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem z39 (gs : List Gate) (hgs : ∀ g ∈ gs,g.op=GateOp.and∨g.op=GateOp.or)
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
      exact z181 g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)∧g.inputs.length≤2)
    (hno : ∀ g ∈ gs,z22 g=false) :
    ∀ g ∈ gs,g.op=GateOp.and∨g.op=GateOp.or:=by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have:=hno g hg
    simp only [z22,h,Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP z22=1) :
    ∃ pre g post,gs=pre ++ g::post∧z22 g=true ∧ (∀ x ∈ pre,z22 x=false)∧(∀ x ∈ post,z22 x=false):=by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : z22 g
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
      have hz0 : gs.countP z22=0:=by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : z22 x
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
    gs.countP z22 + gs.countP (fun q => !z22 q)=gs.length:=by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases z22 g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=blt p0 64&&blt p1 64&&blt p2 64&&blt p3 64 &&beq (land p0 p1) p0&&beq (land p1 p2) p1&&beq (land p2 p3) p2 &&T.testBit p0&&!(T.testBit p1)&&T.testBit p2&&!(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : beq (plainOf T) Tp=true)
    (hnm : nm2OK T p0 p1 p2 p3=true)
    (hB : baseOK Tp [0,1,2,3,4,5] E=true)
    (hf : LowN true [0,1,2,3,4,5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False:=by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ z38 else T)=Tp:=Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ z38 else T) [0,1,2,3,4,5] E=true:=hTpEq.symm ▸ hB
  simp only [nm2OK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01'⟩,h12'⟩,h23'⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
  have h01 : p0 &&& p1=p0:=Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2=p1:=Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3=p2:=Nat.eq_of_beq_eq_true h23'
  obtain ⟨C,legal,hs,correct⟩:=h
  change C.gates.length≤t at hs
  have twoNots : 2≤C.gates.countP z22:=by
    by_contra hlt2
    have hle1 : C.gates.countP z22≤1:=by omega
    let x:=fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64),C.eval (x p)=T.testBit p:=by
      intro p hp
      rw [correct]; unfold fOf; have:=z190 ⟨p,hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP z22) with h0 | hpos
    · have hno : ∀ g ∈ C.gates,z22 g=false:=fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false=true :=z39 C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1)=false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP z22=1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)∧q.inputs.length≤2 :=fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)∧q.inputs.length≤2 :=fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op=GateOp.not:=by cases hgo : g.op <;> simp only [z22,hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW:=fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW:=fun p : Nat => pre.foldl stepW (x p)
      let gval:=fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat,C.wires (x p)=post.foldl stepW (preW p ++ [gval p]):=by
        intro p; unfold Circuit.wires; rw [eqg,List.foldl_append,List.foldl_cons]
      have hpre01 : ∀ i,(preW p0).getD i false=true→(preW p1).getD i false=true :=z39 pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false=true→(preW p2).getD i false=true :=z39 pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false=true→(preW p3).getD i false=true :=z39 pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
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
          apply z39 post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3)=false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0=true:=not_eval_anti g hgop hpre01 hv1
        have hstep01:=le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false=true:=by
          rw [wsplit p1]
          apply z39 post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1)=false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum:=countP_split C.gates
  have lt : C.gates.countP (fun q => !z22 q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=z192 hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact z189 hB hf k (by omega) (hTpEq ▸ run)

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
def WT : List (List Nat) := [[0xffffffff00000000,0xff00ff00ff00ff00,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xffffffffcccccccc,0xfff0fff0fff0fff0,0xff000000ff000000,0xffffffffaaaaaaaa,0xffaaffaaffaaffaa,0xf000f000f000f0,0xffffffff00aa00aa,0xffff0000,0xaa00aa00aa00aa,0xff00ff00aa00aa,0xffff000000000000,0xaaaaaaaa,0xffccccccffcccccc,0xffaa0000ffaa0000,0xff00ff00,0xff00ff0000000000,0xffffffffffff0000,0xffffcccccccccccc,0x3333000033330000,0xffffff00cccccc,0xf0f0f0f0a0a0a0a,0xffaaffaa,0xf0fff000f0fff0,0xfff00000fff00000,0xffffff00000000,0xff00ff00ffaaffaa,0xffff0000aaaa0000,0x33330000,0xffffccccffffcccc,0xcccccccc,0xffffff00aaaaaa,0xffff0000cccc0000,0xff000000ff0000,0xffaaaaaaffaaaaaa,0xff000000ff00,0xff00ff00cc00cc,0xffccffccffccffcc,0xff00ff00ff00,0xfff0fff0,0xff000000ff330000,0xffff00000000,0xffcccccc,0xff00ff00cc00cc00,0xffccffcccccccccc,0xffffffffff00ff00,0xaaaa0000aaaa0000,0xff000000ffaa0000,0xf000f000a000a,0xf0f0f0f0a0a0a0a0,0xfff00000fff0,0xffff000000aa0000,0xffffffff00aaaaaa,0xff00ff00000000,0xffeeccccffeecccc,0xfff0fff0ffa0ffa0,0xffffcccceeeecccc,0xff000000ffff0000,0x3333333300000000],[0xaaaaaa00aaaaaa,0xffffffffff000000,0xfff0f0f0fff0f0f0,0xffaa0000ffaa,0xccccffffcccccccc,0xffffffff33330000,0xff0fff0fff0aff0a,0xa0a0a0a0a0a0a0a,0xffeecccc,0xffff000000ff0000,0xf0f0f0f000a000a,0xffffffffffcccccc,0xf0f0f000f0f0f0,0xff0000ffff0000,0xff000000ffaaaaaa,0xfffffffff0f0f0f0,0xffccffcc,0xffffffffffaa0000,0xf0f0f0f0fff0fff0,0xfff0fff0ccc0ccc0,0xffffffffaaaa0000,0xf000f000a000a0,0xeeeeeeeeeeeeeeee,0xffffffffffaaffaa,0xf000f000f000f00,0xeeeecccceeeecccc,0x3300330033003300,0xff000000ff550000,0xff0fff0faa0aaa0a,0xaaaa0000aaaa,0xffffff00ffffff00,0xfff0fff0aaa0aaa0,0xffffaaaaaaaaaaaa,0xffff00ff00000000,0xf0f0f0f000a000a0,0xccffffffcccccccc,0xffffcccc,0xffaaffaaffaa,0xaa00aa00aa00aa00,0xff00ff00ff000000,0xff000000ff00ff00,0xfff0fff000a000a0,0xff00ff000000ff00,0xffffffffeeeecccc,0x5555000055550000,0xffffffffffeecccc,0xffff00ffffff0000,0xfff0fff000000000,0xfffff0f0fffff0f0,0xfafafafafafafafa,0x3333333333330000,0xff000000ffcccccc,0xffffffff0000ff00,0xaaaaaaaaaaaa,0xffff0000cccc,0xccffccffcccccccc,0xaaaaaaaaffaaffaa,0x55ffff00000000,0xffff00aa00aa00aa,0xffff0000ff000000,0xfff00000,0xfff0fff0fff0,0x5555555544444444,0xffffaaaaffffaaaa],[0x55ffff0044cccc,0xffcc0000ffcc0000,0xfff0fff0f0f0f0f0,0xffffff00aa00aa,0xffff00ffaaaa00aa,0xff550000ff550000,0xffccccccffeecccc,0xffff000000330000,0xf0a0f0a0f0a0f0a,0xffffffffffccffcc,0xf0f0f0f00000000,0x5555555500000000,0xffffffff00ff0000,0xaaffaaffaaaaaaaa,0xff00ffffaaffaa,0xff00ff00cccccccc,0xaa00aa,0xff0fff0f000a000a,0xffff00ff00aa00aa,0xffffcccccceecccc,0xf000f0fff0fff0,0x33003300,0xffffffffffffcccc,0xaaaaaaaa00aa00aa,0xff55ff5500000000,0xf0f0f0f0c0c0c0c,0xff00ffff00ff00,0x5500550055005500,0xbbbbbbbbaaaaaaaa,0xffaaffaaaaaaaaaa,0xff550000,0xfffcfffccccccccc,0xffffffff00cccccc,0xff00cc00cc00cc,0xffff00ffffff00cc,0xc0c0c0c0c0c0c0c,0xf000f000f000f000,0xffaa000affaa000a,0xffffffff0000aaaa,0xffff0000cccccccc,0xff00ff00ff00cc00,0xffff0000aaaaaaaa,0xaaaa8888aaaa8888,0xffffffffaaaa8888,0xff00ff00ff00cc,0xffccffccffcc,0xffffcccccccc,0xffffccccffcccccc,0xffff000055550000,0xffffffffeeeeeeee,0xf0f0f0f000f000f0,0xcccccc00cccccc,0xccccccccffccffcc,0xffaa00aaffaa00aa,0xaa00aaffaaffaa,0xffffffff00f0fff0,0xfff0fff0fcf0fcf0,0xaaaaaaaa88888888,0xfff0fff000f000f0,0x2222222222222222,0xaa00aaaaaaaaaa,0xaa00aa00aaaaaaaa,0xcccc0000ffff0000,0xaaaaaaaa00000000],[0xff0f000fff0a000a,0xf0f0fff0f0f0fff0,0xff00ff0055005500,0xddddddddcccccccc,0xbbaabbaabbaabbaa,0xccccccccffffcccc,0xffff00aaffff00aa,0xff00cc00ff00cc,0xff00cc00ff00cc00,0xff55ff55cc44cc44,0xaaffaa00aaffaa,0x5555ffff4444cccc,0xffff0000aaaa,0xffaaaaaa,0xff00ffff00000000,0x88888888aaaaaaaa,0xffffff00ff00ff00,0xccddffffcccccccc,0xffffccccaaaa8888,0xffffaaaaaaaa,0xffaa0000ffaaffaa,0xf5f0f5f0f5f0f5f0,0xffffffffcceeccee,0xff000000,0xfaf0faf0faf0faf0,0x22222222,0xffffff00,0xcc00cc00ff00ff00,0xffffffff88888888,0xffff000faaaa000a,0xff00ff0000aa00aa,0xffaacc88ffaacc88,0xffaaffaacc88cc88,0xffff00ffcccc00cc,0xff000000ffaa,0xff00ffaaffaaffaa,0xffaaffaa00000000,0xffcc0000ffcc,0x3333333300220022,0xff330000,0xffffff0044cccc,0xf0f0f0f000a0a0a,0x33000000330000,0xffffffffaaaa000a,0xffff0000eeee0000,0x33303330,0xffeeffeecccccccc,0xeeeeeeeecccccccc,0xffaa000000000000,0xffaaffaa00aa00aa,0xcccccccccccc,0xff00ff00aa00aa00,0xaaaa0000ffff0000,0xffaaffaaeeaaeeaa,0xaa00aa22aa22aa,0xaaa0aaa0aaa0aaa0,0xc0c0c0c0c0c0c0c0,0xff000000ffaa000a,0xffffffff0000ffaa,0xffccffffcccccccc,0xffff0000000f0000,0xff00ffaaaaaaaa,0xffffffff0000fff0,0xffddffddcccccccc],[0xffff000000550000,0xffaa0000,0xfffff0f0,0xff00ff00ff0000,0x88aa88aa88aa88aa,0x5555444455554444,0xafafafafaaaaaaaa,0xa0a0a0a0a0a0a0a0,0xa0aaa0aaa0aaa0aa,0xff0f000faa0a000a,0xffffff00aa0000,0xfff000f0ffa000a0,0xffff4444cccc,0xccccccccffcccccc,0xffffffff44444444,0xffffff00cccccc00,0xffff0000ffcc0000,0xff00000000000000,0xffff00ffffaa00aa,0x33223322,0xffffffffffaaaaaa,0xffffffff88aa88aa,0xaaaa000aaaaa000a,0xf0fff0,0xffffaaaa,0xbbaabbaa,0xaaaaffffaaaaaaaa,0xa0a0a0a0aaaaaaaa,0xffccffcc00000000,0xff00ff00ffffff00,0xf000f0f0f0f0f0,0xeecceecceecceecc,0xf0f00000f0f00000,0xafaaafaaafaaafaa,0xfcfcfcfcfcfcfcfc,0xffff0000ffaa0000,0xff00ff00cc44cc44,0xffccffccffcccccc,0xff0f000f00000000,0xff000000fff0fff0,0xccccccccffeecccc,0xffffccffcccccccc,0xf0f0f000a0a0a0,0xf0f0f000a0a0a,0xffff000f00000000,0xffff555500000000,0xfffff0f0f0f0f0f0,0xffffffff0000,0xff005500ff005500,0xaaaaffaaaaaaffaa,0xff00aa00aa00aa,0x55ff000055ff0000,0xccffccccccffcccc,0xff00ffaaff00ffaa,0xaaaa00aaaaaa00aa,0xaa00aa33aa33aa,0xf0fff000a0aaa0,0xff00ff00cc88cc88,0xff000000ff220000,0xf0f0f0f000a0a0a0,0xffffffff00330000,0xf0f0f0f0fffafffa,0x5544444455444444,0xfff0000000000000],[0xff000000aa000000,0xff00aaaaffaa,0xffff33330000,0xaaaa0000bbbb0000,0xfff0fff0ccc0fff0,0xfffafffaeeeaeeea,0xffffff00ff0000,0xffffffffaaaa00aa,0xcc88cc88ffaaffaa,0xffff005500000000,0xffffffcccccccccc,0xf0f0c0c0c0c0c0c,0x33bb33bb00aa00aa,0xff00aa00ff00aa00,0xff00aa00ff00aa,0xaaaaaa,0xf3f0f3f0f3f0f3f0,0xff000000ff003300,0xfffafffaaaaaaaaa,0xaaaa0000aaaaaaaa,0xff00ff00f000f0,0xfff0fff00000fff0,0x5555ffff00000000,0x55550000ffff0000,0xffffcccc00000000,0x3333000000000000,0xffffff0000000000,0xeecc0000eecc,0xffaaff00ffaaff00,0xff00f000ff00f000,0x8888888888888888,0xff0f0f0fff0a000a,0xffffffaaaaaaaa,0xf000f0ffa0ffa0,0xffffffff00880088,0xffffcccfeeeeccce,0xfff0fff000a0aaa0,0xf000f033f033f0,0xffff000000aa00aa,0xfffff0f0ccccc0c0,0xffff000000aa,0xff00ff00ff550000,0xaaaaaaaaaaaa8888,0xa000a222a222a,0xffffffffff330000,0xffff00cc,0xffffffff0a0a0a0a,0xffffaaaacccc8888,0xffffeeeecccccccc,0xfffff0f000000000,0xff55cc44ff55cc44,0xaaffff00aa00aa,0xffffffff55550000,0x3300000033000000,0xbb00bb00aa00aa,0xff88ff88ffaaffaa,0xaaaafffaaaaafffa,0xa000aaaaaaaaa,0xff00ffffff00ff00,0xf0f0f0f0cccccccc,0xff00ffcccccccc,0xff000033ff0000,0xff000000cc000000,0x5555444444444444],[0xccccffccccccffcc,0xffffaaaa00000000,0xffff0000ffffaaaa,0xff0000,0xffffff00ffff0000,0xcc00cc00cccccccc,0xffff0c0cffff0c0c,0xffffaa00ffffaa00,0xaa000000aa,0xcccc0000cccc,0xff33ff00ff33ff00,0xf00ff000f00ff00,0x3030303030303030,0xffeeccce,0xfff0fff0cce0cce0,0xffffff00eecccc,0xaafafffaaafafffa,0xf000fff0aff0a,0xfff00000aaa00000,0xffffffffeeeeccce,0xfff0fff0aaa00000,0xff550000cc440000,0xffff0000ccee0000,0xfffafffa00aa00aa,0xf0f0f0f0ccc4ccc4,0xff00000055550000,0xfffccccccccccccc,0xfff0fff0eee0eee0,0xffffff00330000,0xff00ffffccffcc,0xfff0fff0ccf0ccf0,0xffff000fcccc000c,0xff00000033330000,0xffc0ccc0ffc0ccc0,0xddddffffcccccccc,0xffffddddcccccccc,0xffeecccccccccccc,0xccccccccffeeffee,0xffaaffaa0000ffaa,0xf0fff0ffa0aaa0aa,0xfff0fff0faf0faf0,0xff000000ff005500,0xffffcccc55554444,0xffffffff55554444,0xffffffffffcc0000,0xc0f0c0f0c0f0c0f0,0xff00ff00ee00ee,0xff00ff00ff22ff22,0xaaaaaaaabbaabbaa,0x5555555555554444,0xff000000cc0000,0xaaaaffaa,0xff000000cccc0000,0xf000f030f030f0,0xffffffff00cc00cc,0x30333000303330,0xaaffffffaaaaaaaa,0xffffff00f0f0f0,0xf0c0c0c0f0c0c0c,0xccccffff00000000,0x5500ff005500ff00,0x55005500ff00ff00,0xcc00ff00cc00ff00,0xaaaa0000],[0xaa00aa00ff00ff00,0xffffffff33003300,0xff33ff33ff00ff00,0xff00ffffcc00cccc,0xcc00cccccccccc,0xffff0000ffffff00,0xcfcccfcccfcccfcc,0xfafa0000fafa,0x55ff44cc55ff44cc,0xaaaaaa00aaaaaa00,0xaa00aaaaaa00aaaa,0xf0f0c0c0f0f0c0c,0xf000f0f0f000f0f0,0xa8a8a8a8a8a8a8a8,0xecececececececec,0xaa88aa88aa88aa88,0xaaa0aaa0aaa0aaa,0x3330333033303330,0xfcccfcccfcccfccc,0xf0ffc0ccf0ffc0cc,0xf0f00000f0f0000,0xffffffffffeeccce,0xfff0fff0ffa00000,0xff44cc44ff44cc44,0xfff0fff000a0fff0,0xf000f0fff500f0,0xfff0f0f0ffa000a0,0xf0f0fff000a0ffa0,0xf0f0fff000a000a0,0xf0f000f000a000a0,0xaaffffffaaeecccc,0xff00ff33aa33aa,0xff00ffffaa00aa,0xff00000000550000,0xff0000ffaa0000,0xffffffffaaffaa,0xffcccccc55444444,0xffffffffffaa000a,0xfff0fff0aaa08880,0xff0aff0aff2aff2a,0xfff0f0f000a0a0a0,0xfff0f0f0ffa0a0a0,0xff0f0f0fff0a0a0a,0xccfcfffccccccccc,0xffcfcccfcccccccc,0xffaa0000ffaaaaaa,0xffffffffffaacc88,0xffffffff00aaffaa,0xffeeccceffeeccce,0xffff00aacccc0088,0xffff00aaccee00aa,0xff55cc44,0xff50ff50,0xfffff0f000aa00a0,0xffffff0000aa0000,0xf0f0f0f0f0a0f0a,0xffff0000ffaa,0xf0f0f0f0f0f000a,0xff00ff00ff00aa,0xaaffffffaaaa0000,0xccffffffcceeeeee,0xff00ff0033330000,0xffff00ff00cc00cc,0xffffffffcccc],[0xff00cc00ee00cc00,0xf0f000f0a0a000a0,0xf0f000f0a0a000a,0xff33ff00aa22aa,0xf0f0f0f0a0a0808,0xffaa8888ffaa8888,0xff55ff44,0xf0000333f0000,0xfff0fff0fff0ccc0,0xfff03330fff0,0xffffffffccccfffc,0xff00ff00ffccffcc,0xf0fff000000000,0xff0aff0affaaffaa,0x55aa55aa55aa55aa,0x55ff55ff00aa00aa,0x55f055f055f055f0,0x55005500ffaaffaa,0xf0a0f0a0ffaaffaa,0xffaaffaaccaaccaa,0xfff0fff000500050,0xa000affaaffaa,0xffffccddcccccccc,0xffffffaaffaaffaa,0xffff00aa,0xfffffffff0faf0fa,0xffffffffffff00aa,0xfaf0faf00aa00aa,0xaa00aa00aa,0xff00ff00aa000000,0xffff5555cccc4444,0xeeeeffffcccccccc,0xaaaaffff8888cccc,0x55555555aaaaaaaa,0xccffccff88aa88aa,0xff00ff22aa22aa,0xfff0fff0f5f0f5f0,0x33003300bbaabbaa,0xf000f00afaaafaa,0xff00ff00eeaaeeaa,0xffccffccffcc0000,0xffcc0000ffccffcc,0xffff003300000000,0xffffffccffcc,0xffaaff88ffaaff88,0xff55ff44ff55ff44,0xaaaa8888,0x55554444,0xccccffffcccc,0xff00ff33330000,0x3300000033330000,0xffccccccffffcccc,0x5555000077770000,0xff00ff00dd00dd00,0xff55ff55ff44ff44,0xaaaaaaaa88aa88aa,0xfff00000ccc00000,0xff00fff0ff00fff0,0xff00ffffff00ffcc,0xafaaafaa,0xffffffffa0aaa0aa,0xf0fff0ffc0ccc0cc,0xaf00af00aa00aa,0xffa0ffa0ffaaffaa],[0xffff0000ffff00,0xff00ff00ff33ff00,0xffffffffaaaaffaa,0xaaaa00aa,0xff000033330000,0xffffffff22aa22aa,0xaa00ff00aa00aa,0xffaaff00ffaaffaa,0xfff0ccc0ccc0ccc0,0xccfcfffcccfcfffc,0xffeeeeeeffeeeeee,0xf0000ffff0000,0xffffcccfcccccccc,0xf0c0c0c0ffcccccc,0xaa000000aaaaaaaa,0xccccffcccccc,0xfff0fff0f0f0fff0,0xffffaaaaffaaaaaa,0xaaaa00aaaaaa,0xaaaaffaaffaaffaa,0xaaaa00aa00aa00aa,0xf0f0fff0fff0fff0,0xff0aff0aff0aff0a,0xf500f500f500f500,0xffffffffaa00aa00,0x550000ffff0000,0xffaaffaaffaa0000,0xaa0000ffff0000,0xaa00aaffff00aa,0xaaff0000aaff0000,0xffffffff55005500,0xff55ff00ff55ff00,0xaa00ff00aa00ff00,0xaaaaffff00000000,0xffaaffaaff00ff00,0xff00ff00aaaaaaaa,0xff55ff55ff00ff00,0xffcc0000ffff0000,0xffffffccffccffcc,0xccff0000ccff0000,0xffff0000ccff0000,0x5550555055505550,0xffffffff0f000f00,0xff00f000ff00f0,0xff00ff00f000f000,0xff0fff0fff00ff00,0xf000f000ff00ff00,0xffff3333ffff0000,0xffcc0000cccc0000,0x5544554444444444,0xf0c0f0c0c0c0c0c,0xffff0000ff00,0xaaaaaaaaffffaaaa,0x55550000,0xaaaaaaaa0000aaaa,0x4444444444444444,0xfafac8c8fafac8c8,0xfafafa00fafafa,0xfa00fafafa00fafa,0xffffeeccffffeecc,0xddffccccddffcccc,0xcceecccccceecccc,0xffddccccffddcccc,0xff0c0c0cff0c0c0c],[0xcff0c0c0cff0c0c,0xf0fafafaf0fafafa,0xaa000000aa0000,0xffff3300ffff3300,0xf0000000f0000000,0xfff00000fff0000,0xff0f0000ff0f0000,0xccc0ccc0ccc0ccc,0xa888a888a888a888,0xeeeceeeceeeceeec,0xaa0aaa0aaa0aaa0a,0xccfcccfcccfcccfc,0xfcfc0000fcfc,0x8080808080808080,0x7070707070707070,0x4c4c4c4c4c4c4c4c,0x2a2a2a2a2a2a2a2a,0xa2a2a2a2a2a2a2a2,0x8a8a8a8a8a8a8a8a,0xfaffeaeefaffeaee,0xfff0aaa0fff0aaa,0xf0cffcc0f0cffcc,0xf0c0ffccf0c0ffcc,0xfff0ccc0fff0ccc,0xfaaafaaafaaafaaa,0xff000f00ff000f00,0xf000ff00f000ff00,0xf0f0f000f0f0f000,0xf0f000f0f0f000f0,0xf0f00000f0f0,0xffffff0044ccc4,0x55fff50044ccc4,0xfff0fff0cca0cca0,0xff0fff0fcc0acc0a,0xffff0044cccc,0xfff0fff0cce4cce4,0xf000f033a033a0,0xf000f330a330a,0xf000f0ffa000a0,0xf000fff0a000a,0xffcfcccfffceccce,0xf0fff0ffa0ffa0,0xfff0fff0ffa000a0,0xfff000f0ffa0ffa0,0xfff0fff0aff0a,0xff0fff0fff0a000a,0xff0f000fff0aff0a,0xffccccccffeeccce,0xfff0fff0ffa0aaa0,0xa000a332a332a,0xffaa00aaffaa0088,0xffffffffccceccce,0xff00ff0000220022,0xffff000000880000,0xffffffffcceecccc,0xffff0000cccccc44,0xffff000000aa0022,0xffff0000cceecccc,0xff0fff0fcc0ecc0e,0xffcfffcfccceccce,0xc000c0ccc4ccc4,0xffffffffccc4ccc4,0xf0f0f000a000a0,0xf0f0f000a000a],[0xffffff550000,0xffffffffcc44cccc,0xfffafffacceaccea,0xfff000f0aaa000a0,0xfff0f000aaa0a,0xf0fff000a0ffa0,0xff00cc00ff44cc44,0xf000f0f0a0f0a0,0xf000f0f0a0f0a,0xff00cc00ee44cc44,0xff0f000fff5f000a,0xfff0fff088a088a0,0xff550000ff770000,0xa0f0f0f0a0e0e0e,0xffaa0000ffbb0000,0xa0aaaaaaa0a8a8a8,0x5055555550545454,0xffffffcccccccc,0xff000000cccccccc,0xffffffff00aa22aa,0xffffffff00aa0088,0xffeaeeeaffeaeeea,0x4454555444545554,0xfff0fff0aaa000a0,0xfffaeeeaeeeaeeea,0xffffffffcccccc,0xff0aff0acc08cc08,0xaaaa0000ffaaffaa,0xaaaaffaaffaa,0x220022ffaaffaa,0xffaacc88,0xffffcccc00550044,0x3322ffaaffaa,0xcc88ffaaffaaffaa,0x33220000ffaaffaa,0xffaaffaaffaacc88,0xf0affaaffaa,0xff000000ffaaffaa,0xffffff00aaffaa,0xaaffaaffaa,0xffffffffffaa00aa,0xffaa00aa,0xff00ffaaffaa,0xaa0000ffaaffaa,0xffffffaaffaa,0xffff0000ffaaffaa,0xccccffeeffeeffee,0xf0f0fffafffafffa,0xffeeffeeffeecccc,0xcc88cc88ffaacc88,0xffffaaaa00aa00aa,0xffffcceecccccccc,0xffddcccccccccccc,0xffffcccc00aa0088,0xcfcfcfcfccceccce,0xc0c0c0c0ccc4ccc4,0xffffffff000a000a,0xcccccc44cccc,0xffffffff00aa0000,0xff000000ffaa00aa,0xffdd0000cccc0000,0xffeeffee00aa00aa,0xffffccee00aa00aa,0x33bb00aa00aa00aa],[0xff55ff55ff55cc44,0xfffff0fa00aa00aa,0xffffffaa00aa00aa,0xffaaffff00aa00aa,0xffff00aaffaa00aa,0xffffcceecceeccee,0xcc44cc44ff55cc44,0x5544ffcc4444cccc,0xff55ff00cc44cc00,0x55444444ffcccccc,0xccffffff88aaaaaa,0xff00cc00ff55cc44,0x33ff00ff22aa00aa,0xffcccccceecccccc,0x33333300222222,0xffffffffff550000,0xeeeecccc,0xff00cc00ffaacc88,0xffccccccddcccccc,0xffff0000cccc8888,0xffff000044440000,0x33000000bbaaaaaa,0xff00cc00ffaaeeaa,0xffff0000eeeeaaaa,0xffccccccffeeeeee,0xffff0000ffaaaaaa,0xaa888888ffcccccc,0xbbaabbaabbaa,0xbbaa0000bbaabbaa,0xf0f0f0f080a080a,0xffff88aa88aa88aa,0xffaaff88,0xffaaff88aaaa8888,0xaaaa8888ffaaff88,0xff0fff0fee0eee0e,0xffffff00eeeeee,0xff000000ff110000,0xff000000ff222222,0xffff000022222222,0xff550000ff440000,0x33300000,0xffff0000cccf0000,0xff0fff0fff0fcc0c,0xf0f0f0f33330000,0xaaaaaa00888888,0xaaffffffaaeeeeee,0x55555500444444,0xaa000000aa222222,0xf0fffffff0fcfcfc,0xf0f0f000c0c0c,0xffffff00ccffcc,0xff00ff33cc33cc,0xff00ff00ff330000,0xffffff00cc00cc,0xff00ff00ff33cc00,0xff000000cc00cc,0xaaaaaa22aaaaaa,0xffaaffaaffaaff88,0xff55ff55ff55ff44,0xffaaffaaffaaeeaa,0xaa00aa00aa22aa,0xfff0fff0fff0fcf0,0xf000f000f030f0,0xaa00aa00aa0088],[0x55005500550044,0xf000f000f000c0,0xf000f000f000c,0xffff0000ffcccccc,0xff00ff00ffcccccc,0xbbbbbb00aaaaaa,0xbbbb00bbaaaa00aa,0xff888888ffaaaaaa,0x50555000505550,0xffc0ffc0ccc0ccc0,0xccfcccfcfffcfffc,0x30003033303330,0xfffcfffcccfcccfc,0xfffc0000cccc0000,0xf0ffc0ccc0ccc0cc,0xaaaaffaaaaaa,0xffffaaaa00aaaaaa,0xffeeeeeeaaaaaaaa,0x222222aaaaaaaa,0xf0f0f0f0fffcfcfc,0xffff0000ffffcccc,0xffcccc00cccccc,0xf0f0f0f0a0a000a,0xaaffaaffffaaffaa,0xaa00aa0000aa00aa,0xffff0000ffaa00aa,0xffaaeeaaeeaaeeaa,0xaa22aa22aa22aa,0xfff0fcf0fcf0fcf0,0xffff00ccffff00cc,0xaaaaaaaa5555aaaa,0xff00ff0000ffff00,0xff0aff0a,0xf5f5f5f5c4c4c4c4,0xffff0000aa000000,0xddffddffcccccccc,0xaa000000ffff0000,0x55ff55ff44cc44cc,0xf0a0f0a,0xffff0000ffffffaa,0xffaa,0xffff00aa00000000,0xff55000000000000,0xffffffffaaff0000,0xffff000055000000,0xeeffeeffcccccccc,0x55000000ffff0000,0xaaffaaff88cc88cc,0xffaaff00,0xffaaff00aaaa0000,0xaaaa0000ffaaff00,0xffffffff00ff00aa,0xff00aaffffaaaa,0xffffaaaa00ff00aa,0xff00ffaa,0xff00ffaa0000aaaa,0xaaaaff00ffaa,0xff55ff00,0xffaa0000ff000000,0xffaaaaaaff000000,0xaaaaaaaaffff0000,0xffff00ffffff00aa,0xff005500ff00,0xff00000055000000],[0xff000000ff00aa00,0xff550000ff000000,0xff555555ff000000,0x5555ff550000ff00,0xffcc000000000000,0xffcc0000,0x330000ffff0000,0xffff0000ffffffcc,0xffccffcc0000ffcc,0xffffffff33000000,0xffffffffccff0000,0xccff0000ffff0000,0xffff000033000000,0x33000000ffff0000,0xffffffffff00cc00,0xffffffff00ff00cc,0xff00ccffffcccc,0xffffccccff00cc00,0xffffcccc00ff00cc,0xff00cc00ffffcccc,0xff33ff00,0xffffffffcc00ff00,0xffaaffaaff88ff88,0x5500550077007700,0xff00ff00ee00ee00,0xffff0000dddd0000,0xaa00aa00bb00bb00,0xff0fff0fff0cff0c,0xf000f000f300f300,0xffffff00ffccff00,0xff003300ff00,0xff00ff00cc00ff00,0xff330000ff000000,0x33ff000000ff0000,0xff333333ff000000,0xcccccc00ffffff00,0x3333ff330000ff00,0x33ff333300ff0000,0xffffffff00ff00f0,0xff00f0fffff0f0,0xfffff0f000ff00f0,0xff0f0f0fff000000,0xaa888888aa888888,0xffcccccc00000000,0xffcccccccccccccc,0xcccccc,0xffffff0000ff00,0xffff00ffff000000,0xff0000ffffff00,0xffffff0000ff0000,0xff00ffffff00,0xccffcccccccccccc,0xffeeffeeeeeeeeee,0xaa88aa8888888888,0xffcc0000cccc,0xff00ffffff0000,0xff00ff00ffff0000,0xffffff00ff00,0xffff0000ff00ff00,0xcccc00cccccc,0xcccc0000ffcc0000,0xffffeeeeeeeeeeee,0xaaaa888888888888,0xff00cc00cc00cc00],[0xccccffccffccffcc,0xcccccccceeeecccc,0x88888888aaaa8888,0x4444444455554444,0xaaaaaaaaffaaaaaa,0xaaaaaaaa00aaaaaa,0xffaaffaaaaaaffaa,0xaa00aaaaaa00aa,0xf5f5f5f500000000,0x55ff55ff00000000,0xaaffaaff00000000,0x33003300000000,0x3300330000000000,0xccffccff00000000,0xf0fff0ff00000000,0x3333330033333300,0xff000000000000,0x3333333333003300,0xf0f0f0f0fffff0f0]]

def s0_T:=0xa8eca8eca8eca8ec
def s0_E:=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s0_B:baseOK s0_T R4 s0_E=true:=by decide +kernel
def s0_Z:List SliceD:=[]
theorem s0_Z_ok:∀ p∈s0_Z,SliceProp true R4 s0_T p:=z0
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tabs:=(s0_C.map (mkCut true s0_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
theorem s0_cfg:DC R4 s0_T s0_E s0_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff [4,8,32,64,128,2048,8192,32768] [1,2,16,256,512,1024,4096,16384]:=mkD s0_t s0_B s0_Z_ok rfl (by decide +kernel)
def s0_d_3:=rdLv WT 1024 1 [] 0x1190a4
theorem s0_l_3:LV s0_T 3 s0_d_3:=mkL [] s0_d_3 2 2 0 0 0x0 s0_cfg (LevelN_nil true s0_T 2) rfl rfl (by decide +kernel)
theorem s0_L:LowN true R4 s0_T 4:=lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T:=0xacacacacacacacac
def s1_E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s1_B:baseOK s1_T R3 s1_E=true:=by decide +kernel
def s1_Z:List SliceD:=[]
theorem s1_Z_ok:∀ p∈s1_Z,SliceProp true R3 s1_T p:=z0
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[],[[]],[2,3,5,7],[0,1,4,6])
theorem s1_cfg:DC R3 s1_T s1_E s1_t 0 0 15 4 4 16 0x1111 0xffff [4,8,32,128] [1,2,16,64]:=mkD s1_t s1_B s1_Z_ok rfl (by decide +kernel)
def s1_d_2:=rdLv WT 1024 1 [] 0x190a3
theorem s1_l_2:LV s1_T 2 s1_d_2:=mkL [] s1_d_2 2 2 0 0 0x0 s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
theorem s1_L:LowN true R3 s1_T 3:=lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T:=0xa8cca8cca8cca8cc
def s2_E:=[(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
theorem s2_B:baseOK s2_T R4 s2_E=true:=by decide +kernel
def s2_Z:List SliceD:=[]
theorem s2_Z_ok:∀ p∈s2_Z,SliceProp true R4 s2_T p:=z0
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[],[[]],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
theorem s2_cfg:DC R4 s2_T s2_E s2_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff [4,8,64,128,2048,8192,32768] [1,2,16,32,256,512,1024,4096,16384]:=mkD s2_t s2_B s2_Z_ok rfl (by decide +kernel)
def s2_d_3:=rdLv WT 1024 1 [] 0x1190a4
theorem s2_l_3:LV s2_T 3 s2_d_3:=mkL [] s2_d_3 2 2 0 0 0x0 s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
theorem s2_L:LowN true R4 s2_T 4:=lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T:=0xeefaeefaeefaeefa
def s3_E:=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s3_B:baseOK s3_T R4 s3_E=true:=by decide +kernel
def s3_Z:List SliceD:=[]
theorem s3_Z_ok:∀ p∈s3_Z,SliceProp true R4 s3_T p:=z0
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
theorem s3_cfg:DC R4 s3_T s3_E s3_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff [2,8,16,32,64,128,512,1024,2048,8192,16384,32768] [1,4,256,4096]:=mkD s3_t s3_B s3_Z_ok rfl (by decide +kernel)
def s3_d_3:=rdLv WT 1024 1 [] 0x1190a4
theorem s3_l_3:LV s3_T 3 s3_d_3:=mkL [] s3_d_3 2 2 0 0 0x0 s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
theorem s3_L:LowN true R4 s3_T 4:=lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T:=0xeee0eaeaeee0eaea
def s4_E:=[(0,0,1),(1,4,6),(2,2,6),(3,17,25),(4,1,17)]
theorem s4_B:baseOK s4_T R5 s4_E=true:=by decide +kernel
def s4_Z:=[(0xf0f0f0f,4,[3,0,1,4],false),(0xcccccccc,4,[2,3,0,4],false),(0xff00ff,4,[2,0,1,4],false)]
theorem s4_Z_ok:∀ p∈s4_Z,SliceProp true R5 s4_T p:=zC (mS s4_B s2_B s2_L 0 (by decide +kernel)) (zC (mS s4_B s3_B s3_L 2 (by decide +kernel)) (zC (mS s4_B s0_B s0_L 0 (by decide +kernel)) (z0)))
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[],[[]],[1,3,5,6,7,9,11,13,14,15,21,22,23,25,26,27,29,30,31],[0,2,4,8,10,12,16,17,18,19,20,24,28])
theorem s4_cfg:DC R5 s4_T s4_E s4_t 3 3 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff [2,8,32,64,128,512,2048,8192,16384,32768,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648] [1,4,16,256,1024,4096,65536,131072,262144,524288,1048576,16777216,268435456]:=mkD s4_t s4_B s4_Z_ok rfl (by decide +kernel)
def s4_d_4:=rdLv WT 1024 2 [] 0x10b256208ca9df5
theorem s4_l_4:LV s4_T 4 s4_d_4:=mkL [] s4_d_4 4 2 0 0 0x0 s4_cfg (LevelN_nil true s4_T 3) rfl rfl (by decide +kernel)
def s4_x_4:=toC16 s4_d_4
theorem s4_n_4:2=s4_d_4.length:=by decide +kernel
def s4_d_5:=rdLv WT 1024 1 [] 0x41190a5
theorem s4_l_5:LV s4_T 5 s4_d_5:=mkL s4_x_4 s4_d_5 4 2 8 0 0x70c17d s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
theorem s4_L:LowN true R5 s4_T 6:=lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T:=0xa8aca8aca8aca8ac
def s5_E:=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s5_B:baseOK s5_T R4 s5_E=true:=by decide +kernel
def s5_Z:List SliceD:=[]
theorem s5_Z_ok:∀ p∈s5_Z,SliceProp true R4 s5_T p:=z0
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
theorem s5_cfg:DC R4 s5_T s5_E s5_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff [4,8,32,128,2048,8192,32768] [1,2,16,64,256,512,1024,4096,16384]:=mkD s5_t s5_B s5_Z_ok rfl (by decide +kernel)
def s5_d_3:=rdLv WT 1024 1 [] 0x1190a4
theorem s5_l_3:LV s5_T 3 s5_d_3:=mkL [] s5_d_3 2 2 0 0 0x0 s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
theorem s5_L:LowN true R4 s5_T 4:=lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T:=0xaaacaaacaaacaaac
def s6_E:=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s6_B:baseOK s6_T R4 s6_E=true:=by decide +kernel
def s6_Z:=[(0xff,3,[0,1,2],false)]
theorem s6_Z_ok:∀ p∈s6_Z,SliceProp true R4 s6_T p:=zC (mS s6_B s1_B s1_L 0 (by decide +kernel)) (z0)
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
theorem s6_cfg:DC R4 s6_T s6_E s6_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff [4,8,32,128,512,2048,8192,32768] [1,2,16,64,256,1024,4096,16384]:=mkD s6_t s6_B s6_Z_ok rfl (by decide +kernel)
def s6_d_3:=rdLv WT 1024 1 [] 0x1190a4
theorem s6_l_3:LV s6_T 3 s6_d_3:=mkL [] s6_d_3 2 2 1 0 0x0 s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
theorem s6_L:LowN true R4 s6_T 4:=lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T:=0x6666666666666666
def s7_E:=[(0,0,1),(1,0,2)]
theorem s7_B:baseOK s7_T R2 s7_E=true:=by decide +kernel
def s7_Z:List SliceD:=[]
theorem s7_Z_ok:∀ p∈s7_Z,SliceProp true R2 s7_T p:=z0
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[],[[]],[1,2],[0,3])
theorem s7_cfg:DC R2 s7_T s7_E s7_t 0 0 3 2 2 4 5 15 [2,4] [1,8]:=mkD s7_t s7_B s7_Z_ok rfl (by decide +kernel)
def s7_d_2:=rdLv WT 1024 1 [] 0x10a2
theorem s7_l_2:LV s7_T 2 s7_d_2:=mkL [] s7_d_2 2 2 0 0 0x0 s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
theorem s7_L:LowN true R2 s7_T 3:=lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T:=0x2c2c2c2c2c2c2c2c
def s8_E:=[(0,4,5),(1,0,2),(2,1,5)]
theorem s8_B:baseOK s8_T R3 s8_E=true:=by decide +kernel
def s8_Z:=[(0xaa,3,[1,2],false)]
theorem s8_Z_ok:∀ p∈s8_Z,SliceProp true R3 s8_T p:=zC (mS s8_B s7_B s7_L 1 (by decide +kernel)) (z0)
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[],[[]],[2,3,5],[0,1,4,6,7])
theorem s8_cfg:DC R3 s8_T s8_E s8_t 1 1 31 3 5 32 0x421 0x7fff [4,8,32] [1,2,16,64,128]:=mkD s8_t s8_B s8_Z_ok rfl (by decide +kernel)
def s8_d_3:=rdLv WT 1024 1 [] 0x190a3
theorem s8_l_3:LV s8_T 3 s8_d_3:=mkL [] s8_d_3 2 2 4 0 0x0 s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
theorem s8_L:LowN true R3 s8_T 4:=lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T:=0x3e3e3e3e3e3e3e3e
def s9_E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s9_B:baseOK s9_T R3 s9_E=true:=by decide +kernel
def s9_Z:=[(85,3,[1,2],false)]
theorem s9_Z_ok:∀ p∈s9_Z,SliceProp true R3 s9_T p:=zC (mS s9_B s7_B s7_L 0 (by decide +kernel)) (z0)
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,4,5],[0,6,7])
theorem s9_cfg:DC R3 s9_T s9_E s9_t 1 1 7 5 3 8 0x1249 0x7fff [2,4,8,16,32] [1,64,128]:=mkD s9_t s9_B s9_Z_ok rfl (by decide +kernel)
def s9_d_3:=rdLv WT 1024 1 [] 0x190a3
theorem s9_l_3:LV s9_T 3 s9_d_3:=mkL [] s9_d_3 2 2 4 0 0x0 s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
theorem s9_L:LowN true R3 s9_T 4:=lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T:=0xafc0afc0afc0afc
def s10_E:=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s10_B:baseOK s10_T R4 s10_E=true:=by decide +kernel
def s10_Z:=[(0x3333,4,[0,2,3],false)]
theorem s10_Z_ok:∀ p∈s10_Z,SliceProp true R4 s10_T p:=zC (mS s10_B s8_B s8_L 0 (by decide +kernel)) (z0)
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[],[[]],[2,3,4,5,6,7,9,11],[0,1,8,10,12,13,14,15])
theorem s10_cfg:DC R4 s10_T s10_E s10_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff [4,8,16,32,64,128,512,2048] [1,2,256,1024,4096,8192,16384,32768]:=mkD s10_t s10_B s10_Z_ok rfl (by decide +kernel)
def s10_d_4:=rdLv WT 1024 1 [] 0x1190a4
theorem s10_l_4:LV s10_T 4 s10_d_4:=mkL [] s10_d_4 2 2 8 0 0x0 s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
theorem s10_L:LowN true R4 s10_T 5:=lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T:=0x2e2e2e2e2e2e2e2e
def s11_E:=[(0,0,1),(1,0,2),(2,2,6)]
theorem s11_B:baseOK s11_T R3 s11_E=true:=by decide +kernel
def s11_Z:List SliceD:=[]
theorem s11_Z_ok:∀ p∈s11_Z,SliceProp true R3 s11_T p:=z0
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,5],[0,4,6,7])
theorem s11_cfg:DC R3 s11_T s11_E s11_t 0 0 15 4 4 16 0x1111 0xffff [2,4,8,32] [1,16,64,128]:=mkD s11_t s11_B s11_Z_ok rfl (by decide +kernel)
def s11_d_2:=rdLv WT 1024 1 [] 0x190a3
theorem s11_l_2:LV s11_T 2 s11_d_2:=mkL [] s11_d_2 2 2 0 0 0x0 s11_cfg (LevelN_nil true s11_T 1) rfl rfl (by decide +kernel)
theorem s11_L:LowN true R3 s11_T 3:=lowSearch s11_B s11_l_2 (by decide +kernel)

def s12_T:=0xaf80af80af80af8
def s12_E:=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s12_B:baseOK s12_T R4 s12_E=true:=by decide +kernel
def s12_Z:=[(0x3333,4,[0,2,3],false)]
theorem s12_Z_ok:∀ p∈s12_Z,SliceProp true R4 s12_T p:=zC (mS s12_B s8_B s8_L 0 (by decide +kernel)) (z0)
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[],[[]],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
theorem s12_cfg:DC R4 s12_T s12_E s12_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff [8,16,32,64,128,512,2048] [1,2,4,256,1024,4096,8192,16384,32768]:=mkD s12_t s12_B s12_Z_ok rfl (by decide +kernel)
def s12_d_4:=rdLv WT 1024 1 [] 0x1190a4
theorem s12_l_4:LV s12_T 4 s12_d_4:=mkL [] s12_d_4 2 2 8 0 0x0 s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
theorem s12_L:LowN true R4 s12_T 5:=lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T:=0x88ba88ba88ba88ba
def s13_E:=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s13_B:baseOK s13_T R4 s13_E=true:=by decide +kernel
def s13_Z:List SliceD:=[]
theorem s13_Z_ok:∀ p∈s13_Z,SliceProp true R4 s13_T p:=z0
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
theorem s13_cfg:DC R4 s13_T s13_E s13_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff [2,8,16,32,128,2048,32768] [1,4,64,256,512,1024,4096,8192,16384]:=mkD s13_t s13_B s13_Z_ok rfl (by decide +kernel)
def s13_d_3:=rdLv WT 1024 1 [] 0x1190a4
theorem s13_l_3:LV s13_T 3 s13_d_3:=mkL [] s13_d_3 2 2 0 0 0x0 s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
theorem s13_L:LowN true R4 s13_T 4:=lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T:=0xffe0ffe0ffe0ffe
def s14_E:=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s14_B:baseOK s14_T R4 s14_E=true:=by decide +kernel
def s14_Z:=[(0x3333,4,[0,2,3],false)]
theorem s14_Z_ok:∀ p∈s14_Z,SliceProp true R4 s14_T p:=zC (mS s14_B s9_B s9_L 0 (by decide +kernel)) (z0)
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11],[0,12,13,14,15])
theorem s14_cfg:DC R4 s14_T s14_E s14_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff [2,4,8,16,32,64,128,256,512,1024,2048] [1,4096,8192,16384,32768]:=mkD s14_t s14_B s14_Z_ok rfl (by decide +kernel)
def s14_d_4:=rdLv WT 1024 1 [] 0x1190a4
theorem s14_l_4:LV s14_T 4 s14_d_4:=mkL [] s14_d_4 2 2 13 0 0x0 s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
theorem s14_L:LowN true R4 s14_T 5:=lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T:=0xaaffac00aaffac
def s15_E:=[(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,1,17)]
theorem s15_B:baseOK s15_T R5 s15_E=true:=by decide +kernel
def s15_Z:=[(0xff,3,[0,1,2],false),(0xf0f0f0f,5,[0,1,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xc0c0c0c0,3,[0,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0xa0a0a0a,4,[1,3,4],false)]
theorem s15_Z_ok:∀ p∈s15_Z,SliceProp true R5 s15_T p:=zC (mS s15_B s1_B s1_L 0 (by decide +kernel)) (zC (mS s15_B s10_B s10_L 0 (by decide +kernel)) (zC (mS s15_B s12_B s12_L 0 (by decide +kernel)) (zC (mS s15_B s11_B s11_L 6 (by decide +kernel)) (zC (mS s15_B s14_B s14_L 1 (by decide +kernel)) (zC (mS s15_B s9_B s9_L 1 (by decide +kernel)) (z0))))))
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[],[[]],[2,3,5,7,8,9,10,11,12,13,14,15,17,19,21,23],[0,1,4,6,16,18,20,22,24,25,26,27,28,29,30,31])
theorem s15_cfg:DC R5 s15_T s15_E s15_t 6 6 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff [4,8,32,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,2097152,8388608] [1,2,16,64,65536,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]:=mkD s15_t s15_B s15_Z_ok rfl (by decide +kernel)
def s15_d_5:=rdLv WT 1024 5 [] 0x1c31bb904d491bb4a8b841191c5
theorem s15_l_5:LV s15_T 5 s15_d_5:=mkL [] s15_d_5 8 2 66 0 0x1a0442160e885821885802188580014d93 s15_cfg (LevelN_nil true s15_T 4) rfl rfl (by decide +kernel)
def s15_x_5:=toC16 s15_d_5
theorem s15_n_5:5=s15_d_5.length:=by decide +kernel
def s15_d_6:=rdLv WT 1024 1 [] 0x41190a5
theorem s15_l_6:LV s15_T 6 s15_d_6:=mkL s15_x_5 s15_d_6 8 8 52 0 0x8703e90e070d41a071351a03 s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
theorem s15_L:LowN true R5 s15_T 7:=lowSearch s15_B s15_l_6 (by decide +kernel)

def s16_T:=0xaaa8aaccaaa8aacc
def s16_E:=[(0,8,9),(1,0,2),(2,17,21),(3,1,9),(4,2,18)]
theorem s16_B:baseOK s16_T R5 s16_E=true:=by decide +kernel
def s16_Z:=[(0xff00ff,4,[0,1,2,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false)]
theorem s16_Z_ok:∀ p∈s16_Z,SliceProp true R5 s16_T p:=zC (mS s16_B s2_B s2_L 0 (by decide +kernel)) (zC (mS s16_B s5_B s5_L 0 (by decide +kernel)) (zC (mS s16_B s6_B s6_L 4 (by decide +kernel)) (z0)))
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[],[[]],[2,3,6,7,9,11,13,15,19,21,23,25,27,29,31],[0,1,4,5,8,10,12,14,16,17,18,20,22,24,26,28,30])
theorem s16_cfg:DC R5 s16_T s16_E s16_t 3 3 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff [4,8,64,128,512,2048,8192,32768,524288,2097152,8388608,33554432,134217728,536870912,2147483648] [1,2,16,32,256,1024,4096,16384,65536,131072,262144,1048576,4194304,16777216,67108864,268435456,1073741824]:=mkD s16_t s16_B s16_Z_ok rfl (by decide +kernel)
def s16_d_5:=rdLv WT 1024 1 [] 0x41190a5
theorem s16_l_5:LV s16_T 5 s16_d_5:=mkL [] s16_d_5 4 2 12 0 0x14321483d s16_cfg (LevelN_nil true s16_T 4) rfl rfl (by decide +kernel)
theorem s16_L:LowN true R5 s16_T 6:=lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T:=0x2828282828282828
def s17_E:=[(0,2,3),(1,1,3),(2,1,5)]
theorem s17_B:baseOK s17_T R3 s17_E=true:=by decide +kernel
def s17_Z:=[(0xaa,3,[1,2],false)]
theorem s17_Z_ok:∀ p∈s17_Z,SliceProp true R3 s17_T p:=zC (mS s17_B s7_B s7_L 1 (by decide +kernel)) (z0)
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[],[[]],[3,5],[0,1,2,4,6,7])
theorem s17_cfg:DC R3 s17_T s17_E s17_t 1 1 63 2 6 64 65 0xfff [8,32] [1,2,4,16,64,128]:=mkD s17_t s17_B s17_Z_ok rfl (by decide +kernel)
def s17_d_3:=rdLv WT 1024 1 [] 0x190a3
theorem s17_l_3:LV s17_T 3 s17_d_3:=mkL [] s17_d_3 2 2 4 0 0x0 s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
theorem s17_L:LowN true R3 s17_T 4:=lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T:=0xaec0aec0aec0aec
def s18_E:=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s18_B:baseOK s18_T R4 s18_E=true:=by decide +kernel
def s18_Z:=[(0x3333,4,[0,2,3],false),(0xaaaa,4,[1,2,3],false),(0x2222,3,[2,3],false),(0xf0f,3,[0,1,3],false)]
theorem s18_Z_ok:∀ p∈s18_Z,SliceProp true R4 s18_T p:=zC (mS s18_B s17_B s17_L 0 (by decide +kernel)) (zC (mS s18_B s9_B s9_L 1 (by decide +kernel)) (zC (mS s18_B s7_B s7_L 1 (by decide +kernel)) (zC (mS s18_B s1_B s1_L 0 (by decide +kernel)) (z0))))
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[],[[]],[2,3,5,6,7,9,11],[0,1,4,8,10,12,13,14,15])
theorem s18_cfg:DC R4 s18_T s18_E s18_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff [4,8,32,64,128,512,2048] [1,2,16,256,1024,4096,8192,16384,32768]:=mkD s18_t s18_B s18_Z_ok rfl (by decide +kernel)
def s18_d_3:=rdLv WT 1024 2 [] 0x71b51608c83df4
theorem s18_l_3:LV s18_T 3 s18_d_3:=mkL [] s18_d_3 4 2 0 0 0x0 s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3:=toC16 s18_d_3
theorem s18_n_3:2=s18_d_3.length:=by decide +kernel
def s18_d_4:=rdLv WT 1024 3 [] 0x58c5ee413b488ca4
theorem s18_l_4:LV s18_T 4 s18_d_4:=mkL s18_x_3 s18_d_4 4 2 8 0 0x1ce03 s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4:=toC16 s18_d_4
theorem s18_n_4:3=s18_d_4.length:=by decide +kernel
def s18_d_5:=rdLv WT 1024 1 [] 0x1190a4
theorem s18_l_5:LV s18_T 5 s18_d_5:=mkL s18_x_4 s18_d_5 4 4 28 0 0x39cb0e0200d0 s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
theorem s18_L:LowN true R4 s18_T 6:=lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T:=0x88fa88fa88fa88fa
def s19_E:=[(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s19_B:baseOK s19_T R4 s19_E=true:=by decide +kernel
def s19_Z:List SliceD:=[]
theorem s19_Z_ok:∀ p∈s19_Z,SliceProp true R4 s19_T p:=z0
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
theorem s19_cfg:DC R4 s19_T s19_E s19_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff [2,8,16,32,64,128,2048,32768] [1,4,256,512,1024,4096,8192,16384]:=mkD s19_t s19_B s19_Z_ok rfl (by decide +kernel)
def s19_d_3:=rdLv WT 1024 1 [] 0x1190a4
theorem s19_l_3:LV s19_T 3 s19_d_3:=mkL [] s19_d_3 2 2 0 0 0x0 s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
theorem s19_L:LowN true R4 s19_T 4:=lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T:=0xaaae8c00aaae8c
def s20_E:=[(0,6,7),(1,0,2),(2,2,6),(3,1,9),(4,1,17)]
theorem s20_B:baseOK s20_T R5 s20_E=true:=by decide +kernel
def s20_Z:=[(0x20202020,3,[3,4],false),(0xffff,4,[0,1,3,2],false),(0xa0a0a0a,4,[1,3,4],false),(0xff00ff,4,[0,1,4,2],false),(0xcccccccc,4,[4,3,2,0],true),(0xf000f,3,[0,1,4],false),(0xf0f0f0f,6,[0,1,3,4],false),(0x3030303,4,[0,3,4],false),(0x2020202,3,[3,4],false)]
theorem s20_Z_ok:∀ p∈s20_Z,SliceProp true R5 s20_T p:=zC (mS s20_B s7_B s7_L 5 (by decide +kernel)) (zC (mS s20_B s0_B s0_L 0 (by decide +kernel)) (zC (mS s20_B s9_B s9_L 1 (by decide +kernel)) (zC (mS s20_B s5_B s5_L 0 (by decide +kernel)) (zC (mS s20_B s19_B s19_L 2 (by decide +kernel)) (zC (mS s20_B s1_B s1_L 0 (by decide +kernel)) (zC (mS s20_B s18_B s18_L 0 (by decide +kernel)) (zC (mS s20_B s17_B s17_L 0 (by decide +kernel)) (zC (mS s20_B s7_B s7_L 1 (by decide +kernel)) (z0)))))))))
def s20_C:=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[(1,1,3)]),(7,[]),(8,[]),(6,[(1,2,3)]),(6,[]),(6,[(3,2,3)]),(6,[(3,2,3),(1,1,4)]),(6,[(1,2,3),(0,0,4)])]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[],[[]],[2,3,7,9,10,11,13,15,17,19,21,23],[0,1,4,5,6,8,12,14,16,18,20,22,24,25,26,27,28,29,30,31])
theorem s20_cfg:DC R5 s20_T s20_E s20_t 14 14 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff [4,8,128,512,1024,2048,8192,32768,131072,524288,2097152,8388608] [1,2,16,32,64,256,4096,16384,65536,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]:=mkD s20_t s20_B s20_Z_ok rfl (by decide +kernel)
def s20_d_3:=rdLv WT 1024 5 [] 0xa5939732234947e0a030d88e5cd133c74ca5956f4
theorem s20_l_3:LV s20_T 3 s20_d_3:=mkL [] s20_d_3 16 2 0 0 0x0 s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3:=toC16 s20_d_3
theorem s20_n_3:5=s20_d_3.length:=by decide +kernel
def s20_d_4:=rdLv WT 1024 46 [] 0x503a304f0472f31f330e1a4898508a5939733349b04e8aa032e147e095a7fd05c31f1f08e5cacb23b814793586da44a44105dcaa9242e4724fda8d5c1772e10ba188ccc92a2d18da05dcd33ee3b4d35165cac7a87272a84a8b24460f104636251d124aacb4e463b9f31f2b78be7bc66cb48fe99e5a4d319b2b094e466c4919b26b0fa387847f592b195bcb33d682c8e3a6996913ce5509517071d1826c9e31f24904a71f5
theorem s20_l_4:LV s20_T 4 s20_d_4:=mkL s20_x_3 s20_d_4 16 8 26 0 0x1f0be17c0f89f39dc001f380f9c s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4:=toC16 s20_d_4
theorem s20_n_4:46=s20_d_4.length:=by decide +kernel
def s20_d_5:=rdLv WT 1024 66 [] 0x2698f4e563f26d8fc87272b84a8b81e9b049e6117c5ec70cab62b4178c22f8bdb1393c63e3d9918fcc22f8bd98bce5e2f1c31e924aacba118f9782d6b24bd078fc23972b9647769818ec591f9845f17b1de0827a48dda4a3c9ac368269245dcad4d71bd5cd05d10b39392545a1771b485c7e62317cc6c7ea0b1f5647e6117c5ec6f82097495175c1772f188c5f31b120dc923b2678bec3e82da3f8ecb22f8bda09749128f4337c25987d05d323f964b23f308be2f63bc071cbc871f26a490438ea5
theorem s20_l_5:LV s20_T 5 s20_d_5:=mkL s20_x_4 s20_d_5 16 64 420 0 0x1aa4d57cc7e4f15fd9f06a5835bbe6f065235361f10df83447ccfb2f8f87cd84fc190be681f0be2e414c4863249f401c3f592bfaa2c3101f4ccf886733e1df72be49c924af92e38b905318c5cbb8040fa60420c6380207eb3a209804481f017cafe6367c407109f2be481a96b7c9cbba1f01f724af86ae59c8b85f0c77296ed0c7754bfa07eb14bd2419c224e389fcc4cf8df22e1885f19f2772d8b8852c8f86570bee9d6431ca03e0b0c516195377365c13071dc7700be0003b80 s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5:=toC16 s20_d_5
theorem s20_n_5:66=s20_d_5.length:=by decide +kernel
def s20_d_6:=rdLv WT 1024 19 [] 0xb23f308be2f63bc0c4f1c31d90425e6271787a923f0b58ded262f1478ec2ee3f0a34bc178b85e0bcc3365b20871d0a5
theorem s20_l_6:LV s20_T 6 s20_d_6:=mkL s20_x_5 s20_d_6 16 128 836 0 0x4b01a3f77f2f8bbf16fc5e15f8f641908949d3272b40afa1f63f87c59f9b08ffb2da1896499ca109d2c3b2be4a650fb1fc3e445fab957e29ff60df849166a9d0c9509747c92afa9aefb651f9672e754d827e0c09dc8010f8000000243a00a59f433a0a32451df558000000c600000ae4dcefae0475b9d24d65339af9d45fdbe7ef897f1801f85726588159341129897c518000b9b14c4b01496fa21920258a3a7aee56050c9530b057c00077770e0700000380004180e03a47dcf80a7bee581801040485a014b3e864801c92e8807040e0003bbb90027be77770c0701c14be58a77d00c01458300e0000057396180381beae72c301c04e58292df40c90039225bbbb9c000e0000000 s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
def s20_x_6:=toC16 s20_d_6
theorem s20_n_6:19=s20_d_6.length:=by decide +kernel
def s20_d_7:=rdLv WT 1024 1 [] 0x41190a5
theorem s20_l_7:LV s20_T 7 s20_d_7:=mkL s20_x_6 s20_d_7 16 32 50 0 0x1dddc0f2e49243773b9ce4e11ce772ee0f1c0 s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
theorem s20_L:LowN true R5 s20_T 8:=lowSearch s20_B s20_l_7 (by decide +kernel)

def s21_T:=0x6a6a6a6a6a6a6a6a
def s21_E:=[(0,0,1),(1,4,6),(2,2,6)]
theorem s21_B:baseOK s21_T R3 s21_E=true:=by decide +kernel
def s21_Z:=[(0xf0,3,[0,1],false)]
theorem s21_Z_ok:∀ p∈s21_Z,SliceProp true R3 s21_T p:=zC (mS s21_B s7_B s7_L 4 (by decide +kernel)) (z0)
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[],[[]],[1,3,5,6],[0,2,4,7])
theorem s21_cfg:DC R3 s21_T s21_E s21_t 1 1 15 4 4 16 0x1111 0xffff [2,8,32,64] [1,4,16,128]:=mkD s21_t s21_B s21_Z_ok rfl (by decide +kernel)
def s21_d_3:=rdLv WT 1024 1 [] 0x190a3
theorem s21_l_3:LV s21_T 3 s21_d_3:=mkL [] s21_d_3 2 2 5 0 0x0 s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
theorem s21_L:LowN true R3 s21_T 4:=lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T:=0x6e6e6e6e6e6e6e6e
def s22_E:=[(0,0,1),(1,0,2),(2,3,7)]
theorem s22_B:baseOK s22_T R3 s22_E=true:=by decide +kernel
def s22_Z:=[(0xf0,3,[0,1],false)]
theorem s22_Z_ok:∀ p∈s22_Z,SliceProp true R3 s22_T p:=zC (mS s22_B s7_B s7_L 4 (by decide +kernel)) (z0)
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,5,6],[0,4,7])
theorem s22_cfg:DC R3 s22_T s22_E s22_t 1 1 7 5 3 8 0x1249 0x7fff [2,4,8,32,64] [1,16,128]:=mkD s22_t s22_B s22_Z_ok rfl (by decide +kernel)
def s22_d_3:=rdLv WT 1024 1 [] 0x190a3
theorem s22_l_3:LV s22_T 3 s22_d_3:=mkL [] s22_d_3 2 2 4 0 0x0 s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
theorem s22_L:LowN true R3 s22_T 4:=lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T:=0x3cec3cec3cec3cec
def s23_E:=[(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
theorem s23_B:baseOK s23_T R4 s23_E=true:=by decide +kernel
def s23_Z:=[(0x5555,4,[1,2,3],false),(0xf0f0,4,[0,1,3],false),(0x5500,3,[1,2],false),(0xaaaa,4,[1,2,3],false)]
theorem s23_Z_ok:∀ p∈s23_Z,SliceProp true R4 s23_T p:=zC (mS s23_B s21_B s21_L 0 (by decide +kernel)) (zC (mS s23_B s9_B s9_L 4 (by decide +kernel)) (zC (mS s23_B s7_B s7_L 8 (by decide +kernel)) (zC (mS s23_B s22_B s22_L 1 (by decide +kernel)) (z0))))
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
theorem s23_cfg:DC R4 s23_T s23_E s23_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff [4,8,32,64,128,1024,2048,4096,8192] [1,2,16,256,512,16384,32768]:=mkD s23_t s23_B s23_Z_ok rfl (by decide +kernel)
def s23_d_5:=rdLv WT 1024 1 [] 0x1190a4
theorem s23_l_5:LV s23_T 5 s23_d_5:=mkL [] s23_d_5 4 2 32 0 0x204680c74022c s23_cfg (LevelN_nil true s23_T 4) rfl rfl (by decide +kernel)
theorem s23_L:LowN true R4 s23_T 6:=lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T:=0x2ce02ce02ce02ce0
def s24_E:=[(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
theorem s24_B:baseOK s24_T R4 s24_E=true:=by decide +kernel
def s24_Z:=[(0x4444,3,[2,3],false),(0xaaaa,4,[2,1,3],false),(0xff00,4,[0,1,2],false)]
theorem s24_Z_ok:∀ p∈s24_Z,SliceProp true R4 s24_T p:=zC (mS s24_B s7_B s7_L 2 (by decide +kernel)) (zC (mS s24_B s21_B s21_L 1 (by decide +kernel)) (zC (mS s24_B s8_B s8_L 8 (by decide +kernel)) (z0)))
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[],[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
theorem s24_cfg:DC R4 s24_T s24_E s24_t 3 3 1023 6 10 1024 0x4010040100401 0xfffffffffffffff [32,64,128,1024,2048,8192] [1,2,4,8,16,256,512,4096,16384,32768]:=mkD s24_t s24_B s24_Z_ok rfl (by decide +kernel)
def s24_d_5:=rdLv WT 1024 1 [] 0x1190a4
theorem s24_l_5:LV s24_T 5 s24_d_5:=mkL [] s24_d_5 4 2 30 0 0x180086800 s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide +kernel)
theorem s24_L:LowN true R4 s24_T 6:=lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T:=0x2ee02ee02ee02ee0
def s25_E:=[(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem s25_B:baseOK s25_T R4 s25_E=true:=by decide +kernel
def s25_Z:=[(0x4444,3,[2,3],false),(0xff00,3,[0,1,2],false),(0x5555,4,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
theorem s25_Z_ok:∀ p∈s25_Z,SliceProp true R4 s25_T p:=zC (mS s25_B s7_B s7_L 2 (by decide +kernel)) (zC (mS s25_B s11_B s11_L 8 (by decide +kernel)) (zC (mS s25_B s17_B s17_L 0 (by decide +kernel)) (zC (mS s25_B s11_B s11_L 4 (by decide +kernel)) (z0))))
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[],[[]],[5,6,7,9,10,11,13],[0,1,2,3,4,8,12,14,15])
theorem s25_cfg:DC R4 s25_T s25_E s25_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff [32,64,128,512,1024,2048,8192] [1,2,4,8,16,256,4096,16384,32768]:=mkD s25_t s25_B s25_Z_ok rfl (by decide +kernel)
def s25_d_4:=rdLv WT 1024 1 [] 0x118a4d0a5
theorem s25_l_4:LV s25_T 4 s25_d_4:=mkL [] s25_d_4 4 2 1 0 0xd s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
def s25_x_4:=toC16 s25_d_4
theorem s25_n_4:1=s25_d_4.length:=by decide +kernel
def s25_d_5:=rdLv WT 1024 1 [] 0x1190a4
theorem s25_l_5:LV s25_T 5 s25_d_5:=mkL s25_x_4 s25_d_5 4 2 26 0 0x2dae0000083 s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
theorem s25_L:LowN true R4 s25_T 6:=lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T:=0xaf8fa000af8fa00
def s26_E:=[(0,8,9),(1,17,19),(2,8,12),(3,1,9),(4,3,19)]
theorem s26_B:baseOK s26_T R5 s26_E=true:=by decide +kernel
def s26_Z:=[(0x80808080,3,[3,4],false),(0x10101010,3,[3,4],false),(0x33003300,3,[0,2,4],false),(0xffff0000,5,[0,1,2,3],false),(0x33333333,6,[0,2,3,4],false),(0xaaaa0000,4,[1,2,3],false),(0xaaaaaaaa,6,[1,3,4,2],false),(0x33330000,4,[0,2,3],false),(0xcccccccc,6,[0,2,3,4],false),(0xcc00cc00,3,[0,2,4],false)]
theorem s26_Z_ok:∀ p∈s26_Z,SliceProp true R5 s26_T p:=zC (mS s26_B s7_B s7_L 7 (by decide +kernel)) (zC (mS s26_B s7_B s7_L 4 (by decide +kernel)) (zC (mS s26_B s11_B s11_L 8 (by decide +kernel)) (zC (mS s26_B s12_B s12_L 16 (by decide +kernel)) (zC (mS s26_B s24_B s24_L 0 (by decide +kernel)) (zC (mS s26_B s9_B s9_L 17 (by decide +kernel)) (zC (mS s26_B s23_B s23_L 1 (by decide +kernel)) (zC (mS s26_B s8_B s8_L 16 (by decide +kernel)) (zC (mS s26_B s25_B s25_L 2 (by decide +kernel)) (zC (mS s26_B s11_B s11_L 10 (by decide +kernel)) (z0))))))))))
def s26_C:=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(8,[(0,2,3)]),(9,[])]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[],[[]],[9,11,12,13,14,15,19,20,21,22,23,25,27],[0,1,2,3,4,5,6,7,8,10,16,17,18,24,26,28,29,30,31])
theorem s26_cfg:DC R5 s26_T s26_E s26_t 11 11 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff [512,2048,4096,8192,16384,32768,524288,1048576,2097152,4194304,8388608,33554432,134217728] [1,2,4,8,16,32,64,128,256,1024,65536,131072,262144,16777216,67108864,268435456,536870912,1073741824,2147483648]:=mkD s26_t s26_B s26_Z_ok rfl (by decide +kernel)
def s26_d_4:=rdLv WT 1024 2 [] 0xca62f59421048ddf15
theorem s26_l_4:LV s26_T 4 s26_d_4:=mkL [] s26_d_4 16 2 0 0 0x0 s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
def s26_x_4:=toC16 s26_d_4
theorem s26_n_4:2=s26_d_4.length:=by decide +kernel
def s26_d_5:=rdLv WT 1024 10 [] 0x1ccc7e27896c906b24f3178df43662cd20ca4cb6a171ee84d45e2c8ee4140c8dd6
theorem s26_l_5:LV s26_T 5 s26_d_5:=mkL s26_x_4 s26_d_5 16 2 34 0 0x9242f95203ed8ed283222489da s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_x_5:=toC16 s26_d_5
theorem s26_n_5:10=s26_d_5.length:=by decide +kernel
def s26_d_6:=rdLv WT 1024 6 [] 0x591de03da418fd61eca4d45e208c8dd5
theorem s26_l_6:LV s26_T 6 s26_d_6:=mkL s26_x_5 s26_d_6 16 16 249 0 0x8427cb0183d0f9b2585ca1e906a41e94440c59d4af8484257d81df1b724b027cae0c6f8b20486802b61a004196802b8b2286104680e431716e20c8902100d00b9b7002068000000 s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_x_6:=toC16 s26_d_6
theorem s26_n_6:6=s26_d_6.length:=by decide +kernel
def s26_d_7:=rdLv WT 1024 1 [] 0x41190a5
theorem s26_l_7:LV s26_T 7 s26_d_7:=mkL s26_x_6 s26_d_7 16 8 50 0 0x717259ceae4022136620074656626 s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
theorem s26_L:LowN true R5 s26_T 8:=lowSearch s26_B s26_l_7 (by decide +kernel)

def s27_T:=0x808a808a808a808a
def s27_E:=[(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
theorem s27_B:baseOK s27_T R4 s27_E=true:=by decide +kernel
def s27_Z:List SliceD:=[]
theorem s27_Z_ok:∀ p∈s27_Z,SliceProp true R4 s27_T p:=z0
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[],[[]],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
theorem s27_cfg:DC R4 s27_T s27_E s27_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff [2,8,128,32768] [1,4,16,32,64,256,512,1024,2048,4096,8192,16384]:=mkD s27_t s27_B s27_Z_ok rfl (by decide +kernel)
def s27_d_3:=rdLv WT 1024 1 [] 0x1190a4
theorem s27_l_3:LV s27_T 3 s27_d_3:=mkL [] s27_d_3 2 2 0 0 0x0 s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
theorem s27_L:LowN true R4 s27_T 4:=lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T:=0x80808f8a80808f8a
def s28_E:=[(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,1,17)]
theorem s28_B:baseOK s28_T R5 s28_E=true:=by decide +kernel
def s28_Z:=[(0xaa00aa00,3,[4,2,1],true),(0xffff,4,[0,1,3,2],false),(0xcccccccc,4,[0,2,3,4],false),(0xff00ff,4,[0,1,2,4],false)]
theorem s28_Z_ok:∀ p∈s28_Z,SliceProp true R5 s28_T p:=zC (mS s28_B s11_B s11_L 9 (by decide +kernel)) (zC (mS s28_B s19_B s19_L 0 (by decide +kernel)) (zC (mS s28_B s13_B s13_L 2 (by decide +kernel)) (zC (mS s28_B s27_B s27_L 0 (by decide +kernel)) (z0))))
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s28_t:Tabs:=(s28_C.map (mkCut true s28_Z),[],[[]],[1,3,7,8,9,10,11,15,23,31],[0,2,4,5,6,12,13,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30])
theorem s28_cfg:DC R5 s28_T s28_E s28_t 4 4 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff [2,8,128,256,512,1024,2048,32768,8388608,2147483648] [1,4,16,32,64,4096,8192,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]:=mkD s28_t s28_B s28_Z_ok rfl (by decide +kernel)
def s28_d_3:=rdLv WT 1024 1 [] 0x70c47c6a4
theorem s28_l_3:LV s28_T 3 s28_d_3:=mkL [] s28_d_3 4 2 0 0 0x0 s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
def s28_x_3:=toC16 s28_d_3
theorem s28_n_3:1=s28_d_3.length:=by decide +kernel
def s28_d_4:=rdLv WT 1024 2 [] 0x70d04d208c7c6a5
theorem s28_l_4:LV s28_T 4 s28_d_4:=mkL s28_x_3 s28_d_4 4 2 2 0 0x1f7 s28_cfg s28_l_3 s28_n_3 rfl (by decide +kernel)
def s28_x_4:=toC16 s28_d_4
theorem s28_n_4:2=s28_d_4.length:=by decide +kernel
def s28_d_5:=rdLv WT 1024 1 [] 0x41190a5
theorem s28_l_5:LV s28_T 5 s28_d_5:=mkL s28_x_4 s28_d_5 4 2 12 0 0x6b964370 s28_cfg s28_l_4 s28_n_4 rfl (by decide +kernel)
theorem s28_L:LowN true R5 s28_T 6:=lowSearch s28_B s28_l_5 (by decide +kernel)

def s29_T:=0xafafac80afafac8
def s29_E:=[(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,1,17)]
theorem s29_B:baseOK s29_T R5 s29_E=true:=by decide +kernel
def s29_Z:=[(0x33333333,6,[0,2,3,4],false)]
theorem s29_Z_ok:∀ p∈s29_Z,SliceProp true R5 s29_T p:=zC (mS s29_B s25_B s25_L 0 (by decide +kernel)) (z0)
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s29_t:Tabs:=(s29_C.map (mkCut true s29_Z),[],[[]],[3,6,7,9,11,12,13,14,15,17,19,20,21,22,23,25,27],[0,1,2,4,5,8,10,16,18,24,26,28,29,30,31])
theorem s29_cfg:DC R5 s29_T s29_E s29_t 1 1 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff [8,64,128,512,2048,4096,8192,16384,32768,131072,524288,1048576,2097152,4194304,8388608,33554432,134217728] [1,2,4,16,32,256,1024,65536,262144,16777216,67108864,268435456,536870912,1073741824,2147483648]:=mkD s29_t s29_B s29_Z_ok rfl (by decide +kernel)
def s29_d_6:=rdLv WT 1024 1 [] 0x41190a5
theorem s29_l_6:LV s29_T 6 s29_d_6:=mkL [] s29_d_6 2 2 46 0 0x0 s29_cfg (LevelN_nil true s29_T 5) rfl rfl (by decide +kernel)
theorem s29_L:LowN true R5 s29_T 7:=lowSearch s29_B s29_l_6 (by decide +kernel)

def s30_T:=0xbebebebebebebebe
def s30_E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s30_B:baseOK s30_T R3 s30_E=true:=by decide +kernel
def s30_Z:=[(85,3,[1,2],false)]
theorem s30_Z_ok:∀ p∈s30_Z,SliceProp true R3 s30_T p:=zC (mS s30_B s7_B s7_L 0 (by decide +kernel)) (z0)
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s30_t:Tabs:=(s30_C.map (mkCut true s30_Z),[],[[]],[1,2,3,4,5,7],[0,6])
theorem s30_cfg:DC R3 s30_T s30_E s30_t 1 1 3 6 2 4 0x555 0xfff [2,4,8,16,32,128] [1,64]:=mkD s30_t s30_B s30_Z_ok rfl (by decide +kernel)
def s30_d_3:=rdLv WT 1024 1 [] 0x190a3
theorem s30_l_3:LV s30_T 3 s30_d_3:=mkL [] s30_d_3 2 2 4 0 0x0 s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
theorem s30_L:LowN true R3 s30_T 4:=lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T:=0xacf8acf8acf8acf8
def s31_E:=[(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
theorem s31_B:baseOK s31_T R4 s31_E=true:=by decide +kernel
def s31_Z:=[(0xcccc,4,[0,2,3],false),(0x5555,4,[1,2,3],false),(0x4444,3,[2,3],false),(0xff00,3,[0,1,2],false)]
theorem s31_Z_ok:∀ p∈s31_Z,SliceProp true R4 s31_T p:=zC (mS s31_B s30_B s30_L 2 (by decide +kernel)) (zC (mS s31_B s8_B s8_L 0 (by decide +kernel)) (zC (mS s31_B s7_B s7_L 2 (by decide +kernel)) (zC (mS s31_B s1_B s1_L 8 (by decide +kernel)) (z0))))
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s31_t:Tabs:=(s31_C.map (mkCut true s31_Z),[],[[]],[3,4,5,6,7,10,11,13,15],[0,1,2,8,9,12,14])
theorem s31_cfg:DC R4 s31_T s31_E s31_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff [8,16,32,64,128,1024,2048,8192,32768] [1,2,4,256,512,4096,16384]:=mkD s31_t s31_B s31_Z_ok rfl (by decide +kernel)
def s31_d_3:=rdLv WT 1024 2 [] 0x42439608caa1f4
theorem s31_l_3:LV s31_T 3 s31_d_3:=mkL [] s31_d_3 4 2 0 0 0x0 s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
def s31_x_3:=toC16 s31_d_3
theorem s31_n_3:2=s31_d_3.length:=by decide +kernel
def s31_d_4:=rdLv WT 1024 3 [] 0x2c63b29341708ca28f4
theorem s31_l_4:LV s31_T 4 s31_d_4:=mkL s31_x_3 s31_d_4 4 2 8 0 0x1dc0c s31_cfg s31_l_3 s31_n_3 rfl (by decide +kernel)
def s31_x_4:=toC16 s31_d_4
theorem s31_n_4:3=s31_d_4.length:=by decide +kernel
def s31_d_5:=rdLv WT 1024 1 [] 0x1190a4
theorem s31_l_5:LV s31_T 5 s31_d_5:=mkL s31_x_4 s31_d_5 4 4 28 0 0x38b7038200d0 s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
theorem s31_L:LowN true R4 s31_T 6:=lowSearch s31_B s31_l_5 (by decide +kernel)

def s32_T:=0xbcbcbcbcbcbcbcbc
def s32_E:=[(0,6,7),(1,0,2),(2,0,4)]
theorem s32_B:baseOK s32_T R3 s32_E=true:=by decide +kernel
def s32_Z:=[(85,3,[1,2],false)]
theorem s32_Z_ok:∀ p∈s32_Z,SliceProp true R3 s32_T p:=zC (mS s32_B s7_B s7_L 0 (by decide +kernel)) (z0)
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s32_t:Tabs:=(s32_C.map (mkCut true s32_Z),[],[[]],[2,3,4,5,7],[0,1,6])
theorem s32_cfg:DC R3 s32_T s32_E s32_t 1 1 7 5 3 8 0x1249 0x7fff [4,8,16,32,128] [1,2,64]:=mkD s32_t s32_B s32_Z_ok rfl (by decide +kernel)
def s32_d_3:=rdLv WT 1024 1 [] 0x190a3
theorem s32_l_3:LV s32_T 3 s32_d_3:=mkL [] s32_d_3 2 2 4 0 0x0 s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
theorem s32_L:LowN true R3 s32_T 4:=lowSearch s32_B s32_l_3 (by decide +kernel)

def s33_T:=0x1a1a1a1a1a1a1a1a
def s33_E:=[(0,0,1),(1,4,6),(2,0,4)]
theorem s33_B:baseOK s33_T R3 s33_E=true:=by decide +kernel
def s33_Z:=[(51,3,[0,2],false)]
theorem s33_Z_ok:∀ p∈s33_Z,SliceProp true R3 s33_T p:=zC (mS s33_B s7_B s7_L 0 (by decide +kernel)) (z0)
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s33_t:Tabs:=(s33_C.map (mkCut true s33_Z),[],[[]],[1,3,4],[0,2,5,6,7])
theorem s33_cfg:DC R3 s33_T s33_E s33_t 1 1 31 3 5 32 0x421 0x7fff [2,8,16] [1,4,32,64,128]:=mkD s33_t s33_B s33_Z_ok rfl (by decide +kernel)
def s33_d_3:=rdLv WT 1024 1 [] 0x190a3
theorem s33_l_3:LV s33_T 3 s33_d_3:=mkL [] s33_d_3 2 2 4 0 0x0 s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
theorem s33_L:LowN true R3 s33_T 4:=lowSearch s33_B s33_l_3 (by decide +kernel)

def s34_T:=0x1e1e1e1e1e1e1e1e
def s34_E:=[(0,0,1),(1,0,2),(2,0,4)]
theorem s34_B:baseOK s34_T R3 s34_E=true:=by decide +kernel
def s34_Z:=[(51,3,[0,2],false)]
theorem s34_Z_ok:∀ p∈s34_Z,SliceProp true R3 s34_T p:=zC (mS s34_B s7_B s7_L 0 (by decide +kernel)) (z0)
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s34_t:Tabs:=(s34_C.map (mkCut true s34_Z),[],[[]],[1,2,3,4],[0,5,6,7])
theorem s34_cfg:DC R3 s34_T s34_E s34_t 1 1 15 4 4 16 0x1111 0xffff [2,4,8,16] [1,32,64,128]:=mkD s34_t s34_B s34_Z_ok rfl (by decide +kernel)
def s34_d_3:=rdLv WT 1024 1 [] 0x190a3
theorem s34_l_3:LV s34_T 3 s34_d_3:=mkL [] s34_d_3 2 2 5 0 0x0 s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
theorem s34_L:LowN true R3 s34_T 4:=lowSearch s34_B s34_l_3 (by decide +kernel)

def s35_T:=0x3de03de03de03de
def s35_E:=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s35_B:baseOK s35_T R4 s35_E=true:=by decide +kernel
def s35_Z:=[(0x3333,4,[0,3,2],false),(0xf0f,4,[0,1,3],false),(0xff,4,[1,0,2],false)]
theorem s35_Z_ok:∀ p∈s35_Z,SliceProp true R4 s35_T p:=zC (mS s35_B s34_B s34_L 0 (by decide +kernel)) (zC (mS s35_B s9_B s9_L 0 (by decide +kernel)) (zC (mS s35_B s30_B s30_L 0 (by decide +kernel)) (z0)))
def s35_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s35_t:Tabs:=(s35_C.map (mkCut true s35_Z),[],[[]],[1,2,3,4,6,7,8,9],[0,5,10,11,12,13,14,15])
theorem s35_cfg:DC R4 s35_T s35_E s35_t 3 3 255 8 8 256 0x101010101010101 0xffffffffffffffff [2,4,8,16,64,128,256,512] [1,32,1024,2048,4096,8192,16384,32768]:=mkD s35_t s35_B s35_Z_ok rfl (by decide +kernel)
def s35_d_5:=rdLv WT 1024 1 [] 0x1190a4
theorem s35_l_5:LV s35_T 5 s35_d_5:=mkL [] s35_d_5 4 2 30 0 0x1a005006340 s35_cfg (LevelN_nil true s35_T 4) rfl rfl (by decide +kernel)
theorem s35_L:LowN true R4 s35_T 6:=lowSearch s35_B s35_l_5 (by decide +kernel)

def s36_T:=0x3ec03ec03ec03ec
def s36_E:=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s36_B:baseOK s36_T R4 s36_E=true:=by decide +kernel
def s36_Z:=[(0x3333,4,[0,3,2],false),(0x5555,4,[1,2,3],false),(0x505,3,[1,3],false),(0xaaaa,4,[1,2,3],false)]
theorem s36_Z_ok:∀ p∈s36_Z,SliceProp true R4 s36_T p:=zC (mS s36_B s8_B s8_L 0 (by decide +kernel)) (zC (mS s36_B s33_B s33_L 0 (by decide +kernel)) (zC (mS s36_B s7_B s7_L 0 (by decide +kernel)) (zC (mS s36_B s34_B s34_L 1 (by decide +kernel)) (z0))))
def s36_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s36_t:Tabs:=(s36_C.map (mkCut true s36_Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
theorem s36_cfg:DC R4 s36_T s36_E s36_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff [4,8,32,64,128,256,512] [1,2,16,1024,2048,4096,8192,16384,32768]:=mkD s36_t s36_B s36_Z_ok rfl (by decide +kernel)
def s36_d_5:=rdLv WT 1024 1 [] 0x1190a4
theorem s36_l_5:LV s36_T 5 s36_d_5:=mkL [] s36_d_5 4 2 32 0 0x18015a2c0c340 s36_cfg (LevelN_nil true s36_T 4) rfl rfl (by decide +kernel)
theorem s36_L:LowN true R4 s36_T 6:=lowSearch s36_B s36_l_5 (by decide +kernel)

def s37_T:=0x1bec1bec1bec1bec
def s37_E:=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s37_B:baseOK s37_T R4 s37_E=true:=by decide +kernel
def s37_Z:=[(0x2222,3,[2,3],false),(0x505,3,[1,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,3,[2,1,0],true)]
theorem s37_Z_ok:∀ p∈s37_Z,SliceProp true R4 s37_T p:=zC (mS s37_B s7_B s7_L 1 (by decide +kernel)) (zC (mS s37_B s7_B s7_L 0 (by decide +kernel)) (zC (mS s37_B s34_B s34_L 4 (by decide +kernel)) (zC (mS s37_B s1_B s1_L 8 (by decide +kernel)) (z0))))
def s37_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s37_t:Tabs:=(s37_C.map (mkCut true s37_Z),[],[[]],[2,3,5,6,7,8,9,11,12],[0,1,4,10,13,14,15])
theorem s37_cfg:DC R4 s37_T s37_E s37_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff [4,8,32,64,128,256,512,2048,4096] [1,2,16,1024,8192,16384,32768]:=mkD s37_t s37_B s37_Z_ok rfl (by decide +kernel)
def s37_d_5:=rdLv WT 1024 4 [] 0x2d62f693176e8f090a41f4
theorem s37_l_5:LV s37_T 5 s37_d_5:=mkL [] s37_d_5 4 2 92 0 0x4b0520f4581490f492c000002000808220000d s37_cfg (LevelN_nil true s37_T 4) rfl rfl (by decide +kernel)
def s37_x_5:=toC16 s37_d_5
theorem s37_n_5:4=s37_d_5.length:=by decide +kernel
def s37_d_6:=rdLv WT 1024 1 [] 0x1190a4
theorem s37_l_6:LV s37_T 6 s37_d_6:=mkL s37_x_5 s37_d_6 4 4 26 0 0x4865ceba0c491c721d s37_cfg s37_l_5 s37_n_5 rfl (by decide +kernel)
theorem s37_L:LowN true R4 s37_T 7:=lowSearch s37_B s37_l_6 (by decide +kernel)

def s38_T:=0x1bb81bb81bb81bb8
def s38_E:=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s38_B:baseOK s38_T R4 s38_E=true:=by decide +kernel
def s38_Z:=[(0x2222,3,[2,3],false),(0xff00,3,[2,1,0],true),(0xf0f,3,[0,3,1],false),(0xff,3,[0,2,1],false),(0xf0f0,3,[3,1,0],true)]
theorem s38_Z_ok:∀ p∈s38_Z,SliceProp true R4 s38_T p:=zC (mS s38_B s7_B s7_L 1 (by decide +kernel)) (zC (mS s38_B s1_B s1_L 8 (by decide +kernel)) (zC (mS s38_B s1_B s1_L 0 (by decide +kernel)) (zC (mS s38_B s1_B s1_L 0 (by decide +kernel)) (zC (mS s38_B s1_B s1_L 4 (by decide +kernel)) (z0)))))
def s38_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s38_t:Tabs:=(s38_C.map (mkCut true s38_Z),[],[[]],[3,4,5,7,8,9,11,12],[0,1,2,6,10,13,14,15])
theorem s38_cfg:DC R4 s38_T s38_E s38_t 5 5 255 8 8 256 0x101010101010101 0xffffffffffffffff [8,16,32,128,256,512,2048,4096] [1,2,4,64,1024,8192,16384,32768]:=mkD s38_t s38_B s38_Z_ok rfl (by decide +kernel)
def s38_d_3:=rdLv WT 1024 6 [] 0x46a273229353a39908d44668e429d0d011fdcfcb04673b7374
theorem s38_l_3:LV s38_T 3 s38_d_3:=mkL [] s38_d_3 8 2 0 0 0x0 s38_cfg (LevelN_nil true s38_T 2) rfl rfl (by decide +kernel)
def s38_x_3:=toC16 s38_d_3
theorem s38_n_3:6=s38_d_3.length:=by decide +kernel
def s38_d_4:=rdLv WT 1024 21 [] 0x1c6c7c8463ba2f1f5158f9d1c7c231ef99b8a4c86e963e13a19705aec4b6929351b19cfcb0c662c65348b29351d09cdcb02c7c273903366a647f2a6ed89ce420f9c88ce76a4
theorem s38_l_4:LV s38_T 4 s38_d_4:=mkL s38_x_3 s38_d_4 8 8 24 0 0x17d5c97d0be1977240fe90be4b867 s38_cfg s38_l_3 s38_n_3 rfl (by decide +kernel)
def s38_x_4:=toC16 s38_d_4
theorem s38_n_4:21=s38_d_4.length:=by decide +kernel
def s38_d_5:=rdLv WT 1024 12 [] 0x58c7d617b8765263e16b17b48f98cc6e9163ee0f866c7dba3e1190a41f5
theorem s38_l_5:LV s38_T 5 s38_d_5:=mkL s38_x_4 s38_d_5 8 32 266 0 0x6863e9bdf2c1b497394b243be60f920c92e72845827c86e251f54fa6d7c9f4961e8b1be33e19c7272c7414930da054c433924047d02e44314b6908614b4b4dc40c0474c0b905a50c9e8216e1d0292618392d5ae982865a58085c41852da4072443 s38_cfg s38_l_4 s38_n_4 rfl (by decide +kernel)
def s38_x_5:=toC16 s38_d_5
theorem s38_n_5:12=s38_d_5.length:=by decide +kernel
def s38_d_6:=rdLv WT 1024 1 [] 0x1190a4
theorem s38_l_6:LV s38_T 6 s38_d_6:=mkL s38_x_5 s38_d_6 8 16 24 0 0x7777739ce39ce70 s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
theorem s38_L:LowN true R4 s38_T 7:=lowSearch s38_B s38_l_6 (by decide +kernel)

def s39_T:=0x3cfded003cfded0
def s39_E:=[(0,4,5),(1,5,7),(2,0,4),(3,1,9),(4,0,16)]
theorem s39_B:baseOK s39_T R5 s39_E=true:=by decide +kernel
def s39_Z:=[(0x88888888,4,[2,3,4],false),(0x330033,4,[4,0,2],false),(0xffff,6,[1,3,2,0],false),(0xf0f0f0f,6,[0,4,3,1],false),(0x8080808,3,[3,4],false),(0x55555555,7,[1,2,3,4],false),(0xf0f0f0f0,4,[4,3,0,1],true),(0xff00ff00,6,[0,1,2,4],false),(0x550055,4,[1,2,4],false),(0x33003300,4,[0,4,2],false),(0xf000f00,4,[0,1,4],false),(0x3333,4,[3,2,0],false),(0xaaaaaaaa,7,[1,2,3,4],false),(0x44444444,4,[2,3,4],false),(0x33333333,6,[3,4,0,2],false),(0x5050505,4,[4,1,3],false),(0xff00,4,[1,0,2],false)]
theorem s39_Z_ok:∀ p∈s39_Z,SliceProp true R5 s39_T p:=zC (mS s39_B s9_B s9_L 3 (by decide +kernel)) (zC (mS s39_B s33_B s33_L 0 (by decide +kernel)) (zC (mS s39_B s31_B s31_L 0 (by decide +kernel)) (zC (mS s39_B s23_B s23_L 0 (by decide +kernel)) (zC (mS s39_B s7_B s7_L 3 (by decide +kernel)) (zC (mS s39_B s37_B s37_L 0 (by decide +kernel)) (zC (mS s39_B s19_B s19_L 4 (by decide +kernel)) (zC (mS s39_B s35_B s35_L 8 (by decide +kernel)) (zC (mS s39_B s32_B s32_L 0 (by decide +kernel)) (zC (mS s39_B s34_B s34_L 8 (by decide +kernel)) (zC (mS s39_B s9_B s9_L 8 (by decide +kernel)) (zC (mS s39_B s8_B s8_L 0 (by decide +kernel)) (zC (mS s39_B s38_B s38_L 1 (by decide +kernel)) (zC (mS s39_B s9_B s9_L 2 (by decide +kernel)) (zC (mS s39_B s36_B s36_L 0 (by decide +kernel)) (zC (mS s39_B s21_B s21_L 0 (by decide +kernel)) (zC (mS s39_B s30_B s30_L 8 (by decide +kernel)) (z0)))))))))))))))))
def s39_C:=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(5,[(1,1,3)]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(12,[(3,1,2)]),(12,[(1,1,3)])]
def s39_t:Tabs:=(s39_C.map (mkCut true s39_Z),[],[[]],[4,6,7,9,10,11,12,14,15,16,17,18,19,22,23,24,25],[0,1,2,3,5,8,13,20,21,26,27,28,29,30,31])
theorem s39_cfg:DC R5 s39_T s39_E s39_t 20 20 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff [16,64,128,512,1024,2048,4096,16384,32768,65536,131072,262144,524288,4194304,8388608,16777216,33554432] [1,2,4,8,32,256,8192,1048576,2097152,67108864,134217728,268435456,536870912,1073741824,2147483648]:=mkD s39_t s39_B s39_Z_ok rfl (by decide +kernel)
def s39_d_6:=rdLv WT 1024 3 [] 0x386aee5f1a8cc9b1c320922d0a6
theorem s39_l_6:LV s39_T 6 s39_d_6:=mkL [] s39_d_6 32 2 52 0 0x35a309e0a5592d2014583e30da08623d2c4f13 s39_cfg (LevelN_nil true s39_T 5) rfl rfl (by decide +kernel)
def s39_x_6:=toC16 s39_d_6
theorem s39_n_6:3=s39_d_6.length:=by decide +kernel
def s39_d_7:=rdLv WT 1024 6 [] 0x308be3863f0b18be923f0b58ee41245990a6
theorem s39_l_7:LV s39_T 7 s39_d_7:=mkL s39_x_6 s39_d_7 32 4 480 0 0x108040001a0300cc5e021812c4ef000b615080bf4d71eb800c00b13d2b189e0322f4c9e5817c26d958ccf01800ed2f2758101600006b343d367820b010c42f082c005b090d3581d503200027a020c0016c26f020c00014084c008046966000021940f1a026000a241fa38430d61d50e2f4079668000a2c23c000000 s39_cfg s39_l_6 s39_n_6 rfl (by decide +kernel)
def s39_x_7:=toC16 s39_d_7
theorem s39_n_7:6=s39_d_7.length:=by decide +kernel
def s39_d_8:=rdLv WT 1024 1 [] 0x41190a5
theorem s39_l_8:LV s39_T 8 s39_d_8:=mkL s39_x_7 s39_d_8 32 8 44 0 0x3d60ce5d59655ee1bab255ee588800237b6af s39_cfg s39_l_7 s39_n_7 rfl (by decide +kernel)
theorem s39_L:LowN true R5 s39_T 9:=lowSearch s39_B s39_l_8 (by decide +kernel)

def s40_T:=0xeaeceaeceaeceaec
def s40_E:=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s40_B:baseOK s40_T R4 s40_E=true:=by decide +kernel
def s40_Z:=[(0xf0f,3,[0,1,3],false)]
theorem s40_Z_ok:∀ p∈s40_Z,SliceProp true R4 s40_T p:=zC (mS s40_B s1_B s1_L 0 (by decide +kernel)) (z0)
def s40_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s40_t:Tabs:=(s40_C.map (mkCut true s40_Z),[],[[]],[2,3,5,6,7,9,11,13,14,15],[0,1,4,8,10,12])
theorem s40_cfg:DC R4 s40_T s40_E s40_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff [4,8,32,64,128,512,2048,8192,16384,32768] [1,2,16,256,1024,4096]:=mkD s40_t s40_B s40_Z_ok rfl (by decide +kernel)
def s40_d_4:=rdLv WT 1024 1 [] 0x1190a4
theorem s40_l_4:LV s40_T 4 s40_d_4:=mkL [] s40_d_4 2 2 2 0 0x0 s40_cfg (LevelN_nil true s40_T 3) rfl rfl (by decide +kernel)
theorem s40_L:LowN true R4 s40_T 5:=lowSearch s40_B s40_l_4 (by decide +kernel)

def s41_T:=0x6868686868686868
def s41_E:=[(0,2,3),(1,1,3),(2,1,5)]
theorem s41_B:baseOK s41_T R3 s41_E=true:=by decide +kernel
def s41_Z:=[(0xcc,3,[0,2],false),(0xaa,3,[1,2],false),(0xf0,3,[0,1],false)]
theorem s41_Z_ok:∀ p∈s41_Z,SliceProp true R3 s41_T p:=zC (mS s41_B s7_B s7_L 2 (by decide +kernel)) (zC (mS s41_B s7_B s7_L 1 (by decide +kernel)) (zC (mS s41_B s7_B s7_L 4 (by decide +kernel)) (z0)))
def s41_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s41_t:Tabs:=(s41_C.map (mkCut true s41_Z),[],[[]],[3,5,6],[0,1,2,4,7])
theorem s41_cfg:DC R3 s41_T s41_E s41_t 3 3 31 3 5 32 0x421 0x7fff [8,32,64] [1,2,4,16,128]:=mkD s41_t s41_B s41_Z_ok rfl (by decide +kernel)
def s41_d_2:=rdLv WT 1024 1 [] 0x3e341f57b3
theorem s41_l_2:LV s41_T 2 s41_d_2:=mkL [] s41_d_2 4 2 3 0 0x1a s41_cfg (LevelN_nil true s41_T 1) rfl rfl (by decide +kernel)
def s41_x_2:=toC16 s41_d_2
theorem s41_n_2:1=s41_d_2.length:=by decide +kernel
def s41_d_3:=rdLv WT 1024 7 [] 0xd486547c683e4c8a3f2a3e3514a0fabd9651d8f190aa374
theorem s41_l_3:LV s41_T 3 s41_d_3:=mkL s41_x_2 s41_d_3 4 2 12 0 0x7ca80f90f5c86 s41_cfg s41_l_2 s41_n_2 rfl (by decide +kernel)
def s41_x_3:=toC16 s41_d_3
theorem s41_n_3:7=s41_d_3.length:=by decide +kernel
def s41_d_4:=rdLv WT 1024 3 [] 0x1f18f20f8f190a57b4
theorem s41_l_4:LV s41_T 4 s41_d_4:=mkL s41_x_3 s41_d_4 4 8 51 0 0x481030bea37ce4af9721809f6b88df065cfa15c1bb4 s41_cfg s41_l_3 s41_n_3 rfl (by decide +kernel)
def s41_x_4:=toC16 s41_d_4
theorem s41_n_4:3=s41_d_4.length:=by decide +kernel
def s41_d_5:=rdLv WT 1024 1 [] 0x190a3
theorem s41_l_5:LV s41_T 5 s41_d_5:=mkL s41_x_4 s41_d_5 4 4 12 0 0x4357219f47 s41_cfg s41_l_4 s41_n_4 rfl (by decide +kernel)
theorem s41_L:LowN true R3 s41_T 6:=lowSearch s41_B s41_l_5 (by decide +kernel)

def s42_T:=0x3cea3cea3cea3cea
def s42_E:=[(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
theorem s42_B:baseOK s42_T R4 s42_E=true:=by decide +kernel
def s42_Z:=[(0x5555,6,[1,2,3],false)]
theorem s42_Z_ok:∀ p∈s42_Z,SliceProp true R4 s42_T p:=zC (mS s42_B s41_B s41_L 0 (by decide +kernel)) (z0)
def s42_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s42_t:Tabs:=(s42_C.map (mkCut true s42_Z),[],[[]],[1,3,5,6,7,10,11,12,13],[0,2,4,8,9,14,15])
theorem s42_cfg:DC R4 s42_T s42_E s42_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff [2,8,32,64,128,1024,2048,4096,8192] [1,4,16,256,512,16384,32768]:=mkD s42_t s42_B s42_Z_ok rfl (by decide +kernel)
def s42_d_6:=rdLv WT 1024 1 [] 0x1190a4
theorem s42_l_6:LV s42_T 6 s42_d_6:=mkL [] s42_d_6 2 2 26 0 0x0 s42_cfg (LevelN_nil true s42_T 5) rfl rfl (by decide +kernel)
theorem s42_L:LowN true R4 s42_T 7:=lowSearch s42_B s42_l_6 (by decide +kernel)

def s43_T:=0x3cc83cc83cc83cc8
def s43_E:=[(0,2,3),(1,1,3),(2,2,6),(3,2,10)]
theorem s43_B:baseOK s43_T R4 s43_E=true:=by decide +kernel
def s43_Z:=[(0x5555,6,[1,2,3],false)]
theorem s43_Z_ok:∀ p∈s43_Z,SliceProp true R4 s43_T p:=zC (mS s43_B s41_B s41_L 0 (by decide +kernel)) (z0)
def s43_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s43_t:Tabs:=(s43_C.map (mkCut true s43_Z),[],[[]],[3,6,7,10,11,12,13],[0,1,2,4,5,8,9,14,15])
theorem s43_cfg:DC R4 s43_T s43_E s43_t 1 1 511 7 9 512 0x40201008040201 0x7fffffffffffffff [8,64,128,1024,2048,4096,8192] [1,2,4,16,32,256,512,16384,32768]:=mkD s43_t s43_B s43_Z_ok rfl (by decide +kernel)
def s43_d_6:=rdLv WT 1024 1 [] 0x1190a4
theorem s43_l_6:LV s43_T 6 s43_d_6:=mkL [] s43_d_6 2 2 30 0 0x0 s43_cfg (LevelN_nil true s43_T 5) rfl rfl (by decide +kernel)
theorem s43_L:LowN true R4 s43_T 7:=lowSearch s43_B s43_l_6 (by decide +kernel)

def s44_T:=0x8382838283828382
def s44_E:=[(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
theorem s44_B:baseOK s44_T R4 s44_E=true:=by decide +kernel
def s44_Z:=[(0xaa,3,[1,2],true),(0xff00,4,[1,2,0],true)]
theorem s44_Z_ok:∀ p∈s44_Z,SliceProp true R4 s44_T p:=zC (mS s44_B s7_B s7_L 1 (by decide +kernel)) (zC (mS s44_B s22_B s22_L 8 (by decide +kernel)) (z0))
def s44_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s44_t:Tabs:=(s44_C.map (mkCut true s44_Z),[],[[]],[1,7,8,9,15],[0,2,3,4,5,6,10,11,12,13,14])
theorem s44_cfg:DC R4 s44_T s44_E s44_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff [2,128,256,512,32768] [1,4,8,16,32,64,1024,2048,4096,8192,16384]:=mkD s44_t s44_B s44_Z_ok rfl (by decide +kernel)
def s44_d_3:=rdLv WT 1024 3 [] 0xa4b1e32291ce049167c6a4
theorem s44_l_3:LV s44_T 3 s44_d_3:=mkL [] s44_d_3 2 2 0 0 0x0 s44_cfg (LevelN_nil true s44_T 2) rfl rfl (by decide +kernel)
def s44_x_3:=toC16 s44_d_3
theorem s44_n_3:3=s44_d_3.length:=by decide +kernel
def s44_d_4:=rdLv WT 1024 4 [] 0x3198f8a3c6e9163d11907c6a5
theorem s44_l_4:LV s44_T 4 s44_d_4:=mkL s44_x_3 s44_d_4 2 4 14 0 0x9712e240fb9d s44_cfg s44_l_3 s44_n_3 rfl (by decide +kernel)
def s44_x_4:=toC16 s44_d_4
theorem s44_n_4:4=s44_d_4.length:=by decide +kernel
def s44_d_5:=rdLv WT 1024 1 [] 0x1190a4
theorem s44_l_5:LV s44_T 5 s44_d_5:=mkL s44_x_4 s44_d_5 2 4 30 0 0x1084d1dddc000 s44_cfg s44_l_4 s44_n_4 rfl (by decide +kernel)
theorem s44_L:LowN true R4 s44_T 6:=lowSearch s44_B s44_l_5 (by decide +kernel)

def s45_T:=0xff0fae20ff0fae2
def s45_E:=[(0,0,1),(1,1,3),(2,2,6),(3,3,11),(4,1,17)]
theorem s45_B:baseOK s45_T R5 s45_E=true:=by decide +kernel
def s45_Z:=[(0x88880000,3,[2,3],false),(0xcc00cc00,4,[0,2,4],false),(0xff,3,[2,0,1],false),(0x50505050,4,[1,3,4],false),(0x11111111,6,[2,3,4],false),(0xffff,5,[2,0,3,1],false),(0x44004400,3,[2,4],false),(0x30303030,4,[0,3,4],false),(0x22220000,3,[2,3],false),(0xcccccccc,6,[0,2,3,4],false),(0x55555555,7,[1,2,3,4],false),(0x33333333,7,[0,2,3,4],false),(0xaaaaaaaa,6,[4,2,3,1],true),(0x11001100,3,[2,4],false),(0xf0f0f0f,4,[3,0,4,1],false),(0x3030303,3,[3,0,4],false)]
theorem s45_Z_ok:∀ p∈s45_Z,SliceProp true R5 s45_T p:=zC (mS s45_B s7_B s7_L 19 (by decide +kernel)) (zC (mS s45_B s9_B s9_L 10 (by decide +kernel)) (zC (mS s45_B s1_B s1_L 0 (by decide +kernel)) (zC (mS s45_B s9_B s9_L 4 (by decide +kernel)) (zC (mS s45_B s41_B s41_L 0 (by decide +kernel)) (zC (mS s45_B s40_B s40_L 0 (by decide +kernel)) (zC (mS s45_B s7_B s7_L 10 (by decide +kernel)) (zC (mS s45_B s9_B s9_L 4 (by decide +kernel)) (zC (mS s45_B s7_B s7_L 17 (by decide +kernel)) (zC (mS s45_B s23_B s23_L 2 (by decide +kernel)) (zC (mS s45_B s43_B s43_L 0 (by decide +kernel)) (zC (mS s45_B s42_B s42_L 0 (by decide +kernel)) (zC (mS s45_B s44_B s44_L 1 (by decide +kernel)) (zC (mS s45_B s7_B s7_L 8 (by decide +kernel)) (zC (mS s45_B s5_B s5_L 0 (by decide +kernel)) (zC (mS s45_B s1_B s1_L 0 (by decide +kernel)) (z0))))))))))))))))
def s45_C:=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[(0,1,2)]),(11,[(0,1,2)]),(12,[]),(13,[]),(14,[]),(11,[(0,2,3)]),(12,[(1,1,2)]),(11,[(0,1,3)]),(12,[(2,1,2)]),(12,[(0,1,2)]),(15,[]),(12,[(3,1,2)])]
def s45_t:Tabs:=(s45_C.map (mkCut true s45_Z),[],[[]],[1,5,6,7,9,11,12,13,14,15,20,21,22,23,24,25,26,27],[0,2,3,4,8,10,16,17,18,19,28,29,30,31])
theorem s45_cfg:DC R5 s45_T s45_E s45_t 22 22 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff [2,32,64,128,512,2048,4096,8192,16384,32768,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728] [1,4,8,16,256,1024,65536,131072,262144,524288,268435456,536870912,1073741824,2147483648]:=mkD s45_t s45_B s45_Z_ok rfl (by decide +kernel)
def s45_d_4:=rdLv WT 1024 1 [] 0x10549ee9e65
theorem s45_l_4:LV s45_T 4 s45_d_4:=mkL [] s45_d_4 32 2 0 0 0x0 s45_cfg (LevelN_nil true s45_T 3) rfl rfl (by decide +kernel)
def s45_x_4:=toC16 s45_d_4
theorem s45_n_4:1=s45_d_4.length:=by decide +kernel
def s45_d_5:=rdLv WT 1024 8 [] 0x4e9e5a29331f2b52f8dcd3e25da5b1f2a95cb88a53270ff904631f5
theorem s45_l_5:LV s45_T 5 s45_d_5:=mkL s45_x_4 s45_d_5 32 2 80 0 0x129a071b974090d412680000008082a487190c0 s45_cfg s45_l_4 s45_n_4 rfl (by decide +kernel)
def s45_x_5:=toC16 s45_d_5
theorem s45_n_5:8=s45_d_5.length:=by decide +kernel
def s45_d_6:=rdLv WT 1024 27 [] 0x3998f74e63dd378fde23dd358ef4ce3babb8fc862f2d5d2d45b531949a0f8431f27308ee0370b18fa925265e3971ae03f3a98fa9063f0b18fad2526a37058c7eb0eee1f4a4d04f491d8ff91a4465
theorem s45_l_6:LV s45_T 6 s45_d_6:=mkL s45_x_5 s45_d_6 32 8 968 0 0x5a4a1821034d924b11145a1866000110410b42a618052c8500c69e37cd912ad03254c948880c5e8806a434c95030581447865bd00c2a6180000a017a5ac30a9860102c2851e000196a9322832ca0268034c9d031192a024062c4601a90f325432a1a250c02f81df0011b45320000000340014c40200500b64a01a36180d0d823240105f48a0036a6524b80243e91401d03521a64a87a0145a180000840010541b9a80f4f5860a9900488882e484018a648022045c90803054c8502340062f206d4ca222680eb21d03521a64a9225803b794b6c32ca030932282d0f0cb0de470f2c6d86458c8b064a988679650d1821966f023172f0196f2f22803171806a434c921800e0010800a3628c300000093000528c3 s45_cfg s45_l_5 s45_n_5 rfl (by decide +kernel)
def s45_x_6:=toC16 s45_d_6
theorem s45_n_6:27=s45_d_6.length:=by decide +kernel
def s45_d_7:=rdLv WT 1024 15 [] 0x1647e6117c5ec7780fcea63f53b8be3863da418fc2c63f586f70f6526827a48dda544e1ff208c85
theorem s45_l_7:LV s45_T 7 s45_d_7:=mkL s45_x_6 s45_d_7 32 32 1137 0 0x2868943044001a1b004615b0384b0a6697b0d4cb6893c8274028b43053e0cc0000000b6384b0a607b00008407496070234530f60101000000010108688945a18e4b0087db05798fb4a4a67b2a6c325730d8748654c9649ed94b0c9318203500161b0adafa86086c005856c70e858a4c58f6a0a616527810241492d1e033000000038742d800001d03811010160008ac00000000a0311428f2459c90f4d86a06c3bca9f2159494cf6480d84902ca9b62c9ed88b0a030590015f1596fb4035f00016c2a1078b3498b6f6a0008d24b47e9601bc0000e7e32102c16c2a020f0012c240a85b00805808ac0000403df000016340651e431097ad9254b61859a0cf818f8005eafb76a6187be000078b27b81e46d2c99cecd72b91d92b6ed700a7c0099dd8e95c9eb95c76ed7057c0002604f25209e4adbbbb80703813 s45_cfg s45_l_6 s45_n_6 rfl (by decide +kernel)
def s45_x_7:=toC16 s45_d_7
theorem s45_n_7:15=s45_d_7.length:=by decide +kernel
def s45_d_8:=rdLv WT 1024 1 [] 0x41190a5
theorem s45_l_8:LV s45_T 8 s45_d_8:=mkL s45_x_7 s45_d_8 32 16 46 0 0x7777777777770e0700380013 s45_cfg s45_l_7 s45_n_7 rfl (by decide +kernel)
theorem s45_L:LowN true R5 s45_T 9:=lowSearch s45_B s45_l_8 (by decide +kernel)

def stop_T:=0xf0fff0ffe4ccc4
def stop_E:=[(0,2,3),(1,0,2),(2,3,7),(3,3,11),(4,5,21),(5,2,34)]
theorem stop_B:baseOK stop_T R6 stop_E=true:=by decide +kernel
def stop_Z:=[(0x100010001000100,3,[4,5],false),(0xff00ff,4,[2,1,4,0],false),(0xff0000,3,[2,1,0],false),(0x8888888800000000,3,[2,3,4],false),(0x1111000011110000,4,[2,3,5],false),(0x200020002000200,3,[4,5],false),(0x5050000050500000,4,[1,3,5],false),(0xa000a000a000a00,4,[1,4,5],false),(0x5500000055,3,[2,1,5],false),(0x2222222222222222,6,[2,3,4,5],false),(0x1111111111111111,6,[2,3,5,4],false),(0x3030000030300000,4,[0,3,5],false),(0xffffffff,6,[1,4,3,2,0],false),(0xff00ff00ff00ff,6,[2,1,4,5,0],false),(0x8888000088880000,3,[2,3,5],false),(0x1010000010100000,3,[3,5],false),(0x505050505050505,6,[3,1,4,5],false),(0x5000500050005000,4,[1,4,5],false),(0x3030303030303030,6,[0,5,4,3],false),(0xcccccccccccccccc,6,[5,4,3,0,2],true),(0x4444444400000000,3,[2,3,4],false),(0x2020202020202020,4,[4,5,3],false),(0xffff0000ffff0000,7,[2,1,0,3,5],false),(0x50500000505,3,[3,1,5],false),(0x1000100010001000,3,[4,5],false),(0xf0f0f0f,4,[3,1,4,0],false),(0x2000200020002000,3,[4,5],false),(0xc0c0c0c0c0c0c0c,4,[5,4,0,3],true),(0x55000000550000,3,[2,1,5],false),(0xf0f0f0f0f0f0f0f,8,[3,1,0,4,5],false),(0x3333333333333333,8,[2,0,3,5,4],false),(0xaaaaaaaaaaaaaaaa,7,[2,1,3,4,5],false),(0x2222222200000000,3,[2,3,4],false),(0x2222000022220000,3,[2,3,5],false),(0xf0f00f0ff0f00f0f,9,[1,0,2,3,5],false),(0x3c3c3c3c3c3c3c3c,9,[0,3,1,4,5],false)]
theorem stop_Z_ok:∀ p∈stop_Z,SliceProp true R6 stop_T p:=zC (mS stop_B s7_B s7_L 8 (by decide +kernel)) (zC (mS stop_B s2_B s2_L 0 (by decide +kernel)) (zC (mS stop_B s1_B s1_L 16 (by decide +kernel)) (zC (mS stop_B s11_B s11_L 35 (by decide +kernel)) (zC (mS stop_B s8_B s8_L 16 (by decide +kernel)) (zC (mS stop_B s7_B s7_L 9 (by decide +kernel)) (zC (mS stop_B s9_B s9_L 20 (by decide +kernel)) (zC (mS stop_B s9_B s9_L 9 (by decide +kernel)) (zC (mS stop_B s1_B s1_L 0 (by decide +kernel)) (zC (mS stop_B s25_B s25_L 1 (by decide +kernel)) (zC (mS stop_B s24_B s24_L 0 (by decide +kernel)) (zC (mS stop_B s9_B s9_L 20 (by decide +kernel)) (zC (mS stop_B s4_B s4_L 0 (by decide +kernel)) (zC (mS stop_B s16_B s16_L 0 (by decide +kernel)) (zC (mS stop_B s11_B s11_L 19 (by decide +kernel)) (zC (mS stop_B s7_B s7_L 20 (by decide +kernel)) (zC (mS stop_B s18_B s18_L 0 (by decide +kernel)) (zC (mS stop_B s9_B s9_L 12 (by decide +kernel)) (zC (mS stop_B s23_B s23_L 4 (by decide +kernel)) (zC (mS stop_B s28_B s28_L 2 (by decide +kernel)) (zC (mS stop_B s11_B s11_L 34 (by decide +kernel)) (zC (mS stop_B s22_B s22_L 5 (by decide +kernel)) (zC (mS stop_B s15_B s15_L 16 (by decide +kernel)) (zC (mS stop_B s1_B s1_L 0 (by decide +kernel)) (zC (mS stop_B s7_B s7_L 12 (by decide +kernel)) (zC (mS stop_B s0_B s0_L 0 (by decide +kernel)) (zC (mS stop_B s7_B s7_L 13 (by decide +kernel)) (zC (mS stop_B s19_B s19_L 2 (by decide +kernel)) (zC (mS stop_B s1_B s1_L 16 (by decide +kernel)) (zC (mS stop_B s20_B s20_L 0 (by decide +kernel)) (zC (mS stop_B s26_B s26_L 0 (by decide +kernel)) (zC (mS stop_B s29_B s29_L 1 (by decide +kernel)) (zC (mS stop_B s11_B s11_L 33 (by decide +kernel)) (zC (mS stop_B s11_B s11_L 17 (by decide +kernel)) (zC (mM stop_B s45_B s45_L [0,2,1,3,20,22,21,23,8,10,9,11,28,30,29,31,32,34,33,35,52,54,53,55,40,42,41,43,60,62,61,63,0,2,1,3,20,22,21,23,8,10,9,11,28,30,29,31,32,34,33,35,52,54,53,55,40,42,41,43,60,62,61,63] (by decide +kernel)) (zC (mM stop_B s39_B s39_L [4,5,12,13,2,3,10,11,20,21,28,29,18,19,26,27,36,37,44,45,34,35,42,43,52,53,60,61,50,51,58,59,4,5,12,13,2,3,10,11,20,21,28,29,18,19,26,27,36,37,44,45,34,35,42,43,52,53,60,61,50,51,58,59] (by decide +kernel)) (z0))))))))))))))))))))))))))))))))))))
def stop_C:=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[(1,1,3)]),(17,[]),(16,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(22,[(1,1,4)]),(27,[]),(28,[]),(22,[(1,2,4)]),(22,[(1,2,3)]),(29,[(1,1,4)]),(19,[(0,1,2)]),(30,[(0,2,4)]),(22,[(2,0,3)]),(19,[(1,2,4)]),(12,[(3,0,1)]),(30,[(0,3,4)]),(31,[(0,3,4)]),(30,[]),(30,[(3,3,4)]),(9,[(0,2,3)]),(30,[(2,2,3)]),(29,[]),(29,[(1,1,4),(1,2,4)]),(19,[(0,1,2),(1,2,4)]),(32,[]),(29,[(0,3,4)]),(30,[(0,2,3)]),(29,[(1,0,2),(1,1,4)]),(29,[(1,2,4)]),(29,[(2,3,4)]),(30,[(2,0,2)]),(29,[(1,0,2)]),(29,[(0,0,3)]),(29,[(0,3,4),(1,1,5)]),(29,[(2,0,4)]),(29,[(0,0,3),(1,1,4)]),(29,[(1,0,2),(3,4,5)]),(12,[(3,3,4)]),(22,[(1,1,3)]),(30,[(0,2,4),(2,3,5)]),(30,[(0,3,4),(2,2,5)]),(29,[(1,3,4)]),(29,[(1,1,4),(0,3,5)]),(29,[(3,1,4)]),(29,[(0,0,4)]),(29,[(1,1,4),(0,0,5)]),(29,[(3,1,3)]),(29,[(0,0,3),(1,1,5)]),(29,[(0,0,3),(1,4,5)]),(29,[(0,0,3),(1,1,4),(3,5,6)]),(30,[(2,0,2),(0,3,4)]),(33,[]),(29,[(0,3,4),(2,0,5)]),(29,[(2,0,4),(1,1,4)]),(29,[(3,3,4)]),(29,[(2,0,3),(1,1,4)]),(29,[(1,1,3)]),(34,[(2,2,4)]),(30,[(0,2,4),(3,3,4)]),(29,[(2,0,3)]),(16,[(1,2,3)]),(29,[(2,1,4)]),(29,[(1,1,4),(1,2,4),(2,3,4)]),(29,[(1,2,4),(2,3,4)]),(29,[(3,3,4),(1,1,5)]),(29,[(0,0,3),(1,1,5),(3,4,6)]),(29,[(0,0,4),(1,1,5)]),(30,[(2,0,2),(3,3,4)]),(30,[(0,2,3),(2,4,5)]),(30,[(3,3,4),(2,2,5)]),(29,[(1,1,4),(2,3,4)]),(29,[(1,2,4),(1,3,4)]),(30,[(2,2,3),(2,4,5)]),(29,[(1,0,2),(0,3,4)]),(34,[(1,0,4)]),(34,[(0,2,3)]),(35,[(2,0,1),(1,2,4)]),(35,[(2,0,1),(1,2,4),(1,4,5)]),(35,[(1,2,4)]),(29,[(1,0,2),(1,1,4),(3,4,5)]),(16,[(3,2,3)]),(34,[(1,0,4),(0,2,5)]),(29,[(1,1,4),(1,3,4)]),(35,[(1,0,1),(1,2,4)]),(34,[]),(34,[(1,1,4)]),(35,[(2,0,4),(1,2,4)]),(29,[(1,1,4),(3,3,5)]),(34,[(1,0,4),(2,2,5)]),(35,[(2,0,1),(1,4,5)]),(34,[(1,0,4),(0,2,3)]),(30,[(2,0,2),(0,3,4),(2,2,6)]),(29,[(1,0,2),(0,3,4),(2,5,6)]),(35,[(1,0,4),(1,2,4)]),(29,[(2,0,3),(1,4,5)]),(34,[(0,2,3),(1,0,5)]),(30,[(0,2,3),(0,4,5)]),(34,[(2,1,3),(1,0,4),(1,4,5)]),(34,[(1,1,3)]),(34,[(0,2,4)]),(29,[(1,0,2),(3,3,4)]),(29,[(1,0,2),(1,3,4)]),(29,[(3,1,3),(1,4,5)]),(34,[(1,0,4),(1,1,3)]),(29,[(2,0,3),(2,3,4)]),(29,[(1,0,2),(0,3,4),(1,1,6)]),(35,[(2,3,4)]),(29,[(2,1,4),(1,3,4)]),(16,[(3,2,3),(1,1,4)]),(29,[(0,0,3),(2,4,5)]),(34,[(1,0,4),(0,2,4)]),(34,[(1,0,4),(1,1,4)]),(34,[(2,1,3),(1,4,5)]),(35,[(1,0,1),(3,4,5)]),(30,[(0,2,4),(2,3,5),(3,3,4)]),(29,[(0,0,3),(2,4,5),(1,1,6)]),(29,[(0,0,3),(1,1,4),(0,0,6)]),(29,[(0,0,3),(1,1,4),(1,5,6)]),(34,[(3,2,3)]),(29,[(2,1,4),(2,3,4)]),(29,[(1,1,3),(0,3,4)]),(29,[(2,3,4),(2,0,5)]),(29,[(1,1,3),(3,4,5)]),(29,[(3,3,4),(2,0,5)]),(29,[(1,0,2),(2,3,4)]),(34,[(1,1,3),(3,2,3)]),(29,[(0,0,3),(1,3,4)]),(34,[(1,1,4),(3,2,3)]),(34,[(1,0,4),(3,2,3)]),(34,[(1,0,4),(1,1,4),(0,2,4)]),(29,[(1,0,2),(1,1,4),(0,5,6)]),(34,[(0,2,3),(1,0,4),(3,5,6)]),(29,[(2,0,3),(1,1,4),(1,4,5)]),(35,[]),(34,[(2,1,4)]),(35,[(0,1,3)]),(35,[(2,0,4)]),(35,[(2,1,4)]),(35,[(0,3,4)]),(35,[(1,0,1)]),(35,[(1,0,4)]),(35,[(2,0,1)]),(34,[(2,1,3)]),(35,[(0,1,4),(1,2,4)]),(34,[(0,2,3),(2,4,5)]),(34,[(1,1,3),(3,4,5)]),(35,[(1,2,4),(0,3,4)]),(34,[(0,2,3),(1,4,5)]),(35,[(0,1,3),(1,2,4)]),(34,[(1,0,4),(2,1,3)]),(34,[(1,0,4),(2,1,4)]),(34,[(0,2,4),(1,0,5)]),(29,[(0,0,3),(2,0,3)]),(34,[(1,1,4),(0,2,4)]),(34,[(0,2,3),(2,4,5),(1,0,6)]),(34,[(0,2,3),(1,0,5),(3,4,6)]),(35,[(0,1,3),(1,2,4),(3,5,6)]),(29,[(0,0,3),(1,1,5),(2,4,5)]),(34,[(0,2,3),(1,0,4),(1,5,6)]),(34,[(2,3,4)]),(34,[(0,3,4)]),(30,[(0,2,3),(0,2,4)]),(34,[(1,0,4),(0,3,4)]),(29,[(2,0,3),(2,0,4)]),(34,[(1,0,4),(2,2,4)]),(34,[(1,0,4),(2,3,5)]),(35,[(0,1,3),(1,2,5)]),(29,[(3,1,3),(3,3,4)]),(34,[(1,0,4),(0,3,5)]),(34,[(1,0,4),(2,3,4)]),(35,[(0,3,4),(1,2,5)]),(34,[(1,1,4),(2,2,4)]),(29,[(1,3,4),(0,0,5)]),(29,[(1,1,4),(3,2,5)]),(34,[(0,3,4),(1,0,5)]),(35,[(0,1,4),(1,2,5)]),(29,[(0,0,3),(2,0,5),(1,1,4)]),(29,[(1,0,2),(0,3,4),(2,0,6)]),(34,[(3,2,3),(1,1,4),(3,5,6)]),(34,[(1,1,3),(1,0,4),(3,4,5)]),(34,[(3,2,3),(1,0,4),(3,5,6)]),(29,[(0,0,3),(2,0,5),(1,4,5)]),(29,[(3,3,4),(1,0,2),(3,5,6)]),(34,[(1,0,4),(1,1,4),(2,2,4)]),(29,[(0,3,4),(2,0,5),(1,1,3)]),(34,[(0,2,4),(1,0,5),(1,1,4)]),(35,[(0,1,4)]),(35,[(0,1,4),(2,3,5)]),(29,[(2,0,3),(0,3,4)]),(29,[(2,0,4),(1,3,5)]),(35,[(2,1,4),(2,3,5)]),(35,[(0,3,4),(1,0,5)]),(35,[(1,0,4),(0,3,4)]),(35,[(0,3,4),(2,1,5)]),(29,[(0,0,4),(1,3,5)]),(35,[(2,3,4),(2,1,5)]),(35,[(0,1,3),(0,4,5)]),(35,[(0,1,3),(2,3,4)]),(35,[(1,0,1),(0,3,4)]),(35,[(0,1,3),(2,4,5)]),(34,[(1,0,4),(0,3,5),(1,1,3)]),(35,[(1,0,1),(0,3,4),(2,5,6)]),(29,[(3,3,4),(1,0,2),(1,1,5)])]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[],[[]],[2,6,7,10,11,14,15,18,21,22,23,24,25,26,27,28,29,30,31,36,37,38,39,40,41,42,43,44,45,46,47,52,53,54,55],[0,1,3,4,5,8,9,12,13,16,17,19,20,32,33,34,35,48,49,50,51,56,57,58,59,60,61,62,63])
theorem stop_cfg:DC R6 stop_T stop_E stop_t 227 227 536870911 35 29 536870912 0x4000000200000010000000800000040000002000000100000008000000400000020000001000000080000004000000200000010000000800000040000002000000100000008000000400000020000001000000080000004000000200000010000000800000040000002000000100000008000000400000020000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff [4,64,128,1024,2048,16384,32768,262144,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,68719476736,137438953472,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,140737488355328,4503599627370496,9007199254740992,18014398509481984,36028797018963968] [1,2,8,16,32,256,512,4096,8192,65536,131072,524288,1048576,4294967296,8589934592,17179869184,34359738368,281474976710656,562949953421312,1125899906842624,2251799813685248,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]:=mkD stop_t stop_B stop_Z_ok rfl (by decide +kernel)
def stop_d_3:=rdLv WT 1024 22 [] 0x1cba73c280eb682a01f3b1b9c1e9cf09a53d8bbab80f9ce0e78414d086d60cb3845c6dddf2706063a0b54278201818db10bfc63624ba34648c47cd01ca42b7d400213c059d01942afe240a0da8e784d00ead20f4
theorem stop_l_3:LV stop_T 3 stop_d_3:=mkL [] stop_d_3 256 2 0 0 0x0 stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3:=toC16 stop_d_3
theorem stop_n_3:22=stop_d_3.length:=by decide +kernel
def stop_d_4:=rdLv WT 1024 307 [] 0x12788e9d04334b6304281744639e150329a09ac9e75ee8241ecc76f5e3b01a8c798a20eadf4969e6e09394411c48e6aa317d445292796a1c25aad5d393a0087dc39ea5052ba989508ca18198e9c949ac7ab2e093bc94d96302e3d38f6948f462480a79abcf9e003e65349b1bb0b7c9a4a2fed01aa8c5408a3ba1716594a4593408dbc0b46a3d0d1eb9d494d40355d314832948b2625001c9d64a8466aaacdaa079b41346bcabdd04812b0d06a601df28aa03d118e78540f2e82dabf3e72c0c78fa4784b44367256238f785106f72263c71f396053cd4f4f0c4e72d1d18bc6de44ac7462f1b7011c7aa039e1053310dac19685f26e1480c7829710b065c91e12c9c8297086de4e44d828e82d710d9286dc5f26481d18bc6dc149bf237621d97063c7d23c25a21b392d1d18bc6ddd22a4855da0b492f2a59ab7f171e3e54b95663baaf416925c55cb35563e013d54e821924b10aba108f1653e516f2991e1e54e9a178ca0a7547e2e10c0c5bce9a178ca1795aa7c7dea9b2e21e0cb32a3e0110dc55d04507031cfa13cfa590916f953c0abbe964c0c760221784f940332436a1004d1328c80a0c63bb25901344ca32028318e93c78d0bc65055012c42545403976258cc85cd0daa058f3773512406ed654b4826065364b415563cddcad6ae81c40430351440f98f74e25640f996656a62724142781d006a851315048a0dc73e82020c2550847125b8d4ac44e329a0b8ad2a3b00bfa89b08e25301a8498a224ea66d483bfca97004f54ba405be5747224b10ab9d3d5265c602a3c49032198899991c7de5872e300423b95504846f5433504257471010c0ce90157d1c5802217f941211894e7d412a3eed013c2aea0411ab2d0b7e8ac822f53a321e32c8a494c6822d1ca4da5cd0ec0767c7424b208e8c878ca29925d22243565cd0ec07c560249958dcc54ac4f52e321a3948949c0258a8a42566d454820e8ac234f2b4882e6da904195d1ca46a21f7480104ad2a3b17fd16a03e65c768b44712cb246a6290038254508c910d9026f13648b36a221e2d335446515002d4d2dd05008a497482d91db082e6da8173bda8e884f041c80e098d515008c8566315383e9a9c128566ac5515459d90cc4e8e63f2728c4b235eba5c72893859cc49a35f271d0de2d127c3a4e542afe8388093f64d441689b067103358a083ce8024f27123e896484fe34e2480093dd0486123ea2ccc6452d125bbb95b0413b9a419430f209d4c4a69c12a1ce8ca1819ba4949b857f2d13d8ee84456d9812e62a0cac4963165663b797062c949aed622e408fac605cc3b39689ec774248e55c3b195562c8561a79d2c8a78ecd445a20d3ac9e1147742e2c8d3c0b9b23dc588a9e091ce6caacc118ed114392698caf84e4eb682b38a5c4c6e902208ed61d210e12d3ab687290297637270db98cace54fe2f75729711b2447aea5a5c4df1f3034b6cd836f02d1a8f4347ae7525353006b4315008c726387096ab4e4b4e0d512a42b483cac5ae2370a40d1f85c41079703784b5c1e72e56baf97080c5e36fc27300e32744068dcc4064d660834e25
theorem stop_l_4:LV stop_T 4 stop_d_4:=mkL stop_x_3 stop_d_4 256 32 148 0 0x7c15e07ce52c73e05789f2e186fb89f00f9ce63b80f85f13e17c07c27dce0bee07c03e07dca7ca7c89f0df465000f9c11f03ee6c0fb80fb95e07c07dd40f81f03ee17c07c0fbb67081f5124b207dc4af03e07ce7303e07ce03e07c7 stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4:=toC16 stop_d_4
theorem stop_n_4:307=stop_d_4.length:=by decide +kernel
def stop_d_5_0:=rdLv WT 1024 512 [] 0x878b6091194514959b4e672893c8312cc0e09822526d2b804453c3c5b00ca273587b01116ac9388530878ad11944d303a08a9149b4ae01114f0f16c03289ad20145914278ad818ba64b5496512d4d2e0762499fcd4522b0fb6a411f0d2dd0390adc77010fa0dcc37850d1043695a3bb25a8b44ba43695a2e63d8e905fc491b571542ffa29d09c7e42719662ff02d804704a8a88c878cd918974850d58fcda3bf28fc4f52d990d19c0292535b43b80ec88ec959b4f2d0ee40117312420412ba4ed1c705178c00bf973a312312996017f102a524430b3a30a6dd042046397d40c63e34b9741fbcdcc551568643313aa0fa5b28e4ba704c6a7da50233bd9d84a2ff6b89e518966ba3f31d01fb488244638dca24f20c4b30917d8074235601531572011c65ea80a9c1f4ce09118e3721593c8312cc2545d2ea09e1af17d8a27a42a683e0e45fc571794625372e8b39d0a63f25c6bd76076104663f448d7b9474406f208ca28903a02ce881054b5940c7a291b46be402394860c3a29aaea625e2224b0b71e429e6a23c9d0453c58063be21560e42f31428b03418049e4ee09a266d0f8ab1916f2b923d0f273127d496d423be5b21f794d824f330a48024b777421929cc5611dcd07a6093c47602848f19c40de512bfc7e012beccb1941079db0618f3307649e42e6860570083c9ee9392af0afe5b13d8ef4222741b22a84657bf49731a2470092c8f18718b2b40476f3646710338041e4f0c59c956076b2d9e45f19115a2a3ed8c0ba43b396c024f2e93449519c50d90627b1dc1424f3c8be3282babcc7baef2472e9d8d05a8093dc7a388f634e37e83c909fdc724e8f66a22d8834eb278d0b8b3c0d3c0f224739b26f15d64d9ad923936063b2d891c771a745e9d55ce62e891c7b00d3a69b55c622f1598f4a8c79adf1178cfd65cc3f3954c58b23eb6e849bad71f495a65d0dc8ea5b28b1cd10cc5dc1719704f63bd0f8ad4931f482de5e7e31d86f848f26c57e84c7623ef9708a3bd0b096783872b85e49662f1838ec87e3bbed90ba451de8445b328fcc878f40fb0949fda2f1883cbac2a9789ec7617d08fb023eb205d07d8cc64facfe926ec8f83b63daa8fcb463dd08fb023f308fb018b2ed88ecb3e3bbeb98bc451ed547e27b1ee86c5d2471d562c7e451ed547e27b1ee847e3b71f5c29e5e951e9cfa65d0ec834e5e9d1e9a88b4b23e740b814f1ec834e5e9d1cca7c7b59b1174833e5881d4b523f1f486f65db91d8dd98b42963dc1059540a12ac047d60a95acc7d24e8364bc791ec047d1518b2d6c47d2471fa547d00d39744712d58071aa5062526c91c7b1a7417961ed98238e6d50010793c83926e062db04363e3e78d6cc1039912032f8d3a10663e59784bc26cb5cc5d0d3f0b97193974cb66274d6f0e3a8041a7e2454242e59b2b8eef8e3b8f590b3c18dd09c6c90f59b862526c69d45d1d98f78412ae54263b148f99821aba2065c6b0113dd28d1828e8197319a98fab465cac0dcd2b58784a7187ad2ea1c25756d0e4dc147415eb4465672204f8e43471f83784aead1e72b886223e1490d1c7e0de12bab479cae15b84ea1d250a1d18797416df0ca5c478914169e068e3f06f096d5a3ce57505c27c108ecb7725a59297152b11c47674a4e94c42532d3d0696d964a5c5b147416c15b03608e24b9a8f61a72569127cbc768ae23895cd685311c8312d583e194b88c9023a839e883244ad2032d278032e5761f586998420326dd4b4b75963b003537cec23b1ec8fcb4bc423b29981a5b66a8dbc0b60d1ee8ea4a6e00cad14e6f7e429801a6566b7eb0832e861018be1a3b8db90c446891c18fcc2d2b880c5f1b70d2b880c5f1b7a58da2563975c52e588a7d0b635116a43d2d3e0e0c7e61696c4062f8db8695c4062f8dbd046e1194b4f81b91d4ba351f43604b65971f989be5e07c847e5ea5c96887a5c00d686b15f21521a2a5b1298fc42db2f1147b351f581b03b03e4a3f11d4314c30a5c471187d2129788392740e213aa062d99aa4a5948f760223205c6ff04240c3c2538c3d696d0e12bab4c72751a38fc1bc257568f395c4b709ca68e3f06f096d5a3ce57105c26c8a3a0b75b02c9c8393c8c4a5e1018be36e1a5712c539018be36e1a571044066cc08fa2a3eb03607511d4512ac2b5edcac0d1bc84060a76005df84cec29b270d1f85e2083cbc0de12bb83ce5986baf96eb4b5c4648079c5f147416dd5a591018be36e1a5710440669c08f6c0d1539494312a25dc2e034463c4064e5e611d42635003503ce6ecd1d86ec0d31d401a741b4aa3dd098bdd23d6608e420d1c7e0de12bab479cae20317c6dc01bba9808c2b6a391936
theorem stop_l_5_0:LV stop_T 5 stop_d_5_0:=mkL stop_x_4 stop_d_5_0 256 512 1511 0 0xf85f1be07ddb03e4a637c8fba95e07c2f9d30be27dd740fbbabc07c0f94085b7062588f065951e5817c4f942224736c8f8657c07c2f81f2e703e711788d8748540317ff33e77c8f9b073f501f06bf721f4be5ffc2fb617eb53e5bee5db29f007c2fb85f0bea5fff32bea5ffddccc8f8ef80ef839f92ffeade607c97ff56cb913e0af8853e6d873027c4d81f13e2392e5ffc1be1703ed946101c9c503e6cf781f291e3de2ca763e83e173f15bf095f84b03eaf8e13fe8b26458a57c6d7c5b5cf80f85f53ea3df72cac657c5b401f009f579522fb98c0f96eef8bf27c9bee450fcaf2429684fe07e3abe567c2f89f2d87ce07c277eef77f0fa81f0bf09fd1ee5f34fbb94cfcbe5785f00f9c3a5d3fc7faf9f7de3fbe267e54257e4007e167800fcaf20a242da132c5262ca2bd3095f0fde287a02bca61d5003f0f4847c42555e58a9870162a642bc5940f896382fa2df2a2bdd310afcbe281f037f4f94dcb578df5be3835005b4a823e4910882f804af92bc99f57772c7122bc45895e02ee679ccdf0255e57cbb92ee589f38003f0e73e71579d05f2eaf3a42f8bb9678085f33e7033e27c2bc003f0001f9c06f99f007c4f9c8488e5c1895e71d51c7395ed29257e925002bc485b5ef0abc2585003f0f4a42bcb01f56796175780f800fcea1e81f678eaf50305ea8e007e00b6057888b288b305a84598b65f47881f0be57cb92be733bee67c1680b32e1ab30c77dccf8484084efb3111967f0f85f272f96617c5a42288598305a5c1500622a5f66092a06029f74be4101f24901c1143190ac7f37478220e828df108f2c191f291e15f0f7a99f03e77d2fa9f4c17a757960ee42121c26fd1f1be37c0f8e4af90a1903e70241100000754193a207c317150be47dc2fabc3877065f4a4781a8579242222c012542cc1a3c0f85f385f057c0f9df250fa80f9397ff03e4e61045b7207d0f97ff4be4d92ffe07cb8b0a23c889f2c6f81f3191f0beb995f2cb8afba3c06f9739247dc6fbe60e281f1be17cb4791f5796aaf23b807c00fb8042c54c3808ae581f05792c0e1d0 stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_1:=rdLv WT 1024 512 [] 0x1c4a4f28c4b372ec0f2610989d41266733d04a164f01166d4495e25b2e98bc858ba6d1eee4c5b335406c9419315c0275312a89d050c9a418411a06d40125565a81741398e8155a20479b11e40e8211020a96a55f031ea04c6d1af2af71b48ae0b2f426023129a62a3db202866d11a544a98d0ae8a682e91c13f2883141d14f475250536be4c8a790a79a88f2802a29e88e2d19f242750c78fd23c25710d9c95c43d170a48dee44c8480e8ec84fe7a787ce391c8be28e82d90dc892c28e82eb886cb882532cc28f48e093d44189ce571d18be36f22571d18be36e411b522225a9bd98bc2963d228f6aa3f1db8fa29e3f11c4bd3a3d351d913c7e2273978e2c7c1bb08e3d4a063c14bc42c197923c2569c8296a436f27226d0a3a0ae4362f93240722f8a3a0b64360a5a77ca0e83a317c6dc149b67cc89d84118e8d12e052a852263e10edc7a7c308cde0a980c78fd23c25710d88c719c8be28e82db886caa3a317c6dc4635b1d22a48016a480f4610396da72c8744ea9201125cc90110e599a023c798e324962320c34682cf47c5c8883cb519ff166022d399a320223390da558e93c79685f199529ecac42de7a0d1a0b3d1f172220f2d40419f31c640446721b4ab1df15a49681573b2d482b2749008233e670cc8de6d5105be5444f81f323889783e587112d8de78b3e4a8f96463ed8f8fb2a3e908ec55c4522e516f29de1cc5b4a8fdcbe1573d0a5a08ece857fe2a816a433504fdcab199333990c80b1ec84c500fa49203965722598add0be33e29c5bc6f44b84a9e83b2181979a17c67c53a25c055cf41d910bd0750dd0477b5243c940072c8f19a531b9a17c652bcbcd0be3284ab39483dda8a0651582547d15735f2d50f065d321b9352a3f628088f0abb01211cf9da1e2d1418944d8fa398b78f763662f4a8f882ae5a3331ba098aa951f882ae56a0c0de4a12bc7e225595a8222b8ca25ef11de484f8e88031f6d48a06748d58f68233e838c16a40142866426d41868d059e8f8ba110796c33fe2cc045a7338640446721b4ab1d278f2d0be32216f39b951e3a6d482a7520a3d4ed6ac255109a34750dd0477b5208f4d0be330f1d9a17c650a2734111589e2a50445743c5d0494a89d43bb5412d8a9d04f489a276685f02094e320223990da5b487447c3c8fda17c64770100767ca10cc84da830d1a0b5d1f178220f2d80419f31c640446721b4ab1df15c49622d89cbe39884c456e85f19878ecd0be322428a483b878ba0999513c8a9c44e8d1a0bc1689783563e80833e6a8cc804ce41a792f21d11f0f23f685f191dc003e3346454ae27a975a17c66503b07762a24f22c5cb9012c4260b0008872cdc332b36a0242684e5e090a36269809f58e81ddaa096c54e827a44d13b342f8104a71990099c234f2790da5b0e905cc4984905c33e8580776a42e9051a34e43b2a79153889d1a341782d12f00419f3546405071805fcba90e91ce2a2325a0ab58f74e9e4c9682b563cddc86ab35b8bc40fb96721d71aa444264b0f121501da08f72b523928822f4ae8b3218196da17c6402fe760f98fb2d3899cddc5e9007ccdc23892ee352b889c653a0b8ae951dc82ff0514500ed1d82f23896cd47341312cd09c7e027197847129e46b03940851314314190a541716d2a3d805fcb623895723581d81f511fa4625e3824b61214538d31e1f1c12a27a3789a023873d10411ab2f3ff8f82452d595b4b57fb217473e3ea238fda1de402ea762ae8ae01452b8aec6f24b115a023bf9cc2de62b743b8088aef12b93a6b63e805be54f8d0ee0222bbc4ae5cb124c55cf80110ccce41168e6f3696a49642e982dfa3b24243335507c2275328fd2e531d92a3e8ab88972023bf1d2c7f72ea42a8666b209fb95a46672d95477920fa9d884c452c9974760114bc6d14d2a3f1055cb502095cc878eba19ca0c85581d49e64844ba517693c6a0114a7a5315c95e3f0089567548ca27541d14a3563f49b4bcd0ee03e2b402de5b20889572e52d50454ae913d4e502095d2168e6643c6d48949e29512e408257687b90088ec026cf92041314e9241ab1fa4da5e687701f15a04932ae5ca569b98a95c4f52ea42d1ccc878da91293d32a2569b980aed0f60222da5025e078ac2a3b32c607c0088666b2a8ee83a2d80514b62bb1f8469e5e959b4e802095da1ec8022e6792a8ee83a2d80514b69387dcea02095da1ee4032a729b980aed0f6022fe5d0a7b897243f371e2014f2d87cc7d4ff1fb43b809a96ce1f32e9758f8822533c1147b020979da2ca547d00bf9744712d4d605d01c627c1043ee7949c5cb21e3344625d2284b369e4c93a1a51068c7e019043e6d6
theorem stop_l_5_1:LV stop_T 5 stop_d_5_1:=mkL stop_x_4 stop_d_5_1 256 512 1517 105 0x214fdef95e30a7f0a7e008bc0328b049211012542cc484910612fc212fc8125610fc061ef843f291e3de05843f023306583bfac0f36a86cd067e3f1fc19fabd5067e1e83a5fabd3813f82bf80bf3057e600fc8bfdf8afe7e206660028e7047e1807ebf0040dfab3803f8c604fc3225f2fe02fdf2fc82803f210cd5eefc7bf91fefdeefc0e622015a3edfbe9fbe5fbe1fbddfbf9f9fcfc7bd5e1f8fc424bf5f9205f8fc43edf908487dbf0cbf0fa7ef97e206f87ef77ef37ef27ef57e637b3f78bf3d1fbd9fbc1f9eafcef7eee7eec7ef47eec7e0ed7e3c1f979bf793fccea7eb5bb9fbc5fba9fbc1fe6236177bf0ed7f995625dcfc0e97e43b5fe675bf753f763f763f74bf1d6fdd4fc5d0fcd83a5f9d0fce87e73bf083f733f041fb95f9cafce77eb5e671bf5adccfdc6fdcaff302089c8fdc6fc723f71bf08915b57ae9fa6d70bf6e3f37df9b2fdc4fcc37ee17ee07f1b09fb7dfb79fb05fa75f856ebf84fec07e4d7edc7edb7ed97ebf7eda7ebe7ed97e9c7e579718d7f6bbf6b3f261f825df840fc881fb61f964b3f6b3f6c3f0040fc440fc40fdaefdacfdaefdacfc4881fb4aaf11e947ed57e25a8fc643f693f355fb51f849bf0b4dfa3693f0319f924fda2fda0fda2fda0fc245f80c57e51b1bfe4b77e1b11eb67eaaf5ebf5e3f164fc37fd98fd9afd9efd96fd9cfd9afdacc7ecb7e8f7e8e7eca7e907eaa7e594fc3044ba006ffb7a64bf63bf0592c87e7dec97e8f7ec87e0063bf473f2888b0319fb15f8d8dff54bff7a91faaedf94afc37fcbf7aa91f88f7b4aaf6d55eda35fd65c68f2c47f1ab0df8bad84fe32c17e8c7fef52bdb45bf523611ef79b23d6efc06ffb616cfd1ea595e514fc4362c152fc6ff9f7b6a47e5940db0dfa21fb09fb11fb11fa1df960bf30dfa19fb09fb09fa15fab05f88d7f8ddec07e49aff1e5afdf977af9fc6847e8f41bf5ebf5e3f1611bfebb7e24d7ec07e4817e57efc97cfcc07e26bf403f5fbf5fbf3fbf55f3f1f1f97afcf6fcbc7e35fd7afd78fc0797e36bb7ebb7eba7eba7e1ae5f911afe68acf05d72fdd72fdc0b77eaf002d9fb8b47e5c3f59bf5a3f2b87eb37eeccb5f5f3eb77e02c9f86d5afd6cfd5e50e2ddfad9f9b54bf05abf2b72b57eb17eeb07e57bf0ca168fcac2566fc1ab9fbaa1faadfa9dfa99f8b27ea57e523f2c5f946fd5efdd5cfc375a960fd5efc97573f15cfe33ab5fab1fab1f8513f55bf142fd56fc554fc30483aa97eda95faa5fa91fa8dfaa1fa89fa9dfa85f8a87e0d4efda45b523f533f295fa91fa8dfa89fa85fb87582d286d8d0028b40da91afc210658f0fc8efd40fd3483f2a07e540fc8efc95d57a71f8b4fbfd4ebf4a3f4ebf433f142bf27dfa79f934fd3afcabd24fd00fd38fcfefc9b7e53f3f4d3f4cbf4f4e8fcb1afeaf423f463f4cbf4d32fc967e987e977e5a59f92afd52afd16fc8f031be348f4a3f493f4a3f47bf57926fd24fd1cfd22fc8b2727e8a7e837e717e112fd04fc483f2907e483f50c2d2d1efd1cfc8f92af53cbf478e8fd10fd1afca35fa1df914fd0cfd18fc857e518fc2caf22dfa2dffbc1c9fa29fa25f9c5fa29f96d12fc5a21f910fd0cfd0afd0efc433f42bf0a817e35fd08fd06fd00fcfefd08fc3f3fc7a9f5f9f1fa0dfa09f9edfa0df978f413f3d3f1e5f84fafd00fcf6fd02fcfefc6bf90807e7f7e07e7e07d7e1b147c7e5b1edf9e9f9e5f8d7f1ddf9e1f94ecfcf0fc33abf2235ff4eefd9e3bbf1d9f9d5f9d1f939bf1afe747e393f3a3f38bf1c1f8a6f7e39bf06737e6f7e03655f67c9c9f9c5f9c1f81b9f8a937bf393f38bf383f36bf37bf37bf363f373f36bf363f1afe1c37 stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5_2:=rdLv WT 1024 238 [] 0x120c5f21f3927496ce5c9d5be91e9e612639433c47721fc953ea28024f11b8330479254a430c7a100a1819c74e7255808f566c8cc0ae12779c9d36302e5e9c7ba523d1a12887095d5aba231cac081cb6d39887d567d486d8c45e1d38f2d109fdd06e88329a09b64f74e9e4ca6827593cebdc6d28f92d7c4893af4168e3580c7a51a1f9c47e01f32388e2479aa4da0e3239ecce601a9898ee49b45f3708e25396f8fc6a883338c0473d7a1b433e296fa8d501216b6893b4479a9c94e93e82cc0418f359da2b88e253e29aa0c51228381cf9e94a365c004a2d9b047125cd46f21f1f4eadf49b4f351560b5781f047125c06a4f11f49e393ab2b4893e5e3b45711c4ae6a125339f4b3204b43a8c550a171674a459334c51d05b056c0d823892e6a3d869c95a449f2f1da2b88e257355d29888313374c006a31e6e11c497351bc87c455920bdf4f2e09b952214a45934260ce63790f88c76d0dcfa2ff6a8ba072e8e7a12d4caccaacb4f2151a04075b4b32d6cd888e6b5a38de53e3f08aec9e63695c02a365339d56dcabd56832ac61c6f1d313a9d8c832adba1873e2fad9a8adb431f4967e56d9d98ad259b95766662dbc46f03a9299c27d2bbb4192a65521547ba1317994a43a74400ea4b8285228ef4222d9947e643c7a07d84a4fed313874e3f413bcbacc92e3047da522895051b7816c1a3d8175d4dafd312e90c29f452798a165e08aec9d03694ec18745355d496c7314f889b1a3452e84a50b3d1c78f8020a7bcfa29056966539fdb3f95c9668a539fdaab94912d78eea2e29e5b2898fd04e3f0fb8eecf63f1a8965cf273a889e25d66a23c88e6773c844a65b0053cd565221871229d2e5132dc11a8b4b563e2a07cb301145cec7f6a2b3916cb214f352d983e65b1a8eeea3f009514ce23e9566b02dbb484a6e228fced16c4712d80d4a349b1bcb7c8e39808a5396f90a761ac0e52517fb40626696f91476030514e74a42a9147b351f581b03b03e4a3f30c4bc22e929b2c7581e46a3d89d4972272129b3dae3537008a5396f90a701a989c65bea2bd291c24818a270524445d312a30c74143d2211894d69d63a9d9b8b36019be092189497664a9f518a511904aa8320fa6d04a8b9011cba82560046397d41b150627341f4b6095166072ea0e541a5140c9201b4a760c38944366
theorem stop_l_5_2:LV stop_T 5 stop_d_5_2:=mkL stop_x_4 stop_d_5_2 256 512 550 266 0x43e97c537e07d8fac62daa45f7319327c0f96f5cdf51fabe07d6f9d6f9574fc0ccc0007c0be07c05f0e4092ae0313e57bf160fc2fa3e573f46b5e6abe03e6b7abe6301f5adc68c603eb59f35af3d8f355f5ad54fc8d0bc124844189f0df1df03ea5ffc5e17db0a07cb9c5e2a07d44fc22f0bf37ca17e3b926fbc737ca3ef37f36c501f2d9501c11b0c643767f32251bbe03e4d02f0728620e8da861051d0b140fc3483f057801f73e5223f02fbdf29911f96af13e47c706a00b5dc95eee5b97395e54beb7d8f9e1fc1f0bc001f071cdf8362908bc95e0909250117812124406a03e6f7e37d2fadf11f2ffe1b9f81f1b5f81f1c363f03e17ddc07c2f94beee40f9c7395ed29d57b617c8fb85f50e1dc5b7035f865ffdb0a3f093f2bc22fce1d00f95cbff84485b50f486406a7eeaf stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_d_5:=(stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2))
theorem stop_l_5:LV stop_T 5 stop_d_5:=(LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2))
def stop_x_5:=toC16 stop_d_5
theorem stop_n_5:1262=stop_d_5.length:=by decide +kernel
def stop_d_6_0:=rdLv WT 1024 512 [] 0x87766ca93a0b4c7042dd0da3eb2d275032e538ee694e085ba1b87d642741fa079cb4ee3471f8144a337034b4a71473c34196d263f5384ae2d1dcdfc34b61e71eeb68786731a9a0aea6895cd363f2065ca71da13c7d61a8398943473e119a80e730089466700d0ae21695c28f9a572065cb3234995cf23780d695d4e12dab4b4b3129c27702b437351807e423b2dee46f1bb415a21df2d3e3c3b90f444e6cd1dcf1c34c750a5a0b4ea2bfa1780111d9ad122a5a6b1284d676668de1a62db39882d05a968be2be42db347b85a069d88baf2ccfbe8572259107302b68c2860c39693c4bab28e30e1a839c094f437074c85a6716be8aeba717ee8cc5d183969748b9f2ad4ac85d2821cb3ba1e2d897364ac51d05782b69046085a43e81a7275dcba0b605063cdcc52169b8657a25defc85706a0cace6a3e96c5a2f8af90b6cd1ec2681a6b3f465cbe25c995c1e717e28e82beb434968a3a0b7ad31119e86a682d43ee88fda0e597c81972ac3e8ed0bb34ba0b4f321ddd0f4cd1bcb46f0f38bf147415f5b42e83734938a3a0b7ada58f23534175a23f283ee5f2065cad0fc3b42f910ae5a909fe87a0fa746f2971f84712f67477351af0a622ecf479b4b8fe82d2e4877743e334772d1dc3ce2fc51d05bd6d0bc0dcd25628e82eeb6823e09525a790be9725d3d1e44712fa747735a15c5a2f8af90b6cd1ec3454aef51f894c7ea16d978b25a5c90cecbad0be323788e25f4e8ee6b42b8b45f15f216d9a3d86c0ae391f9c625ca83ee5b9032e56c75d43f090ae572971f27467c2988b38a9697627a976a68af40b4bb3a86394d2c3bb90a467a1a98fa32e3b500cb4b73c71f4b6c772d74d2d6839e63e2c3b88b4b9151f5d4826a3171e22e8acc7d615196a53f426d86a65b03fa15d97c1de832e5d9547ba018f73d1f69ee5a5cc0807437b43d8af8095de1f883e80b4a75271bcfaf34a75271bcfac9438ce0c7e61695c4062f8db8bb3c31de0342dc42d2f981b9a731018be36f42784652d3d43791d4b728ba166484f2cb40d813d83b9937cbb0171d0f8654969aa0fc847e5edc8ee37742cc07a4f0af8895678e62e81414b37224b49d15f2147a068a9ec1dcc5b65d8082cae1871bc74e85596b98ba2183978451ee1a22dcc8329f40fd84a4ff6d09e0ef432b2f802672f48acb4ae042593301a17dfa5a57113c7f10b4b70de1a62233e88a3dd547f2278fba1c197c1de85a4f8af90b6cd1ec3786d8bb0fc8a3dd547f1db8fb14f1fc4712fa747b0de6a3f913c7ed0e0cbe0f742d27c57c85d668fa1bc3445f328fd023f548fc2a3f2c8fce817420a797d49d2cc22d2f3023f4547eba903e8c1972dd43129bcb0f7116979811fa2a3f5d48213861148cec3531f865c678c3d0af2d71bc6392f82b3c9d6e4135818b7587bb1d4214e097164ae062dc0458de66ad0dcb871f8970657248cb94f6fe429c04dfcaeb7b17deed05992b4ba818aeb0ee437f11d292e8212400e93d41932ad86fe5b2856e5b9a465cbe022ddcd665050cd32349bf9d868e3e803528ccd1473c3418ed263f06f095c3ce3b9e1a8b6ad2ab2f3446f00e8699a28e028339e46f01ad2b837903784eecd1de1434aead6129a30e1a4dc51d057d6c0ad20e4af090d31cc43bb2ac3ce2fc51d057d68692b147416f5b62cc87765a879c5f8a3a0b7ad0d25a28e82ec95a23c4547b0d81567510728c865c7bb08806771018be36e2dcf0c77b00434ee210192b811f62a3ed81b039d43129b63831fc42d2fb34770de1b62e67063f885a5f668f61bc3445e6047e8a8fd23a9052e0c2e72f081e72beb414ae7b70d41cc4ad27734770de1a0a5ccb0e85f3211cbc21df969cd5a2fb0345dcec022dcccb625b91e068fa1b842d29c01a834d85364f50cbcbc45b796c0a3459b82a6827459cb49b1af115c3a2dd80343cc877656879c5f8a3a0afade15c5ae1a839895a23943455071c28f941c96e409a1922e0d41a121c197d9a3b86f0d1173811f62a3ee062eddc2f0c3271193403906e3098c9701ffd0dc21695d9a3b86f006a0dbc0dba10b98fc542197907e3f30d076760e8b755515ec917882d26d943633b0778570f5a09b2a98bb63b86d284c5f748f60720dc1bb305e144a4dd876657da8b702095764880286879c5f8a3a0af0d1bc95a4b86f006ee9d65bb012aecb6b2ec38e3f4462ef254c88b369e621296e80c995e4931c9dc20c994f024808856d567
theorem stop_l_6_0:LV stop_T 6 stop_d_6_0:=mkL stop_x_5 stop_d_6_0 256 2048 7017 0 0xd28001e604240082c0614002121804d2000662ca23f325ff4795251fc41810bf5be5bdfbbea11e08025982a201120080f804884404012cc28f037c07df91f33ec7d07f0f81141cc5a804202fe65958f005940048800880f3f6be5c5fcbecd402f91e42012427c025980b2a36697fd1ea02fe6108c8843dfc8196509062d4101f2c257fc423f04fe659418b146502009662ca484b06020df861fc0400c128860402440917002444820660100880641a4064a0134082587bfb32870f7f2124481720809660217c6fadeb7cf7eef800b503301652bc0f83a3c5a828f662fb0563c1de41802ef90fcfc3bc40330f8b4a06010004846940c212221d28d400065973299111104452c012ea352cd0a01881a7c40f8fc80ad779011205a40031010ebe10f6fc459808088020740042c0a185959960c04041020804268840a1d1e44920807ca80e3f0101b986420dcc3283323d5347a9c02c0250d08acc36822054160019044000d014af04104423e424220825683bc827faf87a7ee1e9f91007c909f043af94330c047411cfdf314b69598246d26058004a3441265074a85a0767e2f3726031843abf1f322c0298502105808122d7010b028602c41808747e34413e45e35ce310e4fcb2e1c9fbe60e3cb312c441330717ea3dff370e2fc15784b1cc169446e61a3687bfc7a5463730f5d3f9410133181fe6804110640210defc4210109fcc5c3566190dafdc36bf22724cc00a00d98830045730d435bf1efe5c35bf220e6005d232b31098c3732310f7f1098f4b9e4ff3aa1cc0cba7f3730cacf4a2065acc707b03fd99244124841200242249d01473720087c01af80697e00702045021efe0924c7c4010208822418f904030998e841212212080c848419df966074081c80667e43304402092422404211243a409024421880842424323f10420401b7e27c9cc5c3566191034fd6f90c4fdc313f209c842484065f829fcc82281662106042b98659a5f50c0fc7bf91c303f2202484be41cc0402f9000df381c0281e80000acfc000a07a08605a022140f40000000557e00002409f248125c80644040a8547e2730309f0203a2203a80c9014dfe908248064042cc418427c10527ea04244402663861c00a2fcacda043900a0fc998b4a0cd028322d0503228000efec600333d29983d46cc0c31e8af0c686fa1f5398cf82490092e4302e719120df287ce628c139f9440f305497cdcc36a99ea3664888042134804920108609097206f95cc8c04d7e4395660e0df730e0467e18943910d73878ce004a7e220b4727f941e6e9fd43ce07f834281e68f2000000092fc0e002002501e8244312b18401124806a897fc349800cb3457fc3008200802104010842021000f80084020920904801d140c92442161f9220908849108faa000824030800a0244d02c3d11e429916111e06897fd334a985a3c2bfe45824f8d23c32ca4313e23c4377df568b47e8161b4418b28204a3c964848f6a831241d140f20504b6828240cb282429818591e4084844f96069916688f4cd04013e4896060a4790cb0b8f55f0cafc03e51e5971eb3e191f96423cac7b92c00c3f8be6cf8637e5100844005df94f927d77c313f478b01f4bfe8f700be17a5101478706158f2ce08167f57c30bf2900160479df5bc83e5d9f0c0fc0befc80f91c287c805e7e50f42ebf201c9120c100d02afc0f85b7e71e40d081b8597e15a63c3d2abc817c0227ce42400587e382bbf2d00159f8a0c40110900557e01d041e7541868a078812200164242442481cea83080537e2d0147e03e149f9c7a836f1a021b8507e2b4c7955e53d4786688f4c20166951e19a23c0455a23c3d4c181be13df8447e5c0f9647c26bf5c797ef01c09bf0131f8243f1c184b7ea0058474c4283e9314eafd05934082c2342e2cad17efc782c24477271e48f171e59205c30437e03e14759ff810c2f9d0a1e8004402248772ee20086ee0904274a6df579121209f7090e888842125c820b881f05be9be32f886cbe48909f1d0a73be00cb3ff23a8be72185f2474286400893e4742221084220ee1dc4467cf7c024fc347c377327d5e744180e134ee008e175019cfaa0c83a05dc39038050dc7d25ca0339f41210c9a0538381bbb8153957e9b79d22205c804a1e5ff63d9ff9e0fe47bc86e512bfe580f86487405cc37d217c32345661262102c3347a6151f9a602b303e9924972b9a3503e66af02834c0f85f5227dcaf1a215e07ca17c01671d5ed01000060803dfc80312601f124018b5204000c094047120111103000b5004b6600c2601f280d9810110064cc04444400f904035330441c9109208a0c02682242000020032a583410410002c011f43ea478437df0057e08662a1020811210cc2ca084198a3c03e27cafa5f3af80fbf0047e08a01133ea7c00f3f0037e5b3523cb5cc8f0490210660404225851eff1948492530b28210110224219810f7f08922c9532d7304c490112233201f13e77d6f84dbc028f75f202212ca991089629d1e4c26c081f4c2011e4ba969953e722fe07f3098a7c599105b16fb892104225823404f9d6bccc7d6b75bef981116c0166a3bff47bfe6e3bfc09b00012a69989febf18eb592cc6f96fad7d7dd4fb9024204fe650d8e3e0330bea4bff47bfe62e4bfc202f907350d810212b7c664848ab11720be490adf1c96648442ac398d51e4e947a960be47d8f8cbe004fc941111623c8bf827caf848f69f0017e1697fd1ea532c47a8b0df33ed7db7c951e59df38fe3e4b21f5c7b7d7d4917f03e5a5f38f52c374bfd7cde88404190ee4496c0171dfe46ce820120c43b80be13e06f91216f2f82e4bfc89f2baaf7271b21bb85479104908a928fe08142c01fcc082c00a3d43e604040b0054c58a4c7225908f05cb224003417478517d92c02228f101f24b020811041a0002848640400f912c81c300dbc00806800044011010004120a0b24c0d1999f1bf37ca65ce4b32bea87c2d1ee77dc8b9a6023e516e00fe60a2f3200051e43e645bc398216f02cc49963253be330800a16d005cf9800ef801c0000a2f4096f962011dc17c89f4c11f0af894f9648f0af6f15ea7cebaabcb72abca6e5900eaf017d44fe85781cb4b88050321007c9108888713400858144c800220a05f2c13286721128bbc80402f9294cb4b3189f20016ae98ee044b008af2682830203f41b200068a0f40d900204428041608834985f024823fa11189f521190806f884b2c659033801240dfd50493a62dc92492495d070019e7051100891668a2af096299b16a189f8c75af38ca37c5b89f7cc1c79661116c116f055e09b083b938f523c6c8b2d85b7831795347bf903f18e11efe stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1:=rdLv WT 1024 512 [] 0x481040bba88c4b723da3c823640e41ab03166e515d229b119286289e9261a0dc63935ceab0f6b86e25d61f6b7e22f94ec7d6394dcf2260f96a18f8d2f287ef2f907d2bca392ec122327da523917f8ae2f90625384a8b572ea0d4b204af128bfed512f62ec0ed10462544dca2d50316763a347ed34008f7151ef0316ee1e702626ec239465eb810a24be41303b44119451303a084424152d72818f6291b6c7469f9231979e8473459e2421592f09516e1535d81dc208c856898a9ba0844208772b64152d7031731af038dc9054b5c0c5cd807291c1054b5ca063d8a45dc854c8e42e03917f8aa2bd7605708231ca4dd0167342023ec82a5f308f61be062ec6bdca368023ec82a5f308f61be5031f8a45b70b393c35f231d83aa27984357054c173f4571306cbc425f94d287e17c3a4873358646be0b90be468b63cb1bc3f0e8f5a0ee2bfe15d82622f104d6599f7f0b6c0f415c94e37a95f0aec0b417831e3f09f4b509a9e1d580e641f1a3c2e90b9e5707b1de15e3d68b1d43bc2b87ad05b13ff0b6232f88f47439a48597cc5e58777214ccec1eb4d2e8439e4e9598f6547c2e700c7731f2cb707e53fc2f84b9e5e2078f633fc2d43f0f590bb0de4752dca2c73a2198bb2e31eac84f2ec1f908fcbbb91dc6ecc5a8a58f64163d4878e5f18514b380e1caf1871bc74cc569838ed43f217612296d64194f507ec2527fb45b96bf0be86f1dcb3e62f48a3dd56c5d9147baa8fe3b71f629e3f88e25f4e8f66a22d5647d740b89053cbe34e963719397565b313b35b770f6307acbe209786f308a66760f58fc41c937818b6b086dc4e2ffc6fbfb214e0491eb4218c37064d144589e62e5978e15b9571eb692dc17ee837050c6bb081f87981a572cd32a98b763898cd2df998b771fff0ec1d1de1477092432eafbd04d954c5db1c2243460cfd65d01f9caadf5a0af50df396e1ec049f427b2cda0bd8d12581facda0be01344d619a111cc81e3d80833e698c80a0e3c0e97827b1de0a127cf22fc67c56c82de5f3f18ee1bf091e4dc14257857ccf27701f7cba13d8efa1a92ec86f6571bb415b03be4d03f21bd977723b8dda0b630ef978014b26b4222ee2454c74905a0ba04296c6762f91990a7628584e707e024b2bc61c6f1d3315a60e3b5f6c85ac1424f8c88a7621e3d81f8083cbe3917f15055e024c7c13d8ee0fe847b808fb151f60815f7c7d255eca0bcbdf1f6f6fa4bc2d18f705097c17c0f24f8c8d7011f62a3f9847dc062cbbb11da07d72f902c6f5c7315c27b1ee0a12f9e45f19b15648e3d89ec7bd0b8be951ece7d32ec3b8069cbe0be0712ec837e574e8f66a22d9647d740b88069cbe711dc837e5760d3a76748beb0f771cd975c32d98dee91bd61f66b6071eaa1317dd23d8c58fd61ddc8bd3a94262f7a47d18b1f6c3d81c9a6b2c58fc3b63f228be4b63daa8fcb463f13d8bf0d63dd08fcca3f12b8be44e3ec08fde17c57c7e591f9847717b1f603f1899cbc1ef48bf0ce62f0c58ec3863f1858cbd61e87ce1d6aa3ec1425f3c8fda17c647b011dcca3f81e2faa47e1117e247d151dc62672f83e9ba4be00c59784562ffe98b6b0fa1f80e2ecaa3de847dc08fb818bee91f462c7eb0f6e4178c39b2ac05526e023ec54c5bac3ec0e41f8c25e9d4818b701163759821371f3c6f05eba0c7491f982d6558040e836d986933893c7c8083c9e9cf0abe0b5cc7b03f00d3a0daaa8f7a11f7023ee062f7a47b770ba32717cd6f055814255c047de054c76f48db03b87d3098cabc1ff96d7a62dd95f85cd8432735c0a141ae1bd982173baf3c57b1f1f86b803d65f1218ca3828506de0c6ca7307acbe28949b9d99b87c98e32752596bc25d21eb41b602095790098ed29e17461938d99dcb862bd6fcc5e80d5f879154c5bb098c9b71ff972010793e31c95700d3a0daaa8f7a11f7023ee062fba47b728bc1fb17cb1f055814255c047d8a98b581ca3f1845e571878f6c2093795098de020a4ce90fccc0d999c0bcb27908c64b8ff8fcc31379d9835741b465751761fb1bec91085d2c353d15c8bc72cc97865e512fc9e191f901c6bddf8fb25dd97da19e97682f865cf2cab1438fea29797c32e37c2f8db4bba17c1d40cb9f9a2378e8fa44a32e4e2c77912d2968063f93dd01cb7bb7413c02689ac322be026722ecc9715f00e90466
theorem stop_l_6_1:LV stop_T 6 stop_d_6_1:=mkL stop_x_5 stop_d_6_1 256 2048 7310 182 0x5590a81ac2418024840249a010248807c9112082a019300f880208e4406116a001160c092682ac0248407440629a00d865b0d040d7401b52d845a147940be427c8bf81f2bf57c8e57c1ebf067db2caf8327fd7ceb59f303e3beb581a3fe3e5c9df0c7c4947d99c7c057b0fe723ee490a7c5ccd17c50337e5ffc19d61208f93349f10d55997c5782f8317ee17c8bf86fe9f23cb1dce17c33e1cb0f97ff1ef8050fca07c8bf96e4bfcaa3d315795f28f2255ea47dbc1067c0abca3d42f81faf0f87f789f0de1f8f4203d67017cb8655be2b2cf80bf77cf781fc3ea58178f7997c8f16089b385fcbe123d56f74799ee00f0921a09f0bea22feee13ecc6fb1f297a02e0d1fb338c7c4f837ce0df01be0e0abc9673e01f7be1e0f9201f0bea8c7c207daf82303bc73e092c1ce7c0f83d7e48bfab7985f245fd4e6d884c06f8b315f13624960b9f33811f000337e03be001c02a68f258abcef92c4848a3c1120994722fe4c813e2fbc8bf877c395372c95792ca25fe0eaf092ff0cf852347a967798c6f92c2c6d805478913141db26ef6c017c2ef08df36a9b9626352c4600ef15e1be12582808c84d916086c0478c046f8b048f51747b8e5867b80241506898018b28d05e6402244c085bc3598608809303443029e6180220802088121203df22800049fd4c5809425803434fade2c0205bc00d02adf884cae78d288579f92631aaf230295e220413730c015e1663412919b98601241527e40066bf09140901b1846618045901002540022041301211d02af1680011427e5850401417e4e8467bf2d304b00c663f0b790d36f03c1fa7b6f2530207e91098a2c0400ee7e4926d03c305fdbc30a6d295e27460bf10be409cbf1dafc50f49c3f0130509bbf0c98749b3f506026afc9d57a92c88241120763f201d4ff45132403a5f90a01d0ff55e2d418073bf2755e5d2c95bf03e1ddf8094bf1c9101287e4ea6a00ecfc9d026a0499fe9092bf1be48dfa3d32dbc485f80e08fbf0cb7e026fc3523cfc21a11d7eb78b52bf4653f141849aa07e928425f9077eafd2419f89f202fd5e401f87ebf02f8fc7e70da7e103ddf908902170625783d9f8d97e01d083d5f9029c322bda5207a3fd579755e7479bf25900f17e1880260c87e041f863bf1c633f5cc9dbc1921b0fd4d0079456f6601a4fc69bf57a6a345fa3caf1a0fc0024682c00612996f0193165219efd3000c0a33df969800180080845bc219cfc322c004bf0248033f201efc02484a0892c084021068031888025f8124019fe82abf28262109fbf202900413e7e0865888c9e3f5215ee02078a60be33e4bed7e8f9578b9e57df9557e4f1f925aaf936858f9eace300989f16403cf80579f91900004409834b08f9e98ef7e44402244d0b07e872609f2d16575fc61226042824841083b9f8912490222245b40f12420b349a3f8ce97789f2d7f44cdfab91b47f3872df281f46a9fdda5bbcc64c5f811050983f2c1328603e4225177900812f7e4a4303e5a59de4b9fa94cb3192d7ea59e368ff9908c8404b1f908b0a996aef1efe5c207c2931de0109821180000000a18b7007780000000442412104ba07783adfa801bbc403a9fea827a02460011d2fc8a22f404b00283c8ad210450743f169e94b6896445a42014fd4018073bfd57ab4b503c421642ad2c1de20722e9111104b05464a9fb8b1a2652370250ff49828fc6a49dfa613a18eafa81f44c1085a9a04c2878f535024cff5323248fc9217c25f29cfc913f72ca405f2988f90347c48da980ddc2ddea481f9718034df860eee47e0f91c7ebb1a95f8be0d27e1e612c8a272ca885ea85e944423afc04823afc156fcb1a416a690469f8833e119289248045c627ca1197e399f82bddc802be8c81187e481cafd5e1651c8fd5e599f587bc6ef73922cfd5e4708c84044df8b0083ba30c3c003e17200893f1c4fc8230a1396af12329046420226fc20ef210f7e2593190e7ea5c668fe87c5f3e3162870af1c2ff9e4b2a30b24637ca4a9fd0f85a31c0fc9097c029f8df7ea63218fdce4ee5ce48f9c85bf258ee0053f0003e1ce010a7e379fa918843f160c0289e858f9ea0597fe96415f91f8cb89f274411fab8df578647da3fa3cc1e94757e850e036abc306f953f918eeee21e02c7dcfc1f9be40df8dd7e35dfbb87fbf3813be3f9f970104407dbf1b8fc029f8081f4fc029f8202f815f3be0d7e0f8f97e36df8d67e03e17c6f91f07c3f3828c2831074369f9c206484903e838040f77e1a8007118301460f67e365f884e083d5f861d0a0dc41c4634b181e8ff4af0da463a1e4fc8b084c22c0930e8c61d0565ffa018ca01e2fc3004c45791125882355f95c351f808c77e5857a8115e412caaf2cb3dcb8e18cfd5ea58010fcaf146201df8b0a15e5805194678b2062cf25c070e840c0033f5d0010fce0af20125003bf20057908b0159e580818382b3f4040ce00490067fa0a004cfa62d0f84ae9600cf204fc996055e445f83012fcb8a62f442bd4a6177fef841df9017e00097e591d52bc0cf7e083c410a62dc1c01b2ff2bc59e5458322130af8b25748dbf220fc957a9067e401f85815790f7e0dc4021fa62f442bd4298b7c469f9578415f8ff7e00087e592eb3d4b3cff57802214dca83b9f97ae578b3ca8b065c48b0981e5dc98b3bed7e0fe1f25748cbf230fc21cfc9578823f1fcfca0c8a5997fde1d2e2cee4e98025405b4283266b3d74cbfd5e00b14d4e19109104822a2c3d14583263cf90d7e167957d578aee16127fde171674b9301f6fc2cf282da3aa639cb88167059e25825434c7bc0f57e50c5a862ce805c74c8afebe51713b90767e58a9acf0eafd12725976889957828e0ddcfaa4cee4e45c59212bf07ca0f47e55e59faaf3ff55ea582499eaf14582bc9740493abdc5dc9392c391ffbc5ddce5919e12ef9fde15e2cf2a5880957b3c503cb1505792e80b102bc95d00efcaf2c33d5e519e71dc5c9392c37df9cb80077e019e729274c5b84ae96795e26a18578092492493a0067e28cf39ce1b92492492ba0e0000cfd9e418cfdce739ce7739dce3abc924925c957d33c49c9672e995e7f8224924955783059e1448e8a648ea9f2caf7be39c96d10af50432d106016423aa43002d02a3966abc54418b0992c021f6bfaaaf3496ba270c2def3a583ecff791ce70c9d30042a0897a283266b3d49d5e1111112127412115160f42832606fa1f0b3cabeabc8a8e805d5e2e7bc77233c5933eecf578b6792a3a038b8a39602eaf67b4283261a002c2bc95342ccf578a0300b82d678a03d773a8e00659fa4b506f3ff555e679317aa5815e98496155e2f549372caabccf87aa580af50102496af258215e0b190484240496001063a13e59e4ef88070020c3825797417cf7caf0600a0ee0187f26591d52bc595012ff498bd2585578bd52c4b4a2da283261a44aee03e02f95e20a6e2dd5e9800b123aa5a6a0300f92604425100400380100062af164188160448911124e8b3c4cbfd43a5a81fd4c00b54ce089600a332de2658af8d6de39a6d2c486f8a3087c029f9d406f92f9c2bcefadfd29f2abc5bdbc925705ef2bc285bc09600e15e01f09f5d2bc180a079016f2657c24e96de067b80249d32c93a565fe433c8a599ee994043f257e88f9ef522c17bc2bca2401df90962bcbe82832606dbd9faaaf0ab480f1085a803417c4c4607c8dbc724e98b204ae900cf57dbd311655e06a62d40f91f3c2f82c180a0b4627ede98b7d1ede4dc24ea8b3d5e4c20c80f804dfe85f0df0041f9412de0368f9e07d3523e4eb8579b28b62be595e0d881a9859019f200921007bf009268c67496417eb12a585791fd25955e5e92ae592af1d52c15ef78040925abc96140385784b674956c1802a62c6c0b79300d80493a6592bacbfc867952c6d3285fd4c5ed52cf7aabc97a4b28d7f34b6a2da2832601b2b4842d4d01e2c2303ea59185f521190804f88892501131cb7254d7219e5484236016448ea969a848d058300800584ae9362d4196092492495d19e00f8569085903ea8b792f55e01100061500010904b3084081162cf4b304f838b03cf9e0f32d020cb1a511a4d1fcc36840191008410410045a40210cc07c5800c8012ef84433f1219817695980804908881249088880d2032500916d stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2:=rdLv WT 1024 512 [] 0x1048f8c8a95e47a97722429d4822fa4c3a39c84c85585f22093ed0bf19908ee878b60ef04289b61f64130294c9045f3c8fed0bf191ef20111fb651e3a03bda90bd20a3469e43a6294d0a9c5d8d1a0bed11f43563ec0419f35c66402671a78be43696f21d2f0f23fb42fc64778007c6f24279377c224cc1ca4ec6454af23d4bb242978930e8e72132136d0bf19908ee878b60ef04289b61f4261327d1e47f685f8c8f790088fde174547d958973069f321140f72b5413d41f953a0bd0fa4d12dda17e32825b4041cb35c664026703f11a797c86d2d43ec87447d23c226cca14ad213116b0f16a85126e41363c9045f3c8fed0bf191ee022e623e5a9d05b07b95aa09ec0fca9c45e8d1a0bc26896cd0bf194111ea020cf9aa320253903ee5b87e90eb8f64117da1ee032a5d9e47f685f8c8f70008bf9e63f31fc3e63f743bc05c4ab80fcd07a93fb8bc1bf4389d32213f9d93a3b9bb909b0f98fb4ff1fda1de026a5ba421f33f1de11364bac7e41299732852b884c44e907e3331dc379104bed0be32e2da547b00bf96c17c0e25d906fcae9d1ee46a5703f92893e8a70279c3d87741897c59e3e87e90497d0f174e512790625cb824bc207dcb58075c7b0fcc7790044e291a5a2bce5127c8312e72704c13841b7979e112ac84c45ac3c5aa8a693a21cf31f12741350c2af115c5663eb0a8cba0110ccdc1db1dd547d3331dd0745a906acb64517c96c04b62bb1f8d3c7ed0fcda3f343dc802ca7a87723a977228b2ad15c7e0be688f2f645c65e1147b8154bed0ee0222b895c5f2271e69262fcd6c7d8b798be951f855c6e9b98f702095ed0f701f16d4931fa2de62f40d465d1547ba088bd651ee047d90ee2f15679e225cf298bc2cb1f64214b3a4de113b24214b372241e3926e63f9147baa8f792097c2be2b8fdc7ef51fa42113b01e593948cc85e49874718084ca71d3316c03072f086d65a9147b8104be168b34994be0bec878fa07ec2527fb644f05f02897c6be3f343de40262674a808257687b011db2812f81e2b8447d151db0292f65b25d008257b43de402629498dcc057687b011db2812f81e2b8447d151db0992f41625e4902cad69f314e3731fc8a3ed547d8104bed0f72012b41e2b8447d15b16a2e63e86f3731fc8a3ed547d8104bed0f6023b8edc7eb853cbe951f402fe5d06f03897a41bf2da747d0ef2352f81e2b8447e10a96cb23f0205e343dc05c5ac029e5f11c4b614e97103a07c86ac7f324da6b80aa4fb43bc07c55f947f13d4bb485a39cc878db48949f30ca26d80aa4fb43dd80363a605527da1ee0222dac911d0588a9c5b8d18fe93697c791be03e2bc84c45743c5706f42892f90488ed43c5b88651378f23bec3dc0445d81d0422320129c0f15b20a96b818bb587db24e214e04f137818b6d87b808e454964025381e2764152d703176022c6f325aa6e230cca7b534b2e8585e5b191f8b6240795669622ba1e2d924ca273587b34b113a43232d6492e8215001a595c41932ce4920224905afc5d3051167c12b8fabafe2d70ac5f15b8f7910f88f300b497c2863b8081d1e42a421433a98d3e36641223a925a4b48d1a0b58b44b580833e63c640446790da55c749e36a32216f39c4e547926b5612b44268d1d76a22e9a17e330f1dcd0bf194289ce8222b83bc3c5d82545e8ca3827d06ac7f21b4af1d1d7ca3f91ea5b9214b3411a39c3d84c0a4f5687780eca0eeb517722689ab02094f190111ce43696b90ed8f53c8fed0bf191de022e683aed457c875c7ab43bc8022fe248d045f49da39c5fc7739449f20c4b981c1304623563fa4da5f343bc07c56c02de55f947f489ea72c08257a42d1ce643c6da44a4f806513f343b808db04097c223d8a8db814977b23d808257b43de40363ac5cc798104af687bc805c758bf88ac81d0527090a98ed291b6071b39f815316b601c5ce9a48248f05a91e3a3bca149ca88293b97c98f600bfa0ccc08fb818bb938aaa098bd291b607029f41bd8586232700720da648c2cdc32b09cf4444393d271df9e8120a5d7ca09b2a98bb63814f8186cc94dd3220cbb87f13eba762eac2611a9265d118e909516aba827602ee5958087b2384a7
theorem stop_l_6_2:LV stop_T 6 stop_d_6_2:=mkL stop_x_5 stop_d_6_2 256 2048 6451 447 0x7785f2b1a4c7eeda3e3adde7bfdd25bf2d6b123cb0028c21d1ed822cac8b8cac8f03e1e35654651e1b2462b3bd51f5a8b0ad19253f1dc15f3be15c3f00dff57183b68f47581f13e925fab77e3bc2f8df3dff1bb88490fc3637caf961de565478772467e6c1175942c411f556fc6ff9584723c16e00eee29d7e37fc91f2be200048afc1ddb3bee5dcafa447e4d65c0f95f78cafb921bf3bbbb800484fc000000a26d5e2db578b6d5e47812c49b15e479b482fc6bf8b0a24f8d7f478b02f8df4df577891e27c490d7fa3e092eaf9c7a407e47c9767ce3d458d7f4657c81f246ef820c3e1afe2c11172be35fd1fbf3be5778067c586bfe1fcbf1b8e5cefddf47cfc42f973bf77cbbacfa3d7e7573188807cb177921165d1dbf1aff47eafa397ea0b00d903e4e5447c6028f0d81f13f57d1c3f05f1be35fecfbb8b010dff11bbf013e37c54781dc9be11abf365037fc4b47eb1bfed89f5002dc01dc9bed8dff43e5dc733eb7d19bf705f2e57cefa9f7723e28c9f9ddddc0002307e000000286bfb82b287359288bdf96c35fca3b8039d586bf8708b9f8db8822222256b36cf2bf567815f00da99f01b987a1dfe7c60c6843e0d7f468adfa5f14f81f0f63017c1c314f835fd18d57842c68a1fadf1afecc382277e406fcfebf0d6f911afe7302c7c91afed2819093a500d80066b61b958242205f2121228d6c3107aca2d70048f95f43c000899f83b9db7744afcad70f703eeee448fdb7210122b35b0d993c8fc9927e17c0028fd9f1b513f57f4230f4b19b982be4433e08919aaf00ef82084237d113f007c38ef82d23007a043f183031eabc318f60f8d7f440fcb981be97d4f917c0c8d7fd13f1955967e3043efc1ddb02b0f47d0f3f11a1d7e77736f27d0dbf0bf5bc9f72869fb6f1c5f49f0cae8c861f86d41e8d80cb66a80c36b0283d00360196f4a1cac2db8d61e57fad07c4360856e395fc907be5584ed9efa167e1a30be855fab90a3f0c78c84df9d8fa127e0b4a064904bbf3aa06ad400845feb6a0602107fad958281b00cb61a1d5819acd6c3288809159ad86d2422206b030368c1a9a17e37c01ef859f0839f8ee3b7c5b78c17c6f99f03df0835f9013f0a843e1f07e1a17e1e808fc60c0c7aaf0c6947acf1adf01063f1bcbf581c08ee025f107c105bf177c023e16fa2f8de1f0b8bc7aa7db414fc30be0ad424457ad8634a11102e40d6186ca0ade310be4be73e104bf1babe38e0d7c1fc7e28faef8427dc4377745f067c9110084acd6c36955b9dc0f18821f9b5656c638007edf877256e2ee3687c3144404821f4d87ade638eee0ddad9dc019cb7aa73f4fc36c41108440be488255a2b03359ad87a4a5f425560061ad9561ae9594016bb600c8dec635fd03bf2e960f47f8d7f2a59033f2a1807eb8c2e6c03082574b281848811a515ed844c10444848403e48d2837fce9b0ca22e40d0003e25110120b4d863eb62c50022c4508800c020116d2658c3eebe9adf91e8b5fabd33649908449202f80c4be5a22c7e88df8088401908f10797cb52a3f2417e22b7e889f801f2ce064ea80c2537e901f8d2494be42f937f1153f442fc5b64dfc02dc1932004160c4b136a5f11e8a5fabda8f2d932d5a00a287eaf479d26ad0432d10616a0e03ebbe032527e8fdfa277fa35fc0be250ff0f800995f91f0d458e47c3d70a0a5c7e5dc361bb92f450009b0181022daa0c490742b7a0a5fbd758f6c5783d63db006685f4c8fcb3d4fc903e5aa025f971131bf023e18b2bea7ca01347e7383d23c3001287fae478df43e169647d2f8a061c1e07e2c408f00168fbc993f4beba7bc9647dc9347e4e9f79317e47c7773df0e3e707dbf1b8fce00484fc07772df0c3ee233c08c1f82858cf0bee495fbbea2edfea1f7ee5ddf4a2fd1f3f13e1a1e7eadfd45868f74a0fd1ebf3a1d7e35fcb508f1fb78f725ea4f7e71e360f46c019a025f95ff380fa4e7e2edf85d3f0bd0205f0b624e8200600e10205f0b6592740506043e3f521d100c02d32bfe174fc738049afd1dbf061505a5ab3cb019ad8241683a1f960335b044b77d5030e02042c122292f400a3a7e4dfdc6f92e655f81f1be5e7c8ea83034a0fd02701b3a7027386df472fc2435341505b40796030d206022459d141061511a2c190b403e8f00541a7aa11e70635411e200408b689830d08f0db12b44185a92da17d8f937f41efcf4bf6cca3f52be17b7d073f03e13e67c1df53e20f838fa387e20d7e40cfc2a0b8b2a7383090f9604134903f291eee5dc2ecfa377e831f9c27e706059f46cfcd367706fa6c02472045b5b3818040f38eeee7fefe978f6c0905b5b2da0796030d99fe19b00f901937e2580cfa1f2a7c1b21f7ef7c0704f91ea7cadfd0f3f7be024e5811e15e2c4fa3dcf7f86bfa1d7ee7cbf7871ed95dc2077c6be2242e5f967036a1c40105cbf072d85fbc706ce7bfc580dff6ddddce2cf7fa0c7f8f24853bb80e01b03eaf1d5bf8d7f0091ea2ccf833d8f8027c8f43e595bfb5f0272c09478d7f1627cb94786bfb1f2d435f6f1e2ee16057c63e394cf2028201b2d59e0e5b0b3829c6bf8b04bed85ddce2c6bf99f6f1e70aee00770171afe39b210616a4b6a8321340233c6f9e87e17d744fbb3d467ce706d2be22adfc90d46ab7f39ce0c38827c3a35fd418920ea99e400491a06d59ed80c367dbd0506106afe92119e7770036283d0360196f41df13f47d5e07d742fabcc93f511fabe738df33e6be147c3d56fe24a87be3915e06f99f35f701846bfe833e87cb674904eee083e001c1c17eee0073e1c039f06cb95f057436283d6c065b34280102d8185382ee2036b7ddc37243edea832092412a0033f2003ad80f40033f6c065c841d014dfb60cb7a2832ed9a2840d83d1b15e71dc1ddc7007079ffc2fab7f258733fdc35fc4b2d5106c2d667f9d0b0a02003866d427d8f8698ae81f1626be1a91e98b0940f85f1bf37c3716ad7c8b72524f96daf86744ed7c33a07c4e7cac9f2edb9f0d985803e34dfabc2f91f43f27d32dc34dfb9df8bea9a3c6c91e267de43e03ed7e4f85068f00da5f73f37c190df237fc2f8ee37db0cb507992e77e2f921f578a0e38ef9c52fabcdab06130be5c9bf837c8f80b6c9bf9703fad7c2c9bfea6ee4dfc4fb1f6df58fbb95e07cebb81f57264785f2e4dfc58df5782659d7481f51be496ee4dfd5e27cea27c00b364dcb6a6e2dd5e9868b0aaf20b1b23c0fabc27c6f8b05f78304480156fc9228d16506ffb6052611f105b70410244482801806ff8b800ce094100be440cb940121b0d28e4202412216c41004104418090e812640220c2c2420e8050b0082d2818492048455bf244968a17a01f4796a05f4796a723cb523c05f22450e5b410581002adfa3c050c2c0f806c11e5b4a0839608f0040156fca82d044055bf2d40c401492d18d7f68b8f4b4f79e2c5fcf69651229836047852619f1088cc6d8f90b1886c4308d802490b0007de3a4b517adf0cd83f2c8bce98ce7c966b7be07d4b8d40457905f17a0f9317ca844790365c9f8ca085e2c07bd5e585edd1f2751f39aca11cc037181f1afe1eff47c17c13fcf3951f249d47ce6b29017c888e61b1781fcc4f9c928564cdf1cb6ce321882ac03f37c0e402f937c6c4f90ae31b1be4d7bfac942f81e718d73f770c8bddd9866b5f89f0df53e9a81f2c2f23d317e91788f8af8935f03e17ccfb9f17252c5ee57d27fbdf1179d511791f115e467c09c105e59cf7f884abd1e2be17966d5e5ab605dbc0872d82ca73dfe2c88f79146ddc59efff7abcb0bc8ee0124d81179d0be390be3b86ca4882cf0d8bd40fe90be22f5027c0df2be0d9dceaf0eefbded948f7bc9651b24796094eb6720587451980b36578b30b0e946ba4d5a5924828c017c8ac0557e9cb255e74510af1b5d2bc05f0532e857bde494257961b2beb6011e992b51e67abc497aaf503560049007c892493a2d8710010926809b00920090680c622012440557e534096c894b024900315b220495009588215022ffe391060 stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3:=rdLv WT 1024 512 [] 0x587b7139978c21976d30788dfc941c9e683e95e09517639c126f4b02bcba231ca68da33c61c7e8ac53ce45fe2b8be41894e12a2d57605a9c725f20c4998d18fe6d1ee0b92bd830e4b8c4a4fbc477e4a8bd608ef62ec0ed10c4a6f1e477808fe611ef0b1670111761dd8e810a68159e4e774114e650b17cda3df56e4af1231cb7199cc9f23c4b684a8b72ec0c7b0047b8116376062d8962d40477548fb20a96b818bb3354964a803b1867a08c723268624d9b4e640c995612a2e8092e5d821808bf1f8917656b00464ccb4913a9cc02191b2a0cc80c999c049312a18cb0c999601d27843265718f8fa43232d525d0526161ed8e417371abec5d2206c9b645b97990e3b9320d0750495595d02e231d9c8256062cd807155a30223d9054ab818b68131edc82786bcabcbc463f936c8b32bb1ecc83698e4133731dc7b70fa8aea865d6398fc646379b961ed8e3133e2c3bb87d6b71ed50d08ce7607545e875c6f8c195b97c245795e010f9cb99e8ab40a19ae0103be9ba1871fa63914335d14e3be28c7f10adc978c90392f6b3b16e2b717ed6622ec2a2865d89ea5d9a7457a02865d9cd283946402b72dc43e3bc0450cab8087cbb0a8f764050cd701a4c4a8e05f1431ee0207b1ec17c50c7d90388bc8a8fd611cd30588adc774921f2b88233ea4292e698244411b1ad2241e995ae8187a9304971ba3a50e5795f8296c4c672f10a0fa3b10dc7d33e96be23be48297840953f3d342f8c8af4531df8c662fbc477c9417859e3b87e09f93213816896a86d2ac3d8ea0b785052e90a0e5b0482973f28b1d43a3b93fb8b52eb1f504a6599214478bb456a0c4b3098029f03d77cc0f4418966120a5e3be507c0e7829742f94d370acc7b2a3052b5abc7b1317cbb0de4752dca2c14b64671ec88662ecb8c14bc0fd13e62f482965c98514b380e1caf1d3315a60e0a5e2838ee43f217612296d64194f507ec2527fb4149d0fdf23bd67c14be344d978451eeab62ec8a3dd547f1db8fb14f1fa4712f6747b35116ab23eba05c4829e5e9a74a9b10edc7c494149db085f7ca09b40c5b58436054e098b6558127e508630c3260a8622c4f31aacbc462b93cc8972f00415b9ba28635c81c7be298295b43b2c32eccc4f2df12c46365c6165cb224c40a980d1a0ba16897886d2b43f0e90bb1c8bf147415e4367a5e489c5927147416e421b11f07163bc8889567a3f1bd98b32cb112e87c2968113d2147709118f8b0896da1dc047e711ec837e5e9d1d9a8f8e2c7a17c88fc223e8a8fae81746712d9d7a5d20dbcbc30896dc9a4e1147baa8fe44f1fa44e72f8e2c7d0de2912f8445f891f8c2c65e0ac5d0f843f187e720bc30f484fa162396643d323398722fc51d05790d8296df3228398843623245d22834244e72f4e2c7b0de29131f2e052b88763dd85867a7e094149dfc9947d1c3f65d4eccc4ecb1d85eb8c3c14da16188c3f69c308e30b484722fc51d05790d88c75720950de29131f2c71ea9145ac0197641c432db6a45033d43563ed0467d079a4b8eb05a90fc011cb278650da718a1c7f48744a5e9a0d1a0b50fba23f4441e5b8cf8ed1cb1de022d399e320223390da5587d1d1be49642dda17e322de4bf0fcc5f1e47f685f8c8ef01f1762df2a5e1e47f685f8c8ef0110ab9e6d4e82ac3bdaa096d2a711371a34175d1f17c91083cee685f8ca088d38cff8b9808b4e6b866402678469e4f90da5ac77c5b892c85db42fc6402de84b242d13522de62f6547d157112d7c3f07d23b1de04127a4f3c88a26332119c0fe5ca63d8b2c7714b112ccb4d1e356457e23d07bd1e3520b521ae19412bd2151cb35c04123e327ee56c8cce5ba4828f549a1444e919911e44a56ac2761b45b4058fa48072744268d1ea1dd047bda90be4843967e685f1919e2dfe2be03f07744b317d2a3f1055cb63331bc2f91049f685f8c9bc79c88d47049342f8c8de53f17f4a3dc5bcc5f2578fc9563db0ec7dbf98ef22093ed0bf19918eb2578fe225595b41115e878b74289372c3711f08f1af9b52121b9b98a62da1e2d44a3e27943c5d64890a29843c5a8144b3ccd283240e63331dd0424b6909f4f40fc87b1789d21e796992088ee07f2878fa07f25127d14cc4f788f72c911f01de1e2ec126513d482a0683b8776a825a9538bb1a3417b22689d417d0744ee441ab35c650495c867cb380882678c8094e43696f21d2e8f23fb42fc647780f8bb16f1dc04127b213c9bbe1126720139448297
theorem stop_l_6_3:LV stop_T 6 stop_d_6_3:=mkL stop_x_5 stop_d_6_3 256 2048 6416 589 0xa0036196cd0140fd0580efe02bf30fe80efe023f06d5f009fa6806fcae7fe00bf1fd7e5fcbf0c3cf67001f8bc808fe01bf25ffcb6a2fce033f25ffcb6a4c067e5ff3f07edf845ecc1882f580afcbffc047e45e543f4fc217e620ca2f02601bf2de656dfebf335786d58119fc6731fe3f56ccc5e1198a2f4017e7e5fbf57e9ebf47e2003f17924047932ffdf9fff7f0fd415e9ac027eff5fbf77ed8a57f3005f9f57efcdf93001fbfc7efd9f907d1f8bc57fefc9ff3f1f37eaf7fafc05ffc05ea1fe3f578457e54fe9f9cc5e5ffc1f07e20bf310657f4fc5e0924b7f2fdfabf3defd32bf47e1fdbf7f0fcfedf95efddfbfa7efe5fbf37e7adfbf67e208bf81fb3f0fe1f8bc111fa6fddf821fb3f578437e0eff05e4cb3f57e4dfdf9bf1792996afd1f932c4dfc77f8bd32c4dfc5e99e97e53f37eaf3d0fc00062bf8007e0002cc40f7f0743f9218c3f07e45e00c11973025105e220c5179207dcfc3510441f6bf2446ca82362208811080820108580004403080d283f27e45fc03f07e45e003f27e0007e2fc3510477f86179411dfe1802f0d12ff11f83f11784410a0f405044178694bff87e0fc80bc1945e4d83ec7e48a840045b032900d5a64047defc81117defc8004400282c06131f73f104a000c263ed7e501b3090403249fc1f63f003ee7e07d4fc00fb5f800a064c7d8fc4440411f63f20418222422ca03242c140c5bbc825f4bf10a001937787d4fc455f43f0182303bc7cefc161632c84fadf8203ea7e417ccfc18048f517d2fd1efa1f8f9df9619ef99f8088216004010249a223205858cb0f95f80493450b0000408800212480401124844822083440353a48a912c0064d7c6fce653e27e1e62f06a2f2d1fa517a479f1bf5f7dbc9f23f2df13f3ef52df23f7c2ff43bfc015b68225fe7c4fc07c6fc7c6fcb62575f1bf361ebe27eaf85f800180bcc00c8682c220212411418035801a0d86510acd6c304a216346698120220251a132882080b041d0a40e601507c0fcc668cc34c95a462d4cbaae33df7e5578f7f04468319748c1a918446e618d01578888d50c6b30a3de7fa2bf30ca26306e61f3c73694af39882480208882248088d28015ed0f45fb3009221e83f10090021e4bf009221e43f2b63004661923e07fb1882a6e603176328079b5436955e55a07bcfd99f03f00046737beff41d43f007b0fc00057a92316634b1950857957bcfcabc11020909008248443c77e22209249089021020680abc4841a02af1d0024a2045a16045ee3f0c5b143d500064c1089aa0c1578900d0a23bf7fa5937f7bafc265082da09a8488f75f903442f65fbdb7e9a9601ee3f0e13f0350845b54f6df860aba57e0f61fe92af11a13d97eef9fabddebf3bc7e3da7e4bbb7e2dbba7e109043b97e2217b4fc194af6c3b87e03a1214f65f86457b4a5aaf28f61feabce96c80031498dba17e1aeb32bcbd77e18abc57aeff34ca07aefcaf680c65034c031941a6a07bf8820108b001941600c04234248b00ba8f1164080248e03f20aafc20a8d6654c24624da1efe16123045b9865cc48c3598587a2ff4af3ce7ef51f9398bd67e9ab30de6bf2f11fbd57ef11f91110f51f926603cc7e20306328b30602998b0de5bf5784fc7bfe6f4dfbc27e2585ccb07301e53f11242194640c2f05f893d27ecc9deb99647a4ff30b43c07e500f4816222ec6a22f401de0002bcefdf84902496acdaa0cf541608481e43f108489078efc110ebc97ea0266006205732a007a23219a9b9864957a2ff55e0e800774fd4118802d0a01924000902f41fe80001dcbf001013cf7e400002300001dc3f00000003b57e0020300c60009f7e004f39f9e6bfcc0441da3f0000f31f9498c8599630c14e6f2dfe80833b37e002f29fe605003249202d0a019792fc92105e43f2422420849080bc77e41d022c0a32581400c800557e488874a3240e92bcb4a03d00000002abf00005df3f4ddebf76efcf19fbb67e4103b57e224878cfc433f3c17e178afde23f10768fc4bc37ef09fbb37ea0de0bf1e03f69dfbf5780b200090155f8443a00aafc14ef9f9debf032778fceedf9dd3f5d3b97e3b87eaf3b77e76cfc199f9d2ed5f86768fdd9bf0048248124e809601255e7495578802921e60014d02bc18052bc983116031883219889d2c648d756fdd7bf2ec9fbb17f9baa7e74cfd6b75afdd83f74cfdd7bfcc0752fcad9d73f03ac7f98aac2eb5f83a87e074afc8758ff32080816005d5bf3aa7f9801d1bf003a97e35800750fc01d200c24c74efdd33f1d1bf1744fcd83a57e5748fcb57ae80e8dfabc3a17ea3657830075d13f2e85f84e13f2af3a441740fdb092345588981241c07fa1ce3f73afce7dfad79b9b7e730fd6b73cfdcc3f73aff301cd3f0882d80b9c7e736ff3003977e00734fc156002000e65fb987e3977e11216ca7ffcb57ae80e5dfabc12d9d255b06a00e59f9993f6f1e15e34d7e662fdbc79983f520fdbdbf65efd67bf00e4df9202da8f232e7e4dc93f2e55f937f16b79fabc8b4c0cde9f865afd823f5baff46bf8e55f8324c0696e51f800402fc847b8f7ee11f8019a517a4c621f8e39fb837e05e9de5c6bf704fc5403937fa0718fdc0bf724fdb1bf0b3aaef716fc00724fc311649eb907e2dc53f700fc1003f3897edfdf81845b917fa5058610710fdbf3f05b907fa77aa847f1b7d7e5413f70efc22619fb867eba0b087ee3df8e39f9c6bf6c2fd40bf70efd83bf2d2df938a7e718fdb03f716fc970cfd833f714fdc4bf2807e5c43f160afdc3bf70cfdbcbf02d7dfa3035f7e4fafc001c2bf0b47f5d4fdc23f1c1bf3827ed6dfa7c7eba5f9a53f700fcb817ed69faa7f5d0fdc03f6fefc9edf9bf3f2df5fae77e2286b618bd2b2843567ed51f845b7c7e059cfc365aabf11eb35faa7ab1f3d5963f606fe316cadfb027fa235fd953f602fe329ddfeacc7ea5eb7b7e461b7b7e652fd803f2c9943f58cb6f4fd93bf5feff44c635fceab7a7ec99fafe7e9d9f916c95fafd7eb2df8d7f17e3f8d53abf3247e9d1f8591bf2416d4cb0186abbdbcbf6dcfdb6bfd26f7ede5f8006d8fda5bf1b9bf3707ede1f9bbbf26e7e0dadfb4a7e1b7bf6ecfcdd5f94dafc6dafdba3f77905b737e141b93f6e2fc26d4fce84dc1fb6f7e2ef2727ea28f2d0862d11200426dcfcdb5f86db1fb6b7e58b227ebedfa707ed28192426940f542db53f77ea88f152f40403697e5416020888da5fe8032afdb43f52d90bf6f1ed9df89bfb677e4d4fcb687e8d5b3bf6ccfdb33fd2ddeb1a697ec81fa677e08891a08030858029315231f7e024d85b2bf6c8fc1333fd08f0c6cafc8d58af08f242ad193647e5447c61b031e7ebe9fa3d993cefd4ca3f6acfc1a63f091ec75f80aedf8d8dff6aafc31c7eae9fb547e8f69afc31b7eae5fb78f6c6fda9bf26feaf0131bf2057e1b13f6c2fdadbf104f93f2503d28d8df860974bdbf23db03f6b4fc2bbda0bf2d7dfe84123ca691e1b4b3627e421051e0eaa3c008bbca3c6bcfdacbf6c2fdb03f696fda3bf0989f833f7ecedf946d7df835e7e01aebf6b8fc0d6dfb5a7ed29fb467e130bf067cfd9d3f0d65f86b0fdabbf14019ebf258656206c28b0158dff2607e3567ed55f8db3c7ece5f96992a8f2b87e2b2b547e8f0b1a7ebe5fa5f7eaddf85632fd7c3f8c91682b030d6c03517ed3df87c5f806a6fc335a93f6a0fda73f46ad49f8dffadd7635ac6a2fda83f38a3006ff81a7bf69cfce6c0a2e27e20d6799f8dff36d35fa3630fd7bbf762efd7b3fd1bfece1f9de556fcdb377ea5c2fc558fda63f66cfc37fd9abf0d4b77aa3d55bf06b61941bff591a10696fda53f0303487e3497e0690fc905834a48969f88492da3bf68cfc121119a3f2121228d6c32808dffac4ef114df7863337fbef0a5de22346ff86d1bff5808222423447e422adf9234a0dff23437fa05a2bf0da23f0211a1bf3a6c8a5d7e2ca84053efc37ab8fd6d419ebf241124418233c7e0c59f81b049a13f241104893427e4b4fcb211fa2d7de0d7de2d7459a0bf065a03f1633f7e33e7e2b3d7e0cf1f91e02d8abf05eafc0d8092492496d3f14a3f134282da2adf80672fd9b3f18a3f53cfdb1bfe35430404cd1f95666ff7de291ecedfb3a7e1b397ecd5f8bd626fd7a3f6c6ffa9d7e3482114cbf2937e16c55bf3357e3387ecddf86cd9fb357fac49faf37ea61f837fdb0055bf2a0b6945acd1f801bcc808b337e37fc3444092ce80005f79ff7e1ea8a59f9fe7e183317eda3e3acaf1937e28f16cb9f8ec93217e4b3327e58fbf4798ebf636fdb16af6c5812ce7e622fdb2bc904b32e7e058e3f24cc5f851edabd66bf620fc58acaaf4782c2c3dfb2c7eca9f915046cadf89eff02c61cfe30e187f2cc7ec35f88b307e16ac23c4cc1f92dd6b1132f7e123cb23618fd97bf652fd4d971ad7196a5973f6d1e167bfd1b277e5b2d7e7bfc15e2c616fd96bf64cfdd853f26350223d92bf2c35fd65bf612fd843f8d963f195bf2ca9fb1a7eec1dfb247e13277e652fd8cbf60cfd943f25b237ec9dfb267e72c95fb057e8d923f646fca207362c0ef5670b28f8eb3189251913f042b16b1bbd913f7 stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_4:=rdLv WT 1024 512 [] 0xda9a598e7d8b62eb1f482253395da2b546259aec134f81eb873e07a18a696ae10e79b9a163f2b41cbad031f8c5679fe7c67d8f79eea2f33cc7bcef2a32e73ac7bce71ecc55ce33d84cdf2f8a7c5b8d1a914f391f1f892365e2858fcc7ff2f0aec5ea9b514f32a8eb97671e3f0932cba3151cb72a31cf9b63bca7c44dc68d94bb0b35cbb0cfb2973666997c115d93e656d2d6ff642e6bf63f8e47f1cf8bf5b31f688e3f983b64f92d8af551fcf23fb42fc6477b004be12b291f636d97c1db17e4b607533cb6e3bc61d94a7b6d80a2cee11956dce5945ba96e645793e2272bb2f8999e4ce05d4b7197dcb5971a8be2a98bb01719ed9d81fa45e04c7b69536b8f65c63f0f5cf6cbe00918e7718ab53a42d2263edb4c7f228ef02a93e23fd15e24899736d31fc8a3bd56e4b5b69a8bb0154bdcfc2088df4921d4779458896d233bb29e603a95723f517a2237113a9ca6653e2296a2f8aa62f452c97cbc2cb1f402963c66e224457675803de4de240594e991fdcb98aba96e033b97cc26b2788a3bc8aabe66d86f234196e5537a9e6451ee416a2f8aa23179a7042e3593c4eac25b8070fa3b914770c38df53297d21e37c858e994ea3e3f09b3cb91241cbe515996c25ab2f1a17e323bdd477945c194f308d9967c90b8e0793240cbcd0be322bca0c85b85f751fcd963fb31c7be618fdcbf1fd9763ef2dc7f6598fe22293e4b633c8aa4fb42fc658579945f913909bb07bba8fe12295e212b29a7601d4cf09f4af4194bb768fe43129b412296d64194f507ec2527fb49e26a848a5b990653e81fb0949f0bfdac2f44a2ffb72546d80ab82770de9485d048a5b590653d41fb0949fed31360c9c13b03f329606e404b8266e960a3b8866e5a9147b8688b7320ca7d03f61293fda627bc47b66497851293e62ee09f82672527c026579dc62a915e90d228ef02a93e5ef568eb2aa3797608ff2f343f20d8895c08fb2743563fbf5b4be2a9e89bf28fe27a976643473bf482254582c68a5ae11eea3e4aa84657c798fc234779f05663d951a8b96c7b1744cab2f0c794539c1f94fa8bd223596ad0bf19552dcc01453b81f88aecbe6d1dcd0d45a8c190b90de4752dca2d45ab618f54435176c3d72e41f908fcbbb91dc6ed45a888dcb9299444f91e31ec84ee5d18514b380e1caf1871bc74d456a638ed43f217612296d64194f507ec2527fb544dae8ac7c2a38fb1d63e5ca265dc1188ba2b31f4a8d45e3638fcb563f0904e5f18f28a7383f29f117a3463eaf5a8bc54f1f888d65b342fc655447b2078fa419f2d4028a5b943ee5f0eb8ee3063db29c7f2a07cbe0f629eb5e5d87d517717c14f712e67e6a2f979c7b22a596c67f17f05602bd2cc6f3fb11571cea2e516c7d5e31f48a3bd5674b3819fcaf4b31bcfed45722d8fc472f19e429e3bb28c7dc718fe1f31f69fe3f91477aa8fed0ef01716714f352e71c63f883e65e86f23a96e5163d9c6a4ae7987767b517d1be3f3618f6222197571ac09ec1dd4b2e5f1ed8fac3d72f01f908fcbdb91dc6ed45b17b8fc42372e86a22dae65113e43b975a8be25f1f883c65d0d444dc89c04fc4b854ea0eea2532f8bcc7d2771178451eeaa3f8edc7d8a78fe23897d3a3d9aac97461452ce03872bc61c6f1d3115b051789b63f2638ee43f208fa0de44527c96c739154bed0be323b8edc7d8a78fe23897d3a3db0d4ae07ec2527c2ff6c0be591f9c3d87751897d823e87e22e976451ee6a22dcca2fc89c85f320b27503f61293fdae2783ba8c4bec11f5cba5d053c7b8df9ef9755131fca1f72ecb5e3dd45c45f0829eb2799147f3b459d829e5b8945ff6b89f28c4b9b17607d0945ff691c6d896e0578c4a5f076c5f92d8ac6cc8e1fb3d50316eb0f763943cf546d8ed937c9f1eecc9b2f84a6ce4ec592e63e48e8d73c437893acb9c0c5db1cd7e791aec76c9d9324cb59d988b741aecbb3323c9f1639894db30ecc9f163d876cdbc8b1e6766e2ed9bc44e4b1d8e82642173929b660a11a692868c778cf8fe232b69ce3917eb66827d837c678fa7917e32825ec13a9ea22a3b29ce7540ed9b660ae632d25139594e71c388aee85f8ca097b090654a9a17e32825ec216b75415b30c7976f11de4a2ffb41928464c13e9ae83297631293766484a938009704cdb29606b88ba62545832aa235cc6d2ae038723e30e37d83a64f504b6366aae2ea5d63f8822533cccd15e2517fdae27c8312e612a2f4c5d81f471293e428c4fa719f974c01177c466
theorem stop_l_6_4:LV stop_T 6 stop_d_6_4:=mkL stop_x_5 stop_d_6_4 256 2048 4056 1020 0x8d7f69cff86022d01178400420846829090d02f0a4923dfe85e1824d1031742f0c1048446cab4d8648c7fada47bf00002f48e7f235fe90015e548bf25b20c4096d480bdaa18d145e54215e56463f2d822040484844104448908929a15e0877e0820020600008800148b7e5828bc0d0eff01105e0480914ff530048b3466f900858012bfeb219fa7179fc587e5bcb08aefd32d0144c9d140fd148bafe2b3f2de11e20244147bf1600326fe62e3f17892265c5b7ea39fa3daf96808aafc0503f4500120df9162433f00d4b4cb215f81a8d7f211f9328c7f17d1e7de4c897e5b8fafd45bf24871f1fc887f221fc877f211f9f7a8a7ead822f800347a433f56ca25f81ec857f211f96510fd4918bf20dfa3f3f904fc6403f368fcfe413f0c827f201fa869fbcda968f241a07dead8affa83038f2af6a8b07a28b064c206f571fad955e58a01b01834b26fea23cb26539f08061651a1121fb67de5b0740507a40538bf012fc283a1f8b1512cd28200d28f092c9b1f97de5488cfdbb78482853d0a4326ff205f809b143d2db4d0fc2f5036c807f1fdf9f7ab7a8f1345a7f10df937f1917e8f021c807e4c7f7e9a844402044408111268896a001a60140c99101f889404cafc322fe47e7e8f287aa2fd2ffe1e82f0302578a80117df825e7e3a4fdb15fc47d7e008be8fafc34bafcea3ebf8f8fe2cbf838fdee3f4b8fcc83f0f0fca0717d1f37fd1edfc7a7f1e5f871e1fa4ffd3fff1ddfa0f80001c5f47ac57f4b6fc2b17c3f3f06dfa1c3f8ecfe3abf8defe303f22ff0ddfc5f2c347c5f22ff079f9f7ab7035fc367e3bfe3a3fb7963bfe39bfb79681afc3d868fc8bf960045f0cbffa9f51dfe008ecfc313527f86a4902268eff2ffe2f4737e37fc36a6ff804757e0fdf1d1f95b7f8e6fc040c7e8e6ff527f98dfe1c727e0928e4fd3171c5f92492492ba11c1f800cf4157e0a2201122cd84efe373f4d6de8d8fc08defc46a7e8c8fc0d634bf0848d0fd6f104232bfd5791b9f838dafe363f46b7faa4d1a9fc697e51a1f914b0fc59218cefe333f29099f957967958caff55eb191fdbc95794ec637f18df964abc74952096d084afd6fb7189fc617e5ac237ede3cb1bfe04617e1089fa09bf2303f07085fb6016055a003631fa06ff8018bf83efc3557e960c937f5160c5a0288060b508b354160c1a50643a281fa0a0d7f22fbf17a2fbf52ffe2f54c0868b21268103000a2f0343bfc2f2061b05e477f848062f3f17c5d7e1179f86342f8bcfc8d83d20368b1fa2ebf8b8fe2dbf454fdefa8344a2f45c7e1a297e573fe8b6fc3044efc725f88235ff4500de901b18b2fc32d8143d20020430a2037a280d80809a02830d0141e8a006c356804501b8b4fe0cbf17906a2f45a7e180d0d7f0bd43539fc2f5680365ffdc3fb1f28eff004597e18ea4ff0d492047477fab401b17e97ff0c844178103a40e26bf4427ead8bc897f8884417e0c5ea15e08507a00a0882f0d045b0809101f9020cb131f88b0fe2bbf3159f91161f8086c587e05e8aefc3201786a832124201d14360f4d865b34446fd159f90941ea802210d2217e2f5896fc6bfa207e40491a22abf2b7aa36065bd87efc0af0136133fe289efc62a3f0810f9f86d139f8865f90c3f0248d099ff0506c3237aa1c527f99fcc537e5ffc204537e40041149f885e87afc0450033bfe408080943c7e0ca0402d819628bf2ffe2f8a0fceae67f17a28bf0c805e1aa4507e2243d7e22f02090f1f9020ca022d80c2002f0b19fe1dbf36f69fa177f13dfc4e7e639f8687e5ffc5f135fc4c7eadc3a7e859f8617c4b7e855fab65ffc5f135f9131fa90a3f0c896fc5e426fcb641c447f0edf96e1d3f424fc4bffa243f0c1c7e1883cfcb605e7e21983cfda175f90329dff24480c2253f2d90001c4a7e0254d01b0196c057633fc497e171f96c80d207125f85a7e00e856f41436065b2024490488161f89015df912404d02b3f14190921009268155f8a0c807420311df92243f6e233f506bf80845f96da50e23bf1b024800cff5406c064b41115f90a8fcbefc467e6c5aa0c920537e22a0420fcb668287115f9b0a2fc0248d050d8196f4a5ffc5e18888fc8d90889021888fc1ab677fc4178b10dfb87f2ffe017a21bf0c8081005e1a52ffe1905ed28bc22204a9a06c3d6c0628c377e619bf85afdecbf41efe13bf84afc0bd109f97ff41e7e50bc5ffe4f884417e208bc9101f85780cbff81784327e106bf1c57ed2ffe03874fda52ffe0f40bc308bc88d28bffa1dbf87efcaf87cfcc317e829f9874fd422f022ffe43d7e42f0c878fd4061dbf2ffe874fc4397f0d5fc307e2f856fca412fc57c247e21cbf0854fc0dabf2113f41f7e4387e4347f0ddfa1a3f842fe0f3f0e1b3fd2ffe10d5fc347e0852fc066d1fb6053f0bff870d1fe8507a4219bf4327e862fc4307e2bd043f185efe173f0bcad17a16bf000366fc42c7e1e47f0bc3856fe153f852fd55f081fa143f254277e1915ed291099feabcbaaf6d095f84247e211bf844fe10bf006840ff480a1fc1f7e19b27eaf832fcc6bf09efc5e183afe0d3f82efd5e139fa925fedc1e7e5f13f21c1b7e424354311d1441d7e07a93fc0131f813bf20e3f20dbf0e0dbf096fd748c1a7e4bfc06477f86aa0cbf0061a220c3f0cea85e1c177eaaf094fcc167e4809220abfd050743603d0006cc147faa58d7f40efc15ed965c7860a3f50bd033f0cb19fc493fe09bf0e37f8effc8fe2f0c137e6c927f8487e1c6ff1dfeaf218aaf362fe093f0e093f2093f52123daaaf2049342c117e45fc820fc2242d974b57ea65804107eaf045b0a8f22ffa45e5207bf162f22ffa2f2da7f49fe43656784c0f7e37039fa84bfdd03f06c81efd5e2f81cfc3d57a869960f3245fcd648c5f0c2d8888060917f5ac1ea645fce7c065a715fd023f0602a22fe481a9b035fa053f1dff031fdbcb3ef52d035f87025f9256c0c7fef06ba816fd3816fcb2aaf70f54b4087e1ae8efe65cffb901bf04b910d741b17a027e17ff39812fe043f50f542ffe1e617b9cc36c0a7ea604bf661c087fadb83dbe11dfab5992e1812421680 stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_5:=rdLv WT 1024 362 [] 0x35fd45b135ecbc2072db4eb0fcea3bf5dcc50e79eb9a8bcd6f1ef5ac45e0c50eda7ccaba8bc9531f8529e570d0c74bb214da75874450e3ae9a21b4ad0fc3a71e23f10996da72860ca1cbe4cb1dc306a5e5f07489967b057261cb498b2d04d6748e88ba14b4289ad281d1174825f26b3d3446f1d117481e326b3aa52c779471f8afc90cb6d67412e2be57e23e358c7dd5f1f89ac90c9b37b1fa248ec9e15f31359b4a3e416ada492870469210e8b55cf54063d4ca8d29f8dfda8a64326082072cebf11dc3ea07d8099231e9c1c967e8cb08e7cb7020ca7b1c8bf8a62b8a0fc4ba0dea93f2f875c6f1832049d817c843e57ea98cf82f1ee4d4f7d39c87d4576a58efa8e3f17b8fc1246e5e08dd6fa7704a8d95621f1fa756fa4bd3cc01304702f91f49f1c9d597772a2ba4ec7e004b719b98a62743784f896e1ddf45ff68497a264be9da004a8d9bc31c93df11df92853ea583b82576a18b7a1317d4a83a73e063c7e260be9aa05093e32229c0878f63917f14c568e9c7ec13bcbbc941740092f1823f6954726f234fcab1d21741cb17e28e82bc15abb0460866e43c3507277017463cdcc5313be23be4a0cdcf45d7d2d8866e5984ae869d81be4dd45f2378fc8363f025b9cade9da8be4231f874864874c12fc6e808872cde191f91a2b9b4f2caa9438fd12ff97cda379a18f66d1be6863aa3f10da5587b1d10eb9dc86d2b43e8e8c1904950dda044e32bf116a826b2ccfbc6f4a7517486cf2b54ac8596081cb3ac63c7e0de123dd4fa5f105633749068f45b25f8fc1f31fc81f7d1cb9231fc50e3f97fc7f0e8943ee9c38f41583a21d73d004e3cad207dcaf0fc30682f83ae259f4dd45f13f8979cf81bf83741e4427f54b3b24cd44e9d7a0ad1d9d29e4cd44f1d791075335b8ad5571f903ee538e9a94e466b11e4eb911387a663f88e25f4e8ee5d66a838cafc45d389acb66978f7269597d3a379aa094ce311c4be9d1dcd46dc2e9388ee1d1dc9fc7b3ef1ee1564b93ef1bd29d44f28fa0ae52b208f15571ecc5c7e51b1f91a29c754570c190bc687f388f997c892f29c9fd45b1152c9e3fb517916c7c00f9979a17c47125e6a7255d27d05e87d18f517c023719b9a1bc4712af8a6b03f1da2b88e2573518e9363f917c5f96f8fe23a0ccee86897c51dc8be2fcb7c7f36f8f79271fda463ec8c86579da2bc4712bcd60534e45fe29897645f17e5be441f859fa25ca0c85b685f191bc4712fa747735092b83bbe8bfed217c756379b7c7db43c0be391f8c47d27d8f7249597a09d15e83e976204a8e534c1d12f4a42db42f8c8de23897d3a3b9aae95c43372cc360571c8fc623f08ba7279dca0ad1df517842372788cc1035847125e6a7256d27d05e8063c9d11c4abe2b8d4fc16897891dc8be2fcb7c7f36f8f7249395e768af11c4af353129c8be2fcb7d05d88e25f4e8ee6a12570777d1f6d0e22faa47e09592e4a7d27e947e720cdcf2109fc6fcf7d320f98fe40fbe8e3c918fe1d515d40fb95b1d1832392c8514e9caaae829ae80c79bac54189e683e97609517503974ed20e5c4d68c78fe208cfa98ba05f6a48747c45b2ef9b796da363f08da2e793a04e67a20dbd76cf2d131dc9a1e5b685f191bcfa2ffb4c5f788ef92a2f3047701174439e66
theorem stop_l_6_5:LV stop_T 6 stop_d_6_5:=mkL stop_x_5 stop_d_6_5 256 2048 4060 1164 0x3058cd97ee55fa6503947e2990000002403cc8bc0001a0b018a623989186b34c4d67e4af68661820b0000000000000006940580042080208423697e146800b2092448810445747789045744640b0b196000119868d73218431a1f888048969f9022c63011346bfacbf80d8bfe1806b30e6fcb77ed15fa6a2db4c178fe6942fd365e8a2258d6c5b40ad900501b985834a0b06cd87f255f96f08008432c4928fedea6de208e65834a0b00001a2adfa80b04b67e45e36763f2593f9d0fe73bfb79e753f962fcc3fa917f7f6fe74bf960fdb13b5f837cfc09d8fc9d6fe753f0e563f2f39d4fe55bf33a5fbfb7e24937e50001a08ab7ea04081606acff19d0fc31dff9aacff80dbf39df87b7f36dff7eacff22f80efc30eff25031fa80012c1a23f3ea423241f7c585109c8fc40696f0c97c7e4e37f291fc6d7f399f9659cafca66a4fc86703f1236a6032f8fe72bf0b77ac6b7e5c7389fcdf7e39848a723f2ca8805a4687e2e71bf8c37fd389f98cefd5e5a39c2fe703f569befccde7e9bafe333f52c1371fa30232bfd5783a2343f055bf2a0b6dbc590694058d579289fc627f36dfc627f9b644da7e54084a17e6c40d67279fcda7e49408020b682b03cc6ab28208234440496503600000d508bcb00000351cd97eb79f9365f860b75f91efe08d7f00f3dacc301e79a4e618dcc3079e0345e4e618dcc3e78694af0006dcc31200f3c012041010410a0d0d7f0bc4560d0a8c0448d7f0d59fe3361f863bff323bfd468acb1800b30c81a8f9e1af3c354d77e289f90f3e780f400005008aafc000015e69359fb3003d1190cd4dcc324acd67faaf67cf007989cf2588fc0248226abf168500c920004819aafc82d506c3237a1022f0226a3f00334df8094cf7e0ca100c0005e1a429a4fc10267bf21668bf0602f057efd98858c003017c4b7e57cfd985020af5fb3005e04468a0f42ace910d6500001a304477e6b1111249268140324d1ac80888259f820031115f9aca8c36108400c26648ad8480798141e8280f4140640124d2802f022683f0092103aa020863021780d192a09205e02cc0302bc6304b67e45e34a02f0cad8c001198651a4730322f0b30682a2b35b0db335f9564fc32663f17ab37f1836c60008cc3112b4bff82f508bc2234815a8ab35b0da040c64487afc8bc49202100c927f0878fc012d5f8267bf000937e028665bf8c8be1d3f0ac1fb3460c42f2cbe7e000e60e573f940fd6b672f5fcad7f27df98d339fad6565e3f954fe4ebf1339f86976fcd2ffe00cdebf685ffc3102b35b0daa1584c17f2e9f8003983972fd6b67ab1b3970fd0d5fad7335f85f0c9f9552fda132dfc7988599afc218bf0bc2a87ea9df8994fe62bf2a132dfc7331f8de996fc04307e2f208caa67f5900992fe63bf988fe61bf005e2accca7f325fc07f26f42f7e990fd6b98cfe63bf98cfe33aba9ff5315fcc47f0b9fcc37e63978fd309fad64c17e0028f419912a04c17e01019f803376ff55301f9cdfe565e3f0f3d3301fc2c7e4a1a5fbf6621a9ba7f2f9fcba7e2f952fe3938fc3cc25cbf50be543f544fe3936fc34bc7e18e5ebf4b87f9950adf8179594eff317a950bf119269fe7590612f9fcbd7e63978fc976fcd631cba7e52e5f872e1fa14bf5ac0cb995850fc480d178419954b77e190178d28bc29f7fad940254bfd17800f32249bf1287a1797ff12d9f861245fa50968fe573f950fd4dbf39a553f045e540398896afd41b31783966fe1abf532b5f994efc5e4514d3f1992d1f92cdf81299f81b97e21b3f964fc3d0bc17e1b3f962fccac7f987a2f21b3f204bf962fcbffcab7e4e6125b4b07e505f982421ca57e5ce57bf095cfc95afd2b1f92adf81b87e4937e18954fc886ca97e950fc4a77e17ca67f0a5f9252bf57a977e566d0bcad179b36efc86b9b645e2940a7f015f87989011f8650901b184664507291f884a37e231a58c4267fa578601271fec600333d56660f51b3030c7a2bc31a940fe4dbf6ce693afc1aca8049126feb0c0de71862493efcc9a7f5e615091f9b10e601a4cbf3730c267a8cceb29944fc893cfcd79846e11bf51285f96d984a07e0e4fbfdcc49e7e4037e1b6b0c49d7e44364e3f49b7e24d3f8d265f81081f9b6ab2b6b20c9f86211124844926fc9685ac9102110441008441044104911a16b25a241f9ac47bf31a4c3f35a846bf4987e191afe06ad63341a7eb58018f41986088808823a10ce9732830fc745ad188c7e0f305ae3116fc32a6719273111a0bbf016b04114fc0504654a0b3f92efcde904210801c967f069f9242732d964bbf24b3f032b3fc344bfe4abf0cc947e4bff73243a5b040926fc3050bc0d112833421925fe3a206924fc024882aff5558192157a0364f3d7532f9e9e90b9e0000000028c38bfe35ff9f1e6ff0cb3fcdaff014b0e2ff8d7f2c1967f8bc0119860888808a0000042b35b0daa560805841788980808250722f1a20513d2922fd32b41794345bc907e29a916e022d0045e5d05e06505e6a8622024d015788940841a039b stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6:=(stop_d_6_0 ++ (stop_d_6_1 ++ (stop_d_6_2 ++ (stop_d_6_3 ++ (stop_d_6_4 ++ stop_d_6_5)))))
theorem stop_l_6:LV stop_T 6 stop_d_6:=(LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 (LevelN_append stop_l_6_2 (LevelN_append stop_l_6_3 (LevelN_append stop_l_6_4 stop_l_6_5)))))
def stop_x_6:=toC16 stop_d_6
theorem stop_n_6:2922=stop_d_6.length:=by decide +kernel
def stop_d_7_0:=rdLv WT 1024 512 [] 0x10725bc245bd547bc047de047dc547de062eee51791fb17e58fc2ec64ea2f8c22f2f283d32f4c3c76a08b7c804c7ea0a48ec87eb06ccbd2318df607412f1ff1fac31379f26afc2e8696f2ce0720dd613192e7fe3b41fe847bc047dc547de062fdd23dc0e41ba1bd8a2f845e2fe43f86cc778ff8fec109bcee10be8af209ec9bb144fa442e5b86f353417c1f89a25f1e7453c047bb4d8fd3171ef2d63f883964bc6404af106f80d347706f011df41972af0be36e97682fc0279657877011fc1de3a0343f8f23f742fc6477808ef4031fdb4637f67c7f2038fe2431de7a3fb66c7ba7b8fe44f1f6d2e5a59d00e84f9e47f685f8c8f715f012fbc3ba92ce5f06f3934169e61ec877743934e0b467a938bf3eb1fda1be0342bd9a5a55d49c5f9f592877168de1e71fc80e2fc51c7b9e1a0afad1f8f23fb42fc646f80d0af10b4be0dcd29c3ce3f901c5f8a38f73c3416e1ec15b40d4e01f92a4b4eb0be4b92bc6ee8539ea0b6a0ef9782d17e2be42bb9a3bc344576a444b5f2d0b70de78e62f452c7c9698ef00f7d0de0bf123dcb45f8af90af668ef0d112f89152ed4f52f83798b6cb720b416c1fa1685f164b4b399d8bf233217ca68af168bf15f214f0d6129e30e2fc74e85b86f2d7317a60e3e580c7f1b58df56ba15e17b2169d6d0bf19a15e2d17e2be42bd9a3bc360578e45fe2d0be0de832b2dc3f04d0be1159697b0962ce0342fdfa5a5b902c6fae3d0af0e18fd21695e17c3488cbe1858cb4f63c8fed0bf191de0342f837d0b49f15f1ce43932f82f9334b70be1b62dc3f3c8fed0bf191de023f9c47b906fcbe0be49d2dc2f9ad0be0ef42d27c57c7990e4cbe0be4cd2ec2f8688bea91f4547e591f603e5a1df01717e711de41bf2fa93a53845a5cc547dba903d862d2dd61deebd2f542fb2f83f2148ef4f63c8fdd0bf191de0342f4b476888fb151fac23ee062f6c3bb9349e0fc3b63f9145f92d8f7551fcf23fb42fc647b808fe44f1f743832f83bd0b49f15f1e643932f8379334bb0de1a3f9947f12b8bf2271fb023faa47f088bf891fa2a3f9647f308ef17b1fb01fc4ce3f88ac5ffe8ef1c31fc4463f8c2c65f587b0fcc716e5516f01a17e2d1eb811fb151fb818bf587bb905f184bd3f0f237c06857885a579847bc0c57ac3bdc827ac212f8dde3f9145fea8fe5671fc32637d58c853c0685b924b4b721bf94b818b7587bb904f989343f082d26ec16b2ce01692fc2863bd1cc77903d0b720b49db06fa4b4d0f61a9a0b6d344b6b4d8ef96b1fc81972ae3b42da8063f912ce5b90eecad0f38fe40717e28e3bcf0d057d68fa791fda17e3237c0434af2038bf147416e1dc95a1a7d3346f868894f21e396ecd1be1a2a57905b659c90b43b41ac251e30f42de42d72ae1b029e41c96f09a18fa168ef21c997d9a3785f0db16e2d1ee43932fb34770be1a22e62a3edd041b480d0bb9c18fe21697d9a3b86f0d1eb811fb151fb818bf587bb945f0d9c7f3285ce7e085a5ee68de17c3504dd80a5b8b0e85f105a4dd85fe5f28abe5f2211cb6a1df97821695e1a824ec1772bc96e2fca6e85f105a4dd91a5f156c5f8a9a0be10b3978d0ef01413eca16a2d1de43932fb346f0be1a22dc223dc547bc0c5bb904e59c2ec4c62ff03de842e83b83a619b3e910864d4aa62eee19b2f4ad972bcc90cd9f907e3f105a4dd9419b3f20ec7e2364cbdd8f1dbb16823f2c63f9864cf3e5a1de02827d8a27a43bd0d8cba68778098b77209d6709ec20ae0e8ef851f641c96f0916f551ef011f7811f7151f78289f963ee97a66c3a8f6208b780a09fc87eb06ccbd10b4af0be1a826eca6e9b600a09fadd8fb64af97a46c193764ad9728d58ff21b4af8e8ef0f785152fa41c96f0916f011f7811f7151f764071cfd10724de023ee2a3ef03177638bbcf846ac7f90da55e3a025bbca3fc8f52d72428a9ed43457c723de88e82d709818fd343be8b13d808fb8a8fbc0c5fac3dd8e2ec419329e023de062dc04920856d567
theorem stop_l_7_0:LV stop_T 7 stop_d_7_0:=mkL stop_x_6 stop_d_7_0 256 4096 23763 0 0xe9f8dbd55917f507cb79cc755b09925b0072fc05d16135bc580096d4d7e6f90fbf23c98efeab60437ee3fa72abc0cdfeab6da3e5955e6c0c9feab6de3e5bdbc9578818bfd56db47ca8f02bc25b3a4ab60c00183f085f12ff563fa59fe3e2bc180284cd816f2601b512bbe58879f804016ce4c95d64fe433c12de2bbe583613000f2de4c87df84ae80cf7012be03cb7802f7ecf07a830d280c980236fe80247e6c00626a02b0c89a8906135069e80000aca01e06c0071f00015ae6992e8002b09f04d5f31c7c09a8fffcc15a623e789f5b7e9c2300027c1b200158a00ebe46001b02b500f04c7b7b80e433c376f16d893f4b6f96443afc1800494ceb69ea80d95716df2c4c360032ebe42580982b0d404b0026a40ac049572414c92bb7c9684ede7069e941b26a0cb8f904c58124092ba33c01f21d7f4011bf281e8000001c0001d7c00014000181304ba8c3111164428064024800be4089f20e8557a005cfca6de9b8a19324924a8680019e70ab613504f00f016bf02917a01e5908f0492495d00033ce504f0000f0163f0512c2610664ae859c65be09ad3f3127c26b58668c99608f9e47d4b93e4f54b08f9ec7d4b24f54b68778c6d7d4bd297aa58e69ab8eb96493191f52c83aa4046587790057c0b5c7910908092630412c400118144fee001460057d6f9d12b0744555830005007924e98b927258ef94d5c1c001c70e08f84be14f86be1cf80277e019e07a82049d316e49d25abcbc800cf7059aa4f20796a07f442be40f08659d079d24b07ab4842d4d1c594064c056a0f0e5e8012724e99649249d53910f2d71e4015800e2099616320560e49817a4298b224754a6001c385e84cb0095d22b16a0c702cad21162072111121212574878702b419c62de33460e82149819c6084920996474a48c08816296f262e45902574067abdc03e2603c00267e5784d5dbc12c988b2012bb1800ac39324b501f107f4dbde6a8fd107f07adfe6018927ab9b73bf9d028f8f3d19a7f9dfc625fc6d1457e989b3f47e85ebf083f823cea6751e8d317b9a3f441fc0f5bf664ba169ab30992ba51e732b199a5ff023d324b522517d97cbd107f07a9f8f7f00c489917a118b1effa332ff8bf8c43f8daa7b20982f533a494c160cc3f57e944ca82c8eaa65420982f533a494c0805c808044f92c29896681df7ecc95029b563022c92a146ff4801e97e180896ba2120221000448001950e2c8eac65a8221805907f4c059745a8331325748c4cc0a8e004366fc1977eaf14c16a260591d52981c842cf881f240484586a602d2060902c8ea90c16a047c9048342d741611f380062e9fc685fe907991967ee9fc619f8a93f11447e57fc4cdf862bfd0bc7e415afc3cc95ff09f7fae9fcf0ff2bffbd9147f38f8f9e92b9eba7f392bfe7cc070c05d3f81f0dcc305f257fc8f8ef9a2acc45e9261f03d0fc08a3f9995ff1327e2c8a3fe7a22acc2c23a5188b502121df7e198355de0459254afe965777b55e57c00cd0ecc95029b555e1b986146fc95ffd53d90062477d17c0b2ef83ceff31ae2c0088fc075fe6475c5c0ff20c45e7a32afe07f8c2bf1517e0062c457fc9610e380cc607fb823a4b5cc0164ae938c54651f8c23f00867305e95ff3a492bfe2ae17a57fc0c01112c349de7b5272cd025f0f7f00060b08ea92008410000cb6bbc5a8800160062580d57781167b2ae4b1057d988e8b0010f7f331437e260fc24b528fe00237caffe600824845f032c8ea9de01d2d74580662a0324a962660649900840223e0f0bf2ccb23a4ef5ec38111116acc9924050015bf2d983000e80870f98960005e9f812f7e0a19b40745f9200a1662d59908165660c0ef0582e96520f325d2cef18f12e7e490ee04a96c7823996158f0b159832c8ea9de114326fc5e5f810cbcc8eabbca88f7f0b0ac7802f4a0947f00efbf00332b18947f6657fc4b5f8496a51fc3dfc89042210e8f0961a4ef149cbd50442c3688304b1f802c23aa430002d1601f064ae9606d778a8830179e88e0dca3f84b2408a3feabbc0256ff51e2c92afa580f43a4fc006c9f80000254fc000020f00001405a40c088164754860b522c91224ae800f3f85e1f95d84a5f84960017306590754ef0049004586bb00f8b02845e8ec2196407c03bcc16092492bbd8213f5d16b9835c7880324fc2eefca00125ea8e5ea8808b344b503160c8bf0bb3f2bb0943f2c0081f04f80327788b04304b53bc1669f0df21c9027c3cc950298358c024efc347964ab865a907f24a62ca3f860c3e2a1c404888401267e20c29d5f210840b0da05df2c18952182d4019d992a05306b1806592ae1951666443160331501925a80be0c891d27788b282af80d3eccb0483fea6164a8e634f900a3f829b5630092bf28f24abe92092a1d298150e2117c9012220600923f00f85f11f2f312ca19bbc59ccbbc1907e1757e20489f8eca1f2c002920fe63e6609643bc42caee47924b20d98105f8cfbf0c7bf1747e97fc087d1e5e653e2523c8b23993bc4391ea1107c0244222cb7c3312c9de21c0b520fe2a1c8100f9693e4792d4cc080fd1e360fdde24679f8639f8b9bf2a0903f0423cb251fc9cbcc1a3c97c00251ff35779995ff11f7e51fc15fcc592af99538481f8b38761ce8f16e47737f3259cc96a7b03f7e0dfbf06bdfe78f16b8f164675f9dab323c18d7e1727ea1efe8f1608c3dfd2ffa3d30e7c7bf9799c4a1efe4591cc9de293963dfd45e80091088b3819e88cc4b53bc02d483f80587bfb4992d7326d778b58c880581efe251fce2a08af9cc2c800cd5de251fd995ff11e7e592af996a51fc29fcc8f7f16748af9600010f7f66aef08475f83b2ac7f32ca241fc665ea65907f6658a328627f333e8f00c4c4192498c18c7e1717e20471f81cff600a20fe70d30860a6a3be311350308114781162512f5483fe6420d28c5272f5417002440b30b23a5194380e892a39cc2a1c170c2cea99a3c6c1fadf18919c7e18b7e2e0fca8234fc02c1121ccc1ab181164957d271efe2f99c234fc403801d80a87e4964d3e0d7bfcc96b9f607afd71e2d730f7f5c78b2336fcec0c53f0b7bf50f7f179ba3ca5b31c0478b21400043dfc7b24784000000000008cc000ea0620005b9f808883fd202f813e1803d81be016a9f39c00503d0000005b5f80010d7e0000201800a45e80000b63f01100a0d3d380000000000218fc0000a0d3d3d80013e00000005adf8010b7e0000522f4e00000000003d800008023a0be4b500cd3cfeba23eef02c092e96e40840214ff483d4019a13bc8042208b50c0be24b09de4b0a0316b9960c4404425a84f86649613bc960481087003a4ef519f00040033318a80c24b522f45079619912249224ad16a41b31641bc4284fc212fc249080116470e42866d11022001160148bd3800ef06f24aea35d2c4232e7aa0c78421f849002492405029979800224b10012d0a99000010202fa00000000001ec2b306585f00021288b21017c80000441df900489040bfa500c02cefc298fc9e7f2a57cbbc1eca99fd214b107441934750066802ccfc14ef240833f204cfe906258027d43160b2bf053bc908277c3200ab3064b00f1f8a1be0cc580b23f053bc81057e420a1fcc4447205c43a50010cc0b1bf0a5bf06a2c0cc8eac6188b5032448925a5deb98320de21417e1047f6f5cc1802ef64a1990754ef16f12470f9896000b0bf0206fc050cda08b00a07a0070077e6635cc1249125d460204ff1e057a300a22f45ec219cce5ba8e3e60b00003b7e6f5d16b9835f78b020de50299cc800004092ce8001080581f941916d0000454334140c965c9000002befc4417d5000c04000014058a6023be41a1159800c251b98627c19f0a9a79fd494fbbf44594043e0df66491108410472049a13bce812b9a3c4c198051e43e6a27c580f9f83309de73050483f94da592a7243ee67541b80a6d58c0202fca3c92afa582edf86d25ab413e2a1c0404889a00803f167107f4daf9ba3f4a01f3fcc1122448b493192644c641bcb4501f90ff7e8f50ba7e107f047802e63dfce6ba20fe00f9fe6a45e8100423300014780141a7a70000837801de98a32e7a418f50fe7e8f09802a3d1920285e8000224b14262001165d2658000a09e96983900001020be90001020302cc4b28910a7c80579f8529f81a6603d106a218cda54c184984a0aebfd8c7000188f843e121282b2fc292fc9e7fd5a9fe5de6e619ecab5fd2ca666a619f6649117211c8126802b0fc14ef24202c7f48329a8060982aefc14ef2420b5f242430a60249c19944f8b21f06600ab3f053bc80fc7e43902c7f32831f730e01d3f02aafc290fc0b97e18944b27cc841a518a4e43454bd54c543808091163540f87e2c27130d202321328de8c407bbf00000e098745002cd339ae81c8a6000c603d9f8148b2016904c02912707c3f2f4a73396ea38f982c0000e5f9bd745ae60d7de2c0837942f41200001024b2400085400f47fb8f00c097bdaea27f97a0458a07a00001deadec9433d20003cdfe3d73064007797cfee0f27e4b2862f324910ae8ef003c5f820514c0448305e940b23aa43058264b507203bc111eac602755aff9222c81d5330a80c92ca1efe0cb0778077bf12c40400210b30e8a1cf98010088000ee7e07100110ef00002898d9b80840518076bf087ccc6a77902980104910484849241787e0090740a06343dfc80b87e518197cc8404477d51f3f8040873194fe181991d5cc32e64802435cc187bf92a6c6715107dfe518019a1d992754ded504dcc32497d750b587f819224492d13e7e0e87e186fd730604036f9e7f00a3320e9cdc879fc080be04f90039df800a19b40009e7f0140c800001ccfc00000002d0a01e9e7f2420105f400e000072bf0000002088f800202111f202100281e843000384e7cc17c0000723f000e0000002923dfd98b8629cdf4418000e37e002f9800140f40045f00008220de000713f00005108c43dfc4263355e1e88ca5f32289bc44d50eaf00916602bcfc3d94fe630019433378941eae65401e81190d73061efe433aa6f00575f87b1915e2a000799d4d0eccea80c9354de2c3fcc66e61924b9707415f0065f0ae3f001bafc520f36826f65f002d0a01921009c8082740537901205f4011f000c3e0006e3f000201995fe73802b6fc0100c595fe490224056df9042140f425c860a6f06000a4c79995fe09f00002cf800ad3f001b6fc0000a4c79acaff0c5dce3d08800e610569fc6014df1806d3f00a064e74b865f36be44a8f9dbe4a8acbfd1e7f3a27afc1aefc309fae60c00105cb9cdf23df39d25c0204f81be4020401acfc086615a6f660001f0140c80000024f80561f8000d57e0000b4280641c9209d00537820be80700083e0006a3f000204011f79f0040824223e4890f3e4108503d0149bc18000e004e7cc005f039f00387e038f8069bf0000e0a247bf90b3170c14e6fa020c92197f30c6029bc81a4fc005f3281e8001c0000067bf0001378ee0007000501939d2e19725cb91c7cc147038e6fcf44f1f8339f8603f5cc180281bc03000e00000cd7e00038137800014e70c9d74e3c65cb91c7cc2b837ea8e3791ee1f0663f0bf7ea16eff30523f0c0140de0f34bf29fc32966f2c6543cce75ca6fd58cc3fcb880458e80858b993204b008de4b050326102720008d0a6f2007415affe80be0000000194fc000a069b90041fc0477804b3a5c32d4ffcc02f88f8e977ae60c13cfe00c97e00389607c09de4b0e02724a9bf4bbd730601d090863bf1bc2bc641fd30e05c8a6f47a498c43003a28c0633f11bc284b35400c354ef79f2c807405003207ce80133fe48009089d02801900be74001c4fd40366d4c031516066475630c45a916049568b5cc18e7280be7e0003b2ca19907573242c9aa00061aac782f9f964a299a25ff4c10e97fc84d2857887be3a980b4818902c8ea90c00222f5300592a68af16a0c01614c4b109f4aff92a0536aabc68aff86c7c95ff22c91224969165c78857c67c15c19641d2c7ae5f07618020b2423450064cb9342c7908022168a03265c9a047c0b8f244221efc908210404726858f2101042210d14c9a047c0b8f24402faa03d3800000000267fc0000281e8001c0000703800e27e000000a11e45e822f803b248125740f2000033fe0e27e52640cb0911e29851e1e8b08f286474b1ea10c0b08f0fd7eb78763f0e17e0583f24781647558f0144fc210863d83802dc1c01936bfe71e267fcb5115ff22458322f433e023c95d2036ff1e47a875bf0e07e9e9606688f4c2e443a3f5d906963d41104be0865a44830120591d5218016880c0164a9a4f1e2d4195ffd2c037709610fea3c3abe72fd920010df81e4ff571e6800b2ade1e0fcb0ea7e1b2fc291e0c2c8eab1e00873e8f017a11e24581bbf257535ff1e2d43a5f86c3f76431723b77c58441f820efc03d0f57e2d9ff87a3f20f17e5ee5ff0648743f67fe1aefc325fe88ecb832f41e5885bf7d67fe7009d8257c316fc1f2cab7e3c1defc59ff873bf0d67e2c2b832c23a58f500df00ec11e5c5bef6e249f7c1067e495d0ed8f16ba2d71e0c0e67e0d57e29bd82a0492e5ea880922cd0077624b500fb0367eb8f16a18b00395f8351f951e2ce3892ff6032c78a11e01525f3d80c9e3c541a3c59c383d3b0c8e963d4038eec5c711e2dc27fb24a7c9672ff606afc51ea1f8ff1e2d71e2d43b9f9d98f10391f834df850259c71c1c388f22f4419479ebfd81a3f25771e47a876bfef1e47838df8693f10638484b3af8068bf29a2cee4e180020150b34500ce59a67fd74d7ff1e013afc59423c300408580080dd4580c066ff540067700683f0643f267fcabee3ca0ce40e800cf7e2ee1c38638bb0050702daa11225ea803396699ff527c7844244a4bd20f1ec4e401040043ea86e0064ff4a00cee17bc0ce7e0c77e4cff957dc78882200335f94316a45b400151e19a23c30a64ad478b38720e8f34cffa93e3f4508f0080408014e03b80c062fcee4e58093b84a0663f0633f267ff55fffe951cc795e4952d8f33fe7bf1e28bd7ffe0c31e4ba2d419c863c55e218f694019f1faed41a02c2862fffce0e5801ef2bc4595d7bf1e50400c04792ba4d8f090639c3b849c780259c792ce90ce3c008821240248125759e0a7c14e7032739ddce970cee49024ae99e40000733fe14e7032739ce970cee739ddce970cee0e4973872e4abe8cff80c1f80d3f049c9674b8627ffe700739c1271e7495c783004cff8517a5051e0cc95d26563332bfe8f2258350a37f9951699c57fc5e92c50c5e649d2bbc5ae3cb0be27cdec08659dece927b10282f46de37ce3d45e92c36f23e71e7496b986a5c5ea647ce3d5af87a4b1490f3070026816be2000002921e60038026f71ce09a054f83000500b34a00ce5ebb20d563c215f578012e532d9950098b8008e6005a90103310c059123aa7785900660547e640472e491320a8f982605f1109f13333e298004ecc004f886a7333fa0040c02abc91043e6009f10d77357e80028185302c23dc9bb907f000df17aa0591d563c48160574ab964202ba54164ea907f0080cc431660591d54603a24a85300592ba701d5e540392602003396420d5465be14c0448463e2221874842a08f8b23aa4302a26925ae8715020911082f5453e201013e2e48240c16a40b000006ef16a20b0a861c02f8251641fc386738b0ef30441fc0be18965062d4231609f0df1077c0038ecb7c040720818826027c408020010472002092000101004823908305378390412180a038700431285d8382c0064f1e2d41808109092744f3f8a27f804202488210112048495d078267fc4d7fc1d75c4880040be44b02e64cb0004d28125884e4000041a0a6f03a2c66000000a3c830a6fcc459d219cc00449020112c50cb694de1cb2e823c0008004112ca3796a060700200a2c97426a201671a68f092d74a3c13356bccb50cc460985e810fa648c587bfc6005813499d1253000b5000442040316b58830165d16a3308c5b38c24b5a7814c2d6b2089302d995ff0757e2f4947f019e9249251ff3d1156616474a3116a36b1566001639fc25f022100800223fcce89398b25d164ae958cccaff83a3f0a96cca3f832d401147fcc000c1608ea90c016a45e8a0f0865e6092492ad16b9835a78b2efbaf944f0000213f760524b33c3fe7d2ff82be02e3f0082fc01efc4788bcc5328c438945591ea40224204163312ca310e25156048f00f97992d4cd1f17e31377faf9501c9f8247892d6b048f0203f0073f0e672c8f0332b184aff838bf06fe62c957258947f6659cd6b01147fcce0727e2e8f16f98259cc96a29f1afe78f16b8f16b991e4df65f102dbf0070149f800fdf80035fbb28b1eff1a68f06f8f7f268f03dfd18e698bcc44621c4a2ac9ae804484082d9e88cc4b5460940161efed25ae6462d47bfc60298a804924962620be730b50332b19995ff0707e592ae4813e4bcca3f96735ac01147f2408204166591d28ca2a7815603a24a8e5e6754cd1e87e31307ecf925ad3c02d6b021926de174c5be6753c5877992c837c33f992d73578b50578b1cfa8f940b2fdd8496a14f00f5f80031fbb50f7f179b811e2c850010f7f123c120527e4084419f622208484b0a3258055603322222424b0146649613bc9601558b043300040024b3a5564000090458163242081f240c155801992c50cc5947c14ef21fbe2085fcc24903c7e012b002adfa4ad60c00010cc00042b082d470f98100409242c00edf80acd1e1305478f9895564c0281f1642984ef2980556135cf4e6ba9ba3d4bd52c734c8bd0000014780ead6244c3a2560002b372650be2f309841f053bc876f8e4085fcc248809582b306ef7c0e9f94c74922416754fbf87cc08020492160072fc003b7f444b58300004330010ac0500c0082e48d0aaf40001b7c01560000001018012b0273e60034f81c011055800000001448f7f2737d00197c017cc358218256000004330e9fd112d60c0004084cc00215828064024804172468557a000069f000558008000460025602e7cc001be0047c32f801c0110015600e1f8005131e614e6fa01cc209f2104661f005f30d6086052b2300891c8212161f2b3d256b0604d1560ace30e6ba078c13917346bbe0a67a49ac43009a2ac0a991e195f3a923f4950437e017a11e12ba2f1553ef7c088f17600ddf969afe171e5bf07c03d8219676de74936f1615c99647485ead3b1078825a8062f16a18b16fa0f8836f800d9fbb028000039fcecb0ae388f172427c961be51ea47f1e2d71e2d71e47897ce7c426f997c1f7c006afc0016fdd850259dc54f11e45e851e13e4aee3c8f248bd50fb5f23f0ff65f5f2a196a200347e00a7fd86f6f6beb8f0337fa4b086e6ded7d71e6c0c9fea906ee5a6c7ce3c40c5fe92c11dfe739d570c7704b674956c182cf0000024bfce73aae18ee039ce04b674956c1800183f040b0051b2c8f060050161d1e010092000116acc9960016b2d9830003a0001047c0009800358080013538bcc00000047c0e005581c00005262f322f40000037c017cc6b08982907fcc010059d2e98ee0040b207c180143a2c664824c0000380020496007b017c50ac59680ad812407c004200a05900002917a0000021c0007600000522f4e00000000011d800014007a457c89600050013e20f347860000000be0700015f1ac0000081c30151e2c85fd22be44b00141169890e4000103902faa1317a984439641c3000080e580ab7e90df225801ec11f024c0805f66291f6f51cfe98005d1e447cb2e892c0050da0140064b2e480001c91744cc4439628fff4c00000502f81131799c00000000000700001420224260591a8012c4c0332320be09abe609968a11e98b700076af16aaf16aaf260a001e584d7b078099956fd55df2ccc18002066000a34decc50326108401020b904d0537e8000016f8002ef8a0000000131cf980df22000077c029f038002af81c0002894f32b7e873220930000c612f802f98a3e2260a6fcc0280bd0acc98585192c1048e440cc2c6425f017cc444b1732d262b8bcc498048c21f0172a03300800081c8003be000297c118000012736f3a5d31dc49c9672997033c70b8b217f48ef96487c18293d050327a6f2420842000711c817d5098bcd32cd0a6f0e58e8ba63b821144779000101cb0529e653148bd0204814c000318700a01a0b78b099a73fd5fa1be2f10fa603d00007c001000000000025b285fc8fa9f03a10156c0067053e5098203c6c0b79300d88b0a0f401b1640fb6d07800cd2efe08fb6034f400005650e0000078000056a035e96b00613cfe08f80020acad00d8b00180f8267fc15f501a7a00000070100560000050014c0c8b5015862222d48bd0000159403c0d82b2d40f00158085a80805604593ab4f2582a559210b2a0892008b081faa4f203c91a40250698b6c8bd501b4c45a800032611d5ac32026a2098356b024c92ae5304ead649a13b79c1a64920495d00033d2f10007c003c27c028560d3d00000000000ed84c0141a7a700000000001c0000a000c44b130975186404d441302460499255ca6092ae4b5303d000108c005f000011f0000509dbce0d3249024ae80019e72800df23e0784d7b07850259d3d29964489224495d70000879ca00ee0f092c0141116f198bc05bc580cf4b05bc1116c0ba2d5b06ad8b0018c6de4aab2de2f0ada62d8174584d5b160022ad82f23ead96fe96c45ea37aad9ef517951bd56cf6f245e5361e92050b93099eda96f0e2ff1b0791b16133605bc98006d48889103c06f34c45658c2b05f11f312020ac13e785f5b7ead600e5c1b7899edadbc362c1e6c8bd6c183c6f45848bc12da6a06c8b4c6cb131de2adfa5acb2d60c0010859852b0e7cc00804ef00027c0e000882ac0002894f35bc042028c04f843e63588982ac0096f0ee12b8f00d8b5d16ad830024607d4bd4d4082630dfcb81b17d9b0a906c16a4f2102c1e1b0920493a04678f62684078f608840b00acc99002580aac4127259d29ab97f0acbc678065e124d83d901e00e92c6352ce791631a80029979e92dcf17930457841780249080109160074963ef244449004921002122c0282fd25947a97a4b117a86f496517b64e58e92c922f122496a6c9a3d415ffd2d8aaf2a1bd56ce592af2363aa4057841008b65a2256c180058f4929607c7bf98c888b56924c49249222597ded24a5abc245fc6f888925ac7aa587bf92a584abc5a4896b58623bfdce9ac47c8eff5ac27a4b28f258abc74965b529b964abc1d244b2a3d26c3a22a6c19020b6000200578e9361d115360c80105b0293101f13f188424a60210a805898c3f87bf8df8c411108492985b9c7bf8931218d5b4c0112b6980b613a37022110136000 stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1:=rdLv WT 1024 512 [] 0x111f62a3b70317eb0fb611c7d1e47786fc804bf785dc82a5f9847b86fc0c5fac3ddc827ac212f88a37f547f49becaf34b17c41932cf2012dc93e27643232d703176b0fb7209f3249224e11e236c90b59f91162f895c7f2eb8f380b497e1431ef220711ec8f11d60ef924b49dc1ded504b69538bb8d1a0bec89a27690744af220d59af194125701067cd78c8094f21b4b7c874bd1e47fb42fe323be03e2ee216f2f9e11267e51fe47a97791214ed208bf4987473c84c855d045fb42fe33211de878b7077c10a26dc3ec2545f9281b053c6877808fe111ee2a3de0525bec8ee4117e791fed0bf8c8f7c806c7b8b98e74117ed0f7c805c7b8bf8899c9d0423102095ed0f7011db94097ef0fb01e795e111f62a3b72818fe291bd61f6e517c3671fcc01739f4818b79389581049ee877c8049b80f3c9e888f7151b7940c7e948b703906e86f6029762c31f7230b2f88df32dc125fe5b77bd04dcaa62eec513d938bfcfa244396c82097b144f64855f378c513d937b96edeb413764c597ad0fe111ef0316ee513b23bf2f1a1fa223de062ddc827580a5707477c28fb20e4b7848b7808fbc08fb8a8fbc0c5fac3ddca2f25ce3665f220d45f1861b3054e08987b1f2687f2748b13d5d31fcc9832f48de726ec97f2f48de32dd0a2ee5b49bbe83ac12a2baba231dae412b818b3b85dcb6b21ec8a469031677209eb2461774a80720dd625b91ed1e426b0316703906e86f6289f48a6c464c9c826ac513e926197c11b76cf37209cb135caf5c31bbbae3f91ba655c7fe1447a8554ec9bee798be2318df607b16e4631bec0e22f94ec7b729ba0d4adf8fe4631fca763ed4dcc5bac3ed83fee52704631eea6e825ec1ff053b83b1a5e91b965ba1634b69371cb70e45ff15057c2545757605748392de409119237410686023ef023ee4152fcc23dc37e062eee517a6468fd9f80fd8a32f36c011f720a97e611ee1bf2818fe2916ee413d64811a9c343f8c224bdc855b3e40d164eb43bc2fc047dc10ee5f8447b85f9054bf308f70df818bbb904f46bc5fb144fa42a68378c513d937997c16e19678209db15ccbd6877808fe111ee4152f984770bf0316ee1672746bd44f4859cbc688df1d313eb0f77137979dbf517c6137829f846dd97bb6e3b76cd047e5ec7eb25dc9eed798bb687780a09f628bc3574029f1a3c2f08b9e5e1e7456cc5c7e8a5ccbd40f1dc833e49c647f23457804f2caf0ee023f43bc7785f8061ccaf0ee023f87ac85b85f25c95e37682b443be5caa444b3f298bb14b1e65a63f4b6c778f7889bc48a96d37a96e41682d43ec28ef3c7116d15592ce6762fc8cc85f187453c61c5f8e998bb3071ec6d637d5ac85bb42fc6445761525b4e45fe2a0b70fa123bcb5f85f4378fc40b1beb8e62f4f23fb42fc647780d8b76877808fe711ee41bf2fa747735115ab23dba0599c477906fcbe34e959b0ef75e9752fbe17c1f90a677a7e343bc047e888f7151ef0317761ddc9a4e876c7f228bf25b1eeaa3f9e47f685f8c8f7011faca3f895c5f9138fb811fb523f8445fc48fb151fab23f984778bd8fb80fd2671fa4562fff4778e18fd30b197b61ec3eb87b9938bf35b616d07f551ef011f7811f7151f7818bed87bb905e584bd3b2023be062ba8b13b61097a451faace3f864c6fab190a7808f7818b6a2c4f5893c3d972d04f182d659a02d25f850c77a398ef207116715413b60df49692f4696f2ce0720dd0bec2632dc3b9ff931f0fc6877808fd111ee2a3de062ddc827584864f168c7f13d8bf86b1ee0a12f82fbc8fe0689f0de323dc047f785f8af80be0bf523f80224f86f891f62a3f9647f308ef17b1f70317c1efa45fc3398bd18b1f44562fff4778e18fe30b197d61ec3eb87f1cd8bf35b017c17d17a5f01349e1b807e0dec1fc423bd247f0b58f7c3496e07fa11ef011f7151f7c40c7e83fe91ee0720dd0dece176c1098cee10be8af13d8efdab41376709f6085cbe4318dfda7215e4689bb384fb06365f112e65787785747ad05b804851195c7
theorem stop_l_7_1:LV stop_T 7 stop_d_7_1:=mkL stop_x_6 stop_d_7_1 256 4096 23547 59 0x862a2006c0219600dd62d40f04bf7e48058360c0525f3f278b03627e814a07e0c169b52781b49b7e1a5ebfaca5e3f4bb7e3a974fc593d2cdf9c7b693efc3d2583614934fc34b97e970fd2ddf80240e9b3aa93cfc1800000d8524cbf0d2d9fa5abf4b47e000012cdf8903a6ceaa4ebf0601bd12bdf8937f14a67eaf012c9f92592c5f96c00134ae7e52c1f91295fa523f1289f8937f024c3f05b64dfc2c4d1e4964d4a64af7e95cfcb0958fd2a1f8250bf10c249c7e92eff402403f2585062c004a89bfb6af4a07e9924b3fd2d3d281b211e428a56bf6c24dfcb626054ac7e0956fc954fcd89bf9304a37e11bfe49f7e254bf1b49b7e92afc8a6a569941a543f4d29df965b57864b12a7a51299fa52bf06d279f950c1b24d3f4947e474a060045157a523f0365128dfabc3693afca860d9265fabc81bd281814c04a27e4a50bf14a07e8f49f7e293cfd275f93c000926fc5eb6591d6d8f00a4e3f23d26df8934fd265f886024796475518000e8b6c44987e534977e592ba5259fa692afc41251fabcb60124df926589b2a64411249fb7aacb024ca9b5aeb1ede8892a41e5811d80cd952c87ff891afc458718b6e3262453f244bf6c3090cfc764917e40924925304011104857e206358541d2cda62c8ea90c0b6008fff24c8011060908fc16d92000c4b1048f7e0918fc81024811d9f88920fc30000a247bf20248e7edeab2c1aa4c20910fcd9af571e5b012c551ddfe962891afc85231f80916fdb00ca4c04877e22210d9218a048a7ed80f444001090c000250244bf6c07a20c00365ac1221f8243bf2042d854180093c5d84867e1215f849e0488908fc0000638f16d8322f400241bf000902fc01201f80000000a074a8906fc8116dac04827e5abb2c35b0066977f6f4ebfdb08bd00000020f000002413f000101205f95058341e5b4a019336b5d63db004807e541111fdf97aacb01536b5d63db11ddf85a647e7eba8f8fd1e496547947b7e002b11e5f8865a2c2a3ebf265815a9a6c594458ac8bd11e9f8000036008eefc23c5a3e3f23dbf0047a7e00008f0fc08ecfc000000000508f04804797e164fd047848f0fc000360025011ddf8848ecfcb000c98832a41e298bcd3179b62f36c588dafc46b7f9abc5b6af16de64c4567e44c7e6c840fdd8b0a78048cfc0024fdd964d1e0a62c9300123c11008833ecb004c95d0b38c4f092d4278266ad7996a1988c134757e48e9f974c9ff2b1a7aa40134747e3a593c8c563f922abf8c058400ea67492982f40224219805a9980b0799165185fc8ff58d109fe7a4a8b23c59b5151fc6090092492c4f34737fa45a9c4fe4c6a593692a164f268e4fcb1efe4f168a6fe31302cd4cb6a67492982c7bfa38bfd4607e99fd149fa20bfcd31d3191500531cd1c1f8ea2fbf22f139fe79e8a2fd12df841f7e2c8023f6de7492ede8f4635fda8eafc4747e558e91d3f546a7e880fcbcd1f3ca62d6b0ca592393f239bf4697f5835398b5237bf4683fcb4d1c9fa38bf21fbf28e0ff4d6a51ff49ac7cfd668defca45e800163cc21f3f00d62402180804960074022373f0b14ac4a2c8a6a8dcfc345e7fcf43d7f9925a8645d7fcf43c7f99108b1431cc101171f9b16b5fc361079f96ba08f05806ca0ad34788daff31240ac98b0813564701fd1e46c7e0046c7e0992ba2301594780ea646840102b04caceb5162b5260890fd58943b7e235bf2d88ccfc966b01981b46a7fa8d0fc8b6ff9e88efd0e9fe602a34bf233bfd27996ff195346a7e8d2fc5817790e5f8232bf4647e749358430e8ab0005328f58c011a1fa33bf086efcd9075f9dac31ea3f000d92e8001bfe2b22d5a0548c4fd115fd637fdb4637e19eb3f2313faf532e9719d14fbf94c4667e7301195f96754de22d3f362d1ff86c210bf2d7411e0b00d879a323f28c6fc5eaa2cbfe7a21bf6c6ffe619eabfdb797a9e6a5189fabd2498cdbca444a2dbf10d9f82109161f8465185f882cb58801223164607ea10d5f9eff00bd517df9eff2d490212328fe178115dfa32a0866fc0b7791056595179fa33582d631562d1d620458a8bafd192c2193f3dfe1b545c7e7bfcb52ac0ef03610502b45b7e563ad48b3dfe5464317e0d945a7e8b2fcb58d59de4ac8c0d92356a09581161fc68aefc000004307e0000856000002e68a8fc9740085efc1b54567e5b6625583006c015c68a0fc6bfe64557eaac190b9f913dff3d6b0cb586b58a94547e8a6feb06a5139fa0ff4537f1a293f216bf54517f9e9ad5135ff3d141fa27bf44e7e89afc000000858fc1b2560a2158878000dab2e7192eab004487f180215bf06d5131fe6dac62558800d8799129fa23bf42a7f1ad6196b0c14497e852fd512dfc7ab58894fca24bf00004467e002143f0000836fc000001b1190c4487e488efd182233f01115fab21111f8109df8da21bf3403ff7e0f4dfc615ec75e86c416260788f22f447a1dbf2574917aa17bf42b7e47a0bbfec8960d49e0911f8045f801101f91e874fd0d9f962f10b9fa153f0023cdbc864976f01e16a4f2213f020f123c4098b43f7e5105f93d0d5f917885afd0a5f8011fa0f2a4f2121bf3a0107e8f1afe545e8a1a3f45fede3d069fe83cbd2a203f43f7e160872fc25b3a4ab60c1ec0532fe2cea81e58a1f3f260cbc2cf0127883c28b03d51600c980b3f565e6c04b20fd527e950410cdf81b00865dbc03603c10f5f96c02c1eba32fe0a43c7e4f16864fc044f2133f211bf0863d27e36d0793c741b0d0edfa1d3f4397e50e1f90ddf8e964f4317e77fd09dfb78f4197e19e8bfd0797a6cb08f17a1b3f1686afcf7f924347eda19bf16864fcf7f91794317e4257e04167e007a0fc2427eecd80004307e4bcecd919e14310bdfa173f42d7e012d934cf5d360c82163f219e00256e5e14b61a15bf42a7e852fe5e0850fc00084efc2123f6d089f85061fa0abf5d10c79efc06f416048f51099fa12bf219e848fc16cb23c197a6c33c0b0423d44237e419e844fc136021960fd6ce90796d8ad530565275812048c014217f98e80402b00084600080560000052584c20cc95d0b38c82efc1354207f996b5809a93f34d55a326408bce35058665246021302d6b2c130333cf0b38c13541f7f996ba331310e850193340b192102d028af410b00a664c92c28c960406014565828662eb016320283cff3280cac14b34d4a0ebf17a4f179924c64197e4b2e9071f810ef11bb20b3f092c1401190ab22d6b02312b28ec000464106dfd600011001061fa0abf2c60c0824fc5580a00f0478ed4b20d3f0da8832fd5e2d7b0019e4187e5ecb26d49e20a3f0208bf00f0a04124177e98b27927496a4f4167e40067a0abf0504df832f4d8679608a3f920258e896264095d1010f8c1051fa09bf0013204111024249d101049f8ac71e21045fe850031601325d46540530590344124a083f2d54f2c0040d7e408004342d3c9340b5e852bfe125902df812468a6c01801029f82ac0254d40f7f5803200d840e7ea1160495d0043c81efca09e1258005acb7932c83aa8c16468c6200821a00050401842600b04754a6005895a20c00b04754a60b04010124092ba33c52f083c5d802059044440493a358b1e020100021a05a792682ab20124092490828681e3d901e5000604985847548600b2006a8064cd0a33a00bb20240934120a8c9340b4f24d00bdea80f400042300cbc000081cfc00000a1d916448812577b00021e40e7e216a09e125802800c1611d52401030b50003266851920b40e8bf02f64812049a09054648405035f922005031fea80f400042300814fc0006b00005adf805098a05bf22c924092ba000679029f885a93c003c216fc142cc20248014ce967494c21b10c08d82f54100d84492d4984d89044a60bd502c8ea965414792c9a9699b57a674b4c2af6d33a53204bf2cb6af4cb2254c133c8605021f877f92da033fd20001b501095e430092af3adabf541bd1032b3d5e084a60581409b65021fabc0899648eaa65414c162b3d5e016448ea920b1336178001a80203bf6c15615200ac4586800101dfa36daa583c000413c017604c16ac11803680cfeb50232b0c1b015802c0992ba080cfd5e107807b20925898d00d8b04995359eba97b7a41ebaec264104961404cb00a32404082480afc96ba04c0095b2641e01ec2800006997a0002ac800182e88478b0028034cbd002042030b595003098806fc401011f920d5b085000c262013f053bc9082808fca86b040100c927f04017e004037e03ff7e004027e003fc7e00d600050326200bf10185ec35117f0fedf81002200bf2203054007e25fe3fe7e0fe9f80c07f0fc1fb3f050003f404792ba0cf4007e10103d1e140327583ff7e501ac040a06ac103ff7e4a1ac0180fddf8ab0028005d83478b3d92783f97e00867800c8001241ff3f204ff5f907416bd01423c1a64920495d00033c7fcfc407a82780013df8001e445908f0492495d00033c7fafca09e0001e04e7e0500064c0ff1f88887f6fc91120800080201fe3f2020fe9f8616b2040c50079611e0325a810e7f0fedf86000678fe9f9400f1fcbf2d473f800f025bf0105a800000888818b527900f0fe5f880cb0a00001122100fe5f8b03d000108c01fc3f00001fbbf00000088920493a07f0fc8cf19789a101e3d804108880927440fddf8ac71e268008b2d65a80193d00015640180008230007ecfc00010ac000004b2192ceaf698e9434c001fb3f10307b203c1d520f222f531798d6c5832622f45e2dbcc987eafc7e8fdbd13c000480fdd9d24b4c0062158b50600092d40000041586225219650c2f4a020d8b510585432c499632400c5ac9000184228c640100b02800211158081b0d55894ab24019004953f57e5b0ab2ba0004444812b00100361aab110035d056019ac1254fd1f96c2acae8ac00c0007e2fc0010ac0000c600000a0640158d08c01f83f1b0640ad5180001582805e811e4ae8bc54fcdf9f93f0808f23f7e202418f6206017a4cb23aa43020f16281a60fc5f88187b2862d48b69300141e0469b161aa4c81f83f3659fab2f361284b20f2ef4b288eff1f9bf000840c006d4497f8fc9f81e9404fc5f81f83f0488d8540182f4a591d52182d6b1018b0904268905464842d028af540059095d578b510580ca334c8f0330bc8bd6d1e99ecb033d4785e2604aa3c18014b264000aad980204782e8b21f7bf47aa9e40002964eb00028f0b4fcc5478316bcc00fa5f9f5bf0867e778fc7dcfd6b1f6bfccfa1f8f89f9ad4221f96776fcfb1f9f13f3eb7f984c3e67e20f55f9f53f0660796fd410efc8bf800857e4a33ac42607cafc447c2fc9993ca7e1881580ee9f89fff3b97e28f35ae962de40204782e8b21b2f65800027d2fc7d0ff31f3bf03df7e003e67e03d37e000f95f8003c87e0001ddf80770fc054ca8f71f9dbbf23f4f63e47e55ebd9ec3fa7e947855e7a4fd7b3db7e76cfc786ff490244841dabf228f081226aec109f23f3e37e7c4fc987befc3ef3de7e1e8bf03e17e08ed1f917f0f09f80f60d8fc147c0fd1e4abca3da7e766fc8fd5ec01efbf5783dd7e1e7bf20c07b2fcf5df91d93f25fe3a3c17e5b000511e7bcfd9e7bafc1ea79078b06c01e4ca1783fb36f4cf71f9b78f6df94c9ed3f0033c7b2fca0f39f800129f8000f047dbc51e4af203c20947a9ec3f0679ebbf0241e8f145ef698b23a42f116a465447ea857fcec5f9de633d27ea8f1e03fd28f2d9d83f0b1d60151e18a3c20ebdf82413140f59fd64ddf580f4df85de0f45f93d57e1877efc81580eb9f8954cf51fd6263547e81b3ad7e23007781e83f179081077cfe321256503ac7e2f0023ac5008d58419158087a6fe3013cf7e19d1debf200360eadf840f0423d56f3d27e8f3d17e7a0ffb0cf3cf7e79cfd1e4754fcb03c1e83ca97aa2c8eb60f47b6000c69400030d280320124d280064000f35f9d055a84581257400cf1e6bf280796423c8eaabcb504f000f0243f028160ce3042530b283305ae96260338c4223c4cb50668c4583b77e9a3d4bd4d1e4160c63c77ea5e891104125805199202c0400a9e33f663c07e0c26604b18c76cfc786fd4bd1e03f25800876afc882123c080904c28798fc221fb3260790fc2ef0ed1f9e2bf0f09f8f2df877efc0efdf81e53f0ba6699e4bf16664c63b37ea5e8a580200021e43f8c01d93f3c47e0f05f86b3bd7e03bd7e418000811ea1e3bf278cfd1e78afc819e788fc0754fc8422492401e160811e4ae96786fd1e784fc19e782fc16a4f203c2d432483cb00804784ae93c07e8f3bf7e77cfc80879debf0b61d53f02c2040920495d19e297841e2ec042bb59044440493a358b1e000412580acc9960005562ce812618d51ecd6b1302ac0211e4b24e97b04780095b061ec80f02960ce30494c163329646a004b1300216718eddf826bde60ec5f826bd8668c988820b01599324b0a32580576225828662c0b1e60ed9f85a7e60ec1f817bcc000001dabf0001d7bf0004001200013051de3f1ddbfcc9800ee1f809de03b47e000877e003ae7e000ee9f8002894f324c53b97e2f312602409183b37e017bcc1d6bf002f798102000203b87f1801d93f00001d5bf0000001423d31676efc53c963b67e4ed5fa6a768fcecdfd3c000678ec9f969e00754fc0008afc0cf0a1da62762fc4b26c963b07e4ebdfa6a75cfceb5f9d63fec00021e3ab7e5000f1d53f092c01402580899ab1fce91817a41fc80d00160c99a73ff9fa3a97e2f028df964840920493a267fc0b3e0109242049024aeb3c0389f850c8201240082c00248125746783a87e420151f8b4104505900002917a00000041e000209e00000808010d02d3c9340b590249209497a00041e4417bd0a00c5a916d002200800c0010160800000018802d40625869ad408b24a9d4bf2582756b259a28479164920493a4b2d92ce90d5b33d2f101d43f0011f3f760522f4000000750fc000ab00000a2604000720fc8f420f00000c9df9923f00907f00074efc4c08000e3df91e837b7e000010780150026082cd01d3bf023a57e00300991d58ca80191262ce99f900401804c97518644d4090c080037a7e000001400c89f8000001302047a131bc8f41bcbf010400642fc04de001274afc90804403207e48744ff531600343a07ecc5935330c413022bc049539f7e48911f3fa1307dbc0ce929e634e91fade0c9b6de74dbd5fcf24f3d38e7fcf38b7eafd19a3f18fbf0b78028df8223fcc57a61acc84c18d39eaf0d1d1bf0e79f86601325740e35fabcb7881d4ede15e4589a960b34d730c84e75f8826048c09324a9d1bf247df274260f24e7fa4740fc33a27e4c331ab9eae60c9b4939e7311e9c63fe79c53f8c4e0dfa66f0fcd2dfee63a17e3487e1a13f27a33d7e57a321a04c740fc3069cf8c3730c73efca673cfc73afda5330264ae859c63777e04f449cfc0662304c00f4000006dcfc0000618fc000140c8a24f400011004180284f4104c000036d7e00001883f30b7e0000503d00000020f00000c3df9853f0000100340e93f281844e69fb54000c495d8c54127315101981810011e9006d8fd5eb1830500612fc8c1a9bc23013781493cc02ade0cd22c00998ade103301405bd983000802420010202738fc90809cdbf20891cd3f0110410c1df93a4006a4c11d58c32e654433060004108f4801b5bf5790081060cfc023537c60a07a283edfa41e6092492ad5bd7306bef5bc83794666fc60afedecc18b793781f00524f30012deb9833a004580010cc96a6658001b53f02e8b660ce80012658c9002212250064c8010209ccbf241823f204e61fe820090010004181181bf2c14024d0352fc10499418216a64a8042301b3bf299254e5df9042ff7e5324a980bf24401301230841b33f2992546a1f920bf9f9242604023d13090ba0d95f80000bf5f826a6f04c140018b08040280009900908104e59f92104e55f90a001c3bf3180d06e5fb327a507a20d598627aa40a604a24624c1285f4fc9d4c83f94c104110e49f93a51310810e81b27e5000d1df862524c1a518a4728fede05ecfc4d2fc17c9d52f87e26a7e0031aa981ab18d50d7dfade3541b77e02f57eb78b06991c9bf1afbfb7ea93cce49f837924924b49204abc83794664fc5e8fc84c5bc9bc4f8516fd026f00296f099d0022c0159a656fd007321300031835e7e05d1343f12261d00140f400003bc01aebf57ac60c00283c11e8a0002301916f3f24b01325d461900026a0423013aac9fc905bafca64953917e4b5306355e10b69f93b18186a83907eafd2347f2838f7f1800e65188cc18475730ca499920090cea9bc3355e2a0c153f88c542d97e4463003d5378a86e6193a4e39f8e35f8e7aa335438c7e1981ea30e1df87a40918c1888c8eae61aa32a007a235060633730c92a716fcabc1254e29f92d8c3a0880d55f82d17e5a0fca0462000b428064909002409c4bf24167bf2013887fa00001aa3f0001673f00800000000040208c0d4df80000b35f80001018000d49f80009000a0b31f8000003877e0008c69519bc0d45f8af230c081bc82cb7e4641814de8c07404b788b25f96201011180281932101a2a3201d0564fe482c87e409c33fd00000069efc00058efc2000000004c2801e82cf24020af1f9009c2bf2074280190001a7e415dbf2013847faa00182608eac619135120c26a0d30249692aaf261c2bf1c23f283497e000007861fc9dbc83a4af203c857400f00c98692bd4d25f83f4a00188962612e95e191350c026a2098115e024a9c1bf244909bebf226090d2819334257921417e5a014001933402abc9088a13f24813707e4809024d048295e48411407e49002704ff5407a0000015bbf0002cf00000281e800020af0056cfc000034fc00000a4ede00442b47e492036fc0627a50af0414c0da5f9b1bf35b7e6b2fc2b37e2de2c4c01b7f6f23aa57816f3417e0c265bc1c0bf03807e00d93f95e2cf4d419bfbf041e04564fc84b044ade4c81fab792ba4abc6b4fcd61f99c3f3307e562fca61f932bf2557e37e7ea47a7b6f248052cfc924df5f9be3f126d10af507837b7e9e85bc01b4af10a55f96f0cb2de1308eaabc305bc983c1936ade3a37a7e543797e99aaf26a0c08a51f90964f6de19a26030095faaaf0149bf12e3f20f24de1f8dddfb410df94190dbc3627e5340f1bb3f3757e46e8fd30002ac7e524fc0a081a155bf5bc58a064cd67ae993fabc1137e0676fd6f14c8dcdf831095bc0008aa9f96055bc07aa00c980b3ca9b93f2af0552fc4c6fc87c455fe9b8bf506d2006e0fcdbdf836e7e191b6bf4c020a41fe820f04a9f941012d0a3dfade2c1faa03266b3d746d8fd5e0823fb7889aa00c8468020f1ec41473fd055bc03d280c985ef0b3ca9b5bf2af051afc4b6fc97c425fe9b53f140d301a93f124a81b4021533f0c0283697e4930940a95fea65d4cda1fade3677e0d99f854d6783657eaf03ddfa7a2dbc6c8fc193444c081523f20051b1bf0c3627e6a931b0bf3607e46befede024250d45f957967ead6ff2af0546fc9313f129f0ff7fa6bcfca4444cf578a0782bf4a02a27e518fce3c0af283048d280c9b4a20a21f92457e83c35d7e252bc1e50041ef15e7433c0450efcabc589dbc6b8fc1a642574af135029d7e184d434c240920492401a7e414e3fd099ff051adbf1ad3f03249024ae8000034fc0029b7e50cfc33c1a99ff678051acbf1ac3f0323577e3567e3557eba3547e1a9bf5792409a93f254d45fe99e34e7e34c7ea66eff4cbdf8a69f942bf2607e4b2fcaf0600e27eb7c123507e6de749a7bf4cb5bfc11255e74955783059e014cbf2847e00284c003cb7932557e12ba0134e7e012fbf0951fade63e6783c01b78d35f9324e9593f900679a63f2de08979f9079633f34f44cc95d2b199806df8135f3e484f4fc0cc4d6fd36f52837f989dbc3d36f13cbf2696ff42af55bf4dbd4a05f97a157aadfa6dea4f0fcbcd352694fd6fd255ea68cfc3d36f2500fd1e5243cc23409a2bf10000004fafc9ddf802921e60025794d02bc1800027c7e4ecfc0134a03261aa5782757e4901e54d25fe83c9866b7a6a093304c58690ff34c5a8d1dfe64c55e223467e5332600284e8fc0ba7e42bf3068afc435dcd5fa040c004e6fc0284c5bc68cfcd15fabc805bc4c892e95e5489c9f909604c335bc444b2666474a350626a08986946be7d320b24a9a23fd2000d05f94c0622584060992ea30d4430138bf258013502460299257cf94c1254d0dfea6a2c0006135000d09f864b13001893063280d30280d302907f2100002480010d01f8600140f3e0d05f80b780006af26a0c226f7e58cfdf900f04b009c5f8020309900000d01fa31067efc00263397e00408224090927459e264fe409b9fe93b067cfc832467afc4410cedfdbc831160524f336f0026805032640020d053792104cf1fe85cd32b7e873000119d3f130a6fcc136bf006de598a1bd6f0604de444b1426d29bc19dbfb78e95319d3f095bc00226c7e580400ca379226a0c4c0516672fd300500048301304ba8c320264428064024803377e4099abf20802eff4d7ca6de999c3f143264924950d00033c66efc400059f92c3f1cf83c0a069e94064c01aaaf6aabc152587e48055f93a0f069e80796f2666cfc12492574000cf19abf104aefc007be0f0a2600f032644025aaaf0542577e4e83c0060b08ea92008305a89312c09181164953347e4b1264cfc9d200064cd0a324168745f97bd5000c99a058c9080999bf244261cfc9012049a09054648404cc9f92204cc5fea81e800084600cbdf800002efc0016b7e0284c4cc1f9164920495d00033c65efc40059f80abf0042df83c284825a6008ba5fc602b07e180197e74244c5e888c454245318f3f189bf179bf318b9e5b8fcb5df8157bf1130065f964bb0f52d11fe30024d7e2130832e7e0642fc03265afd18c3ca840c02ae7e4111191bf2c0981e4cb1fe8b31d7e62cfcc49f9843f3027e5f6fc95d2f27e5e2fc4ba1fb9e4c6a5b6fcb59f932bf7e574fcab5f94bbf2827e160f32b7ea654fcca5f960998e3f18abf2005cefc02da7e46400003287e09924b540064efc0884c022e67e46104a59f94c89933f3257e12da22320f523247e5ea820065a1030a55f82262c23aa43015160f003237e2a04cc6df8b205f4fc00172bf00b65f9186000004c0168b4c1903f0c89f8190bf001b6315122c0c042947e5841903f209896004bc1f9723fe7b5630149bf24f2fc59079531f7fa58a31e7e198ebf31c7e636fc749f9029605f2fcef00002a87e522fc268098d3f2605aafc30f0120f8b0c65f94c3187ea62efc30c59f98abf204422cc51f85878ef200200153bf2d4626fc33127e00ef00000000622fc04c41fa6000061efc140612205d778004a41fe8261cfcc35f830c7e19185bf4c0107830a7e1443a4fcb1a416a6851efc58503266c3d74612fe302c083ca62818b3087e00c1df800778000000001202244a22c82120c1dfe812c000251cff4206a2c183bf03d0a064c25defcb8dfa830f2a60cfcc60a35f92787e2c83ca982bfd2c132801a61de02cc7e21533f2a18b2608ff48c0df965a00504c09fb420a648cb89f8502a57e44cc05f9803f21a87e585fefc17f3f0a9b0f05fafe3d11048bf1f84b14936808998c020548fc814197dbf0be9f94c6c9f97cbf035498be1f97bbf21b77e585ecfc17abf0909773f2e17e142cb7e6330fd588ffb182a37e2807e4e8fc320f2a5e8ff4b504bcdf91793f2f17e26325e0fc485defc4b0bbdfbbd19773f2c67e1613f0af9f8ae5f8a85f945bf27f7e40925abc21e2ed7e588c2d57e2ec7eef175bf578ba9f960460952c51c3ca96878461de0540fca29f82bc140f2c1192e8b07ac671fe5902804659274280c3f46161df18014fbf11174bf0ba1f973bf2e67e2e57e4b91f890b8df896171bf1713f25c2fc061f80021e2e07e248915ebf15c3f14f3f2897e4fcfc24b001030b1c3ca80510ff55e140c9812f41eba71fe5e9058a046592485116574ef8c02877e22625beff4b79f94cb2dd7fa26012ba61e23135029d7e1a649620609181029c7e42222424249d005df8028b71f8b6df96d3f0b65f8644892244924b15f8b05f92bc7fa56efc94dbf2867e4fafc9ddf89cdf83025b0fc00000bbf8782816bbf16b3f231864b55f8b51f8b4df9693f168bf2d07ea59eff459cfc2cd7f189124489663f254b2dfea1e2c47e2c07ea576ff4ad9f8a69f942bf27c7e4ecfcaf060044648b29f92c97e589643fd12c77e99623f902224c67444a8c1830f00a65f9423f00513228b19f957894b15f9623f009edf96000f0c3f932c8eaa308024586fd32c93a15c7f98c61e54b09f957894b05f9603f0025e7e449160f4c595fbf2492574af9fabc595ebf557930af1f8aedf8812580050c26216895e50167e0f2757e5a88804489a13abf16280c986aa300abf2f412c574fd3d29964489224495d2b97eaf16570fce916557930addf8ad9f940059f80abf000001e25e7e56afcad1f959bf2b27e562fcac1f957bf2ae7e55afcab1f955bf2aa7e552fcaa1f947bf2a77e51afca99f952bf2a47e546fca89f965fe2a17e540fc53efca79f979fe29d7e29c7e536fc534fca65fb3c1007924530fc312977e52cfc94abf14a3f2526fc9493f1612a7e522ff7b2c520fc51efc51cfc51afc07a518fc4945bf28a7e2ca25f92887fa450efcb67ebcff0649433f67942bf2847fa00f2242837e989413f12140bf2589e1f90a01fabc8b293fbf578b27e7eaaf2613ebf13e3f12757e13dbf04bcfc1393f04defc1373f04d8fc0f56781eacbfc0f5040913d3f4c593cbf24e84b52787f18a8abc549ddf93b3f0164eaff401e10cb3a0f3a490782262c2a64e8fc42737eaf09c9f910090a62c891d52402717e09c1f910902d3000018918b50604defc804cb5696268858809b9f9008889090927461e271fe0a260485874a626d7e11111200409b1f912c0acc2610664ae859c625d7e09a935bf298032fc07df1991a6cc11f3c991fadbd32537e498ff449cfc23e792e3f5b7a654939fb41de3192dbf36f516734cea9353f1d2697f6f2498c989f9b78a4d0fc461de00969fabc84080045000030fc8c0ef02bc000461dea00985fdbd5e212916f008c95e2c0008099df9333f000a3002607e4b2fd4d0460c005003c9132bf36f4c991f922637e6de25b7e5352627e04c2fc000981f84befc12f3f04b0fc2527e092df8a3e033c00781225d7e6de992e3f24ea84b6fc969f90019e4b2fede2c84b0fc803f54945f83079619e0f0994064c0356f2d58c04b0fc80f2a4aefc96d06718b7999183a085260671ade24cb23133323a5cc4644d418826048c09324a92b3f247df27532846de992abfdb7a64095d019e2547e0949f928bf0157c578094df9b780963a12c4c8012ba20021f181293f2517e26496a00c8935f90960264ba8c35012d329608b532540918092a4a0fc8214c92bf7c96900112980c290304ede24f7e0d3db7834c24ea95e4c5024b7e181350d32e967df24e7e126bf00498fc0c4c024ea8c3c8c98a0496fc808000601325d4618894b0c265102de00111fe60af05bc4132caf0bd334a6604c95d0b38c494fc04a648afc6ad7996a01988c13074956c1925b0e02e8b660d6f1600 stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2:=rdLv WT 1024 512 [] 0x10fb496f44316f227012fdc362fd3cc7f0e5c50cabe2ac8d277b42fc6481caf70b8bf6b34167091fa1431df4732072cfe131dfe5692ee151432de27a97e34e8af98450cabc61c85dda17f19692be80a196f18e4bf1e47fb42fe323be02d25f850c77a398ef207b1676877c05a4bf0a18f74731ee40e22e62a3edd041b4b005a4f704293c17c50c7b9038f58a8fdc0c5fac3dd8e2f4419329e02d25b92450cb720494b818b7587ba4b9a4fa0b58a197a470796e0922f2dbc16231e603a0844da1fc6112bd61eec2388bd32308ef818af5877b904ecf4c7f31c0cb6f03a09bb264cbd685f8c8fe111fcc23de062fac3bb8c3d47c068d05ee88f51ab1f662e3dc67c7ea1b4af0fa3a3bc854e5b85f25c95e37682b477c76f298ba965889761f452c44b99698ef1ef1fa6f52dc82d05a87d851ef31e2fc8cc85e58744bc74cc5d98382974a0e3f086d65b742fc660574d7c5fe298baf88efc94179816796e1ee03f43dc2414bf414fcbb0f701fdf23f502c14be344d978791fba17e323bc047e888f7151fac23de162dba1de023f5c47b906fcbd9d1dcd46e888fb10a97ab23d877740ba91c4bd34e959b0ef75e9752fb1fa836f2f3a1f6223de062eec3bb9349c8ed8fe4517e4b63dd547ee85f8c8fd651fc4ae2fc89c7dc08fd1117f123f5647eb08ef17b1f701fa4ce2fff4778e18fd30b197b61ec3eb86fb10ecb683fb154bb83fc08fbc0c5f6c3dd8471d5011df0315d4589db084bd228fd20c994f49012ae43232af0316d4589eb12414ee6ab413c60b597a2571fabae0a5f44b8e700b497d1431de40e826ec1be924693b28d12f610b0cecb05e8abf01a097b182c47a4c2c44b38b7fcc79b8c2cb389341396185829ec791fda17e323bc8025f05f21c597617c5225f07710893f123cc547f308fb140be30b19742b16c3d10fae1ec8bd2f9345f0fcc1fc4237d2487a7e1c58ee17c5225b4c225bb904e580a5b8b0c6fb059ea0ee0e8ef851de120a5d7e504dcaa3ef023ef03177728bc8fd8bf2c7618f4b88bcba9e98fd438197a430f053b08d12f616188c98b904d58430b3d42f8a44b71844b77209cb0f546e9a9c7b905bfcbf6fd8f5a0a81a0f70f72b5413d81f9538fb1a3417c1f89a25f0ccc7786fa0e8bd8d58fd218b93719412d633e3f872c79c044137c664026703f34f1fda1fc86d2dc3f4874be3c8fed0bf191de023dc5bc6fefb98be951f855c7b1998ef4117e791fed0bf8c8f780f8bd8b798bb9351972498f26c3792e4b71bb416c3be3d80412faf22fc66423741fc8778bc4dcf3c44b9f298bd1658897a1f852c44bc9698f790f788de89f13181049f8cc89f0af8be07e7ee3fbd47f1844bb20b41741fa50a23f01e5934ccec6f0de46642dc823fa5a2bbe612bc1f9098df1d31f70317a60e3e580c7f10dacbb1998ef0df22097ed0bf19908ee07f21de2f13791e7c0f607f21ee0ff25127e8a70276a063f8d7c5fe298bd788f7c9417c81679761f603f83ee4130326c822f9e47f685f8c8f790097de17c223ec547f308fb8149772d92d4822fda1ef013149fa791fda17e323de4025f785f088fb151fcc23ee1325dd88fa120597694058cf369f313c3331ee823f9e47f685f8c8f790097be17c223ec547f308fb858bb1731ec3f1998f7411fcf23fb42fc647b80b8be951ec02fe5b05f03897617c837e5f06f24e9761be46a5f785f088fd10a97cb23e84c25e87b80fd687bc002e3f82f81c4b720df95c29d2c60740f64b44f81e27c6112bd61eeebd2f45f63f906de5f342fc6645ef85e888fd611f70317b61edc9a4f06f3731fc3b63f9145f92d8fb551fc6663ec0825f06fd0bf190176023b9947f12b8bf2271fb2812f82ff87e80f3cbe0de222fe2405e8a8ee591fcc23dc5ec7ec07f1899cbe0fa6292fa645f7e8f71c31fc61632fac3e87e638bb01549f687bb004ad83fca04bf30041191e7
theorem stop_l_7_2:LV stop_T 7 stop_d_7_2:=mkL stop_x_6 stop_d_7_2 256 4096 24785 1144 0x3c7bfcca07f5d2a122f40000a3c83154fcc35802f20fc92a4000c1608ea90c0162e8b33000010b0b4f225816b2c5479e39f97a5e3dfa6ba503f965e39fe940fe748a97a066218730bd091400b23daa07877e2f0120532cc4309166591d54611bc00e8b333aa8c4bc33f7847e2d69e058602de2cf1afd1ea4c9164024e966a2f04819847952f33a4ca89245eae7ab5a07f24a961e6435cc92c7837e5deef4fcadea5ea8e6f04fc31cd4b52fe11e1bc63f2d5dfa52f34da5a07f265e31fe940feba8f52c352d37817e10d41786f16fcb7807eaef7797e192a5e67498f16fcefefc3298e92a586f14fc748eff5ace61973123c4bf3c3bf067887eba6f2191dfe6b07777eeecfc830d600520f308d000a01803414de49a2abd000a5e1df9cde19fe801dd5f90614df986b0000a737817e1973379067857e754de1925fe6b00f06fcf00fc1dd1fbb9bf20c0d61483cc0f06fc11a0014032012406829bc934557a1731794e6f08ff40248cc0b1e63b93f20c29bf3035800f06fcb309e09f9249bcbb8bf0601378916b7817e2f0f00fce8431cc177f7e453785e7707e4ed8fc3004de2405acb4cbbe3f3bf3f5d47a922f45078432f3049249568b5cc1ad3c5906f282784921641bc04014f28f57797f4f16bef23c7777e7747e2049619dbf04ebf0283c58aefafc8f2ef4fc4b57bc1628651e3be3f0bd5277a7fef16aeecfddcdf9c1df807c5bcb6815dedf932c8ea85e082298b06a788f22f423c24e8922f57757eee4fdc19f8033a7e8fd77a7e4b3fbb8bf597b76f52c3d7797e57787e5a6ee0fccbc96506d29bc77f8eeefddd9f8e9433babf077f82d800008305a53792ff1dd1fbb9bf1d10cee4fc1097f8ee2fcee0fc0b605002448410c1143b6bf20001dbdf92024010b000150040edafc5db9f86128917a76d7ea797a52f3049249568b50178b20de240d7e13e12485906f010048188263b63f1021000328de484841040020808651bc9090076c7e41018020048400040034801588b17559606a801933b5bf2f54f200d84f9635400ac04ead3c960a9564b020566b6184e8a0ed4fc3d4619594345e1da5fb62bf3faf4408b00c2f5487e16a10161aa0da8bbf0b061a0f2d0a0c1234a00c34bbf8036507a1b032d891a5006004e07ed801a093281aacb060476a7eac000966800d928055803500d86a015835688ed4fc882ac01a8006c35561a9323c0120316a45823aa2f0c45a84040dea803266b3d752f6f483d75d960080010d02d3c934155e828324934a0f22492080869079103d9400030b08ea90c00222f53254d578b506005a8000019336b5d63eb0bd207aeab2c24c251ada62202a6d6bac7d7a6c5e83d755963549815083b4bf15eae3cd6681ba792c25083cabd2c060493a2b3c0d92e99e00000002b0503d00001da5f95859781b0035abf00000ad411044c09195223093d52c48dfefca64951ac7e5311604000eaafc8daa583c00049e006fe7e098160018809d52631aa58e613aa76b00300991d58ca88980b036c15058933544c091952230a624abb43f258932584ead7a98033aa3f3cf1b9803109491e945886fd7ecf541bd7ecdaa41e445ea62f31aecefc5832622f55e2f9e49e7aea6ff9ee9afd5fa4f41f7e0b00cd1f9bf1fe615e00992ba0ea4fd5e16207533a492406fb7e04b000992ba167189e125a93c01988c13003d0000104f0002ac000028191445e800022008600509e8000008278001560000148bd00000020f0002ac000500b220495d8c5406125a9662a000066c6485a1bc1f814f3f95116040047aa0579cc9f84961418f001bbdfbbc118280006694023773f25ec60e73f1140a65e600892216010100020405d99f922017657fa4000d45823ab18622d4b30d60c002304924497409e408c149e000778148bd141e10cbcc1249255a2d7306bef163a8bf3a4bf293d079f97983043337e6ed7e0a02997980081259d00240012c041980089e16b660c16801001800080b29596281a042a6064b47647e4c5a4b512011080e5efc593ab581622604023d13090ba1cb9f8261418f003bc003b23f130d0003a83f4650e5afc0000358261d14004c81441320101602803a43fd8c0007a20d5987a075e7ecc4f54981289189304a483aebfd4c00c25247a50ec6fc0b09d5ec468a900458d51c9df8b04ead605809024080bb0bfd0288c92005d69f9569181948c0850215e55d81f957b6328a32aeb2fcc604812682414af242281afc92005d61f951127627e7277e5e94bcc1249255a2d415e23a7bf3a13f289f4217e44c161993f3763f011a435260410947467e55e7617e55d81f957b4075f7e3abbf660bd0001024b3a004b00042aafcc3217567e09024d0482a324202ebefc9108818ff54ebcfc375d7e981255bde75bae3fd28d88ff320b49204e9cfcba2bf7417e4498d75cfdf9c99fb89bf3893f1c39fa60b33adbf02d52616602420a3a23f319d69f957597e633730ceb0ff55d5df9d59fb34c8bd00031809c95f80838fc489816802848305e94b23aa4804185a81e8000001c8df800823000002831aaf23030d50eaafd5e035fc4b56ddfa3007328c18475730cb9952cc358900192a6abc54182a7f118a946000c7547e2a1b9864e97537e7527e39ea8c96fdfb300969403083a53f2d0dd6fc0a79ff540018105d45f905d2dfea856484408082420e86fc88017507e481204810174f7fa144649002e9cff5407a8c7487e1ec601888c8eae654886ea7e1c758a801e88d41818cdcc324aba6bf2af12b48fc91ba5fec61d0440e38fd411b4015606e87e02d0a019242400902e98ff4b5e8b5e86e77e0000e36fc004046006b001b99f900000080411838d3f0001ac0006e57e00209d5001974b7e42110dc2fc045e1f90443aa00cba53f20405d25f92d0dc0fcb5e9018001c65f8000c6002ab000003a43f000463447477e0e30fc0003a33f57957e7e0000e8afdd11fa302220888408e86fc810017427e55a118dbefc02e82fc83a0216a464cb01464b05acb0dbcfc00000438b3f000000980d6020004c2801e82cf3a0281b20e85003200814fcb436ebf2b7aa003151608eac6188b522062641a500c99a146482d0db8fc0bdea80062c23aa48002061646a80326684af21005a1b6df817b2409024d048295e48805d01f922005cfdfea80f400002cf00801b00000a07a000082bc1029f800023600036d3f00a4cb000d02dfa6448bd2857849061048398bf72b7ee44fdc81f816d97e26205bf2c8ea95e01c35f884c2c39f3f073d7e00dbbf95e2cf2d41b9e3f041e016061122c991d164ae92af57217ee3efc8f7057e73b7e3307edb0fc10024180b08ea925487e1030004417a992a6abc5a880584a0c84b1ca9f94d1673a7ee72fc9ce1fa600b6050408b68a064cd67ae9bbfabf541e1cddf81c1df8b14d4e6cfc32210081028b01ea8032602cf2ae6afcabc41a7e107957347e5ccdf820244bd50193359eba7327eaf145df88da4fc97a0f04a5f8b11091292c8468020f1ec5a1b45f8286981c65f94316a45b4021814398bf24984a2e60fc5927872f7e15359e1cb9fabcd4ca683c72d7e4c1272c7e4b26889810805395bf0c72a7faa4ce52fdca1f9393bf2c0484a38c3f2af2cfd5aefe55e2832fca10792e4cff5c95f8492a5899eaf14582bc9745e3cf782bc0b2815e593c95d2c9e22f433d5e04f78898b923f22c84ae95e26a061320c240920492440a7e5a1b41f841e391bf029c89f9c85f8192481257400040a7e0cf52efe019e6cf7e00a7207e71f7e064e3cfce3afce38fd74e36fc71a7eaf24817197e4ab8c3fd33d5c55f9ad9f9381fa0c3f4157eaf0607017e32f7e6ce7ed9afdaf5f8127177e4b3a5c59fa65aefe0892af3a4aabc182cf05b00d98fc0a00262dc15f92ba0cf7157e5a8764e08fc6bc7ecf0b25d164ae958ccc816fc09a93f32d51e06644c5e92d4003266816324d0149e4b405ac96855ea2f49656f34d4b8a3f17a4abd5c45f87a4b1c4df9490f308d02e20fc18000046c01490f30012bca6815e0c002361b2df8148662400930592c9f824dff3262af11388bf299880149b607127e42bf30e20fc435dcd5fa040c026c014260b388bf7107eaf2005316448ea94c06ca7e043314c586626591d54602d4006386bf2130e914591d521815020635824b500062089302c7ff920c58482134482a32420140d7e4886c87e02e1eff4801893063280d3028193041c39f90800012400092e18fc3000a024f0e1afc0160001abc5a83070b7e403c2065d60013019000001c31fa3293385bf0092c00108224090927459e26efe4d081e384bf101aa01933428c91d0bb20024d0a32481afc8805c29f95117a0000007097e0001ec000003843f5d2a5a3c047077e44b0b9932c013442280917a00009c19f898281aff31ac0144cb6949e1c1df963a54ce0cfc200480411040d7e5a8982010b017419c60bd141619a30228498b82bf22c84ae833ce08fc828fd04df8035dbf2bc0062104990616409042689054648408800a818ff41317037e4741612baaf26a0604d41801a051910e8bf04012689054648405c09f92211031fea81e800084601c05f8000824fc0016b7e0281e8000001c01f800163c0000088920493a0e02fc8cf1c01f89045f90085bf294c10f7f14c246224991ac7f9908dfefda108ca1bf9f9093d1662d2c3753f31834c0cc8eac619732a0c1d2535cc587bf92a45b48c9a8323135000cd037afd99241bf5f8a8536a90dd2fcc6dcc32496fc7fadf6fc2087e06f47e00001b91f806d57e0005034cdeefc001006137bbf4c8600063110a07a14c00040efc0de6fc04df4fcdf2ff337bbf00000dc6fc0036a3f0000df0fc0a48f7f126f77e1980a736f67fa24c001b89f806d37e002deaff32917a4b51bd1f8de6ff3d16b983026db7e6d27e12580020de4fdbc5fe6de0fd46ef7e6ee7eef05840212490dd6fc6e17e268a03264c39f9342779200e8bf0a22c800000000006d17e000220b4280c9ef643a2fda3703f053bc9082ddafc904244d018c44410cc5f9342779208210421a299341b7df829de484016ec7faa03d0000003683f0010460005adf81407a4f3f8006eb7e000367bf00000005adf804dd4fcdd2fcdd0fcdcefcdccfc6e57e42f4fcdc0fcb723f8cdc6fdb89f856dd7edb4fcd9cfdb2df95e8c0140f4000bc3f00006e17e1b81f8486df7e00366bf00000104dbcfc000000888882300003663f00000121d036ebf0a0193dec908db8fda0010b7ea069e9ec0036dbf0000000db4fc042df800000a6d97e6d87e07a6d77e6d67e44a5f897bfece96d57e19b51fb69bf248da4fcda2fc495d03c4fbce92bef0606d07e6cf7e6ce7ed9afdb31f94253cc12012c00d96fc4d02d94fc18002a799096015789b29f89aee69e8000800c4b046c97e984b046c87e98006328308000010d80fc0009800358080013026c77e6c67f98003613f000d7efc00d8afc0ab000d88fc00144a798522f40018c035f3f005b0dfe635840040c7f9801d1109651a8b660c003a42c81000103613f8c0035ebf0002d604600000049b05f92ce96c07e98d7efdaf9f92c00d7afc6bc7e46cb5dbf06083c02e69ed698cc90a983314c0003186bb7e00800611031f922643044c00c620c02b3107df80b03a99d24a60580ccaf0bcb68220f3f049210052d9830401022210bf049210052130580519a645e80018c035cbf02e9071f891302d16bcc002a3c92d49ff91e557a0d3fd52daad9ae9f964abd065f8e92c5d35cbf015e35c3f35b3f5d20c3f4157e2bc180197a8d95e0c0d66fc3563f05132d9ed70fc282de4cb23aa57806b47e46c20049addfa6592baddfc80cf6b67e16a06ccf0ea800c80035abf268ab140f7fa4006a2c12ea30c45a91031350003266851920b444515951160495d0033cd6afca01e14c80d92b2c4c4ac082d7419c6084a605e84045093164ffc8b212ba0cf57b5a3f0828fd04df84c07800aafcaf03d000108c0359bf00002093f0000022248124e8359bf233c65e21045fe8203c7b013593f358bfcc001abdf8006ae7e006b07e008800ab0005129e6148bd0006300d5afc02d3f30d6226025602d10092000096519241620800081abdfc6001ab1f808011111156000000025932fe4b3aa39fd31ab9fb56bf52c00d58fc25b3a4ab60c0f64420f0054c2d10fc826357f5888354984169df8af571e6b35b0f496a11a3d4b0ca3feb68f26d6032ac6b618fffada50032a6d6bac7d7a516d31e3f185dfd78f354bf6d1e4207e76248bf1078ea9f8823c5b52bf06877e76126657e4b355bf2cb8fd1edb2bbf6557ec2cfcbd2fc3b63c5b78f16de3c8f1705f9699f9b663553f23cec811e2da95f906867e2cacfca3db6a97ec2afcbd0fdde3c8f6d701fad2bf0009e198064f573d5cf44f3a051f1e7ab7eff9eb48fe3204fd4b27e0fff0479d4cea3d1825324979813d0342bf23ccc95d6147e631795fa3f9e4c6ab7cfd68df88f4c4f0a9621a81fb423f024cbe1fb413f1106a930c26fd791f8b44fcc66bd5c7ec612c5f87aa44cb00fff09e5a7dfb41bf101bf2f4cecfc278327ac24fe316bc6fc6bf916447ab7afc6bfad0bf8f4104f2c0ea6749209b4f3f1278ade3f578044cb2475532a01607533a494c2211153df84316536901110b07a8f1a05f96d6117e5e77e2ddbf5a07e0a9cfc30fe017a566a87e10cb06107e8f30fe5869e96b98d50fc00c97559600654307bf5e27e1af571e630a9afc988ff4950404419ac2ca00191d58ca880600164793164fd479a9dfb403f16647ed60e7e6316e9facfbf0247969836a77ed38fd9fdf86932eab2c1aa4c306bf5e17e2cf3f319af571e630a62d956a67fa5406a47e4b4dbf16637e9b2a3f15b97eaf14c017a26591d52c811e996ac18fd1e57fda95fb68f01ffe4f2261896997ecfafc404fcb26a37e13f4182dfc62d781f8d7f13e36adc3f1afeb3afe3d6a47e0fff0104f2da99d24b22789810002dbbf23d04f00000d6005400009626cf8fc51ff422efbf28fe5b67f1822a4bf27a62cd0132ce888c454100cb4418a90fc01611d52182d730d46fc6987ecf6fc019829faef3f5b57fa35fc151df930dfa583f0cc05fb3cbf69400ca9b5aeb1f1e88b541f7e4082796423c8bd08f6977ecf4fc400fc86b513f1603d6097ebccfc5aeebf1afe475a85f8b1affa3fc192b68fc6bfacdbf5637e400bd08f6967e592ba318aad9bf59a7e016408fd2bfe7495ff2c6bf800095efc323c93d31c7e47b48bf68c7e066a07e22693bc234fbf69e7fa285f0fda75f800ca6fc053b7e5305f88d28fc8b6907ed16fc19a25ab19bfd2d5de49271f9231e7e480d32fc541a71f803293f0f5de2469b7e2a22da69f8a92631b7ed26fc8b68f7ed14fc6997e0018d30fc48d577814e9f9301fa573f0c925a5df9a59f88f8fc2493017fad2afc8a3fb473f6897ed28fda4dfb3abf02ca2fc63cfda49fe801b27e6517e011de14d5f800c69f8909346bf0100220364fc941779004100424300d22fda41fb47bf68e7e6747e00c9afc14d1f80002d57e346bf00000017a9f8003463f68b7ed14fda25f99cdf803263f05337e0001878000005c57e0050192df80b624205603443f06001b50c6afeb0cb40bf6807e4ba337bf0c94fd925fd6a8f0005317e0343bf6867e36114bf24ebd4d47ffa3c1665f8ac9a3d9b9fb043f5dc7fa8c6bfb42bf6847e341bf53413f16817e5b243f6077ebb6fd4c1fb3c3f0d661fabff5ac322a59562436807ecfafcb3fbf191dfb033f5da7ecfcfc5a866777e8d7ffb3ebf67c7e51fd9edf9815faecbf52f7e59e9fe96797e5977e35fca4319e1fb3bbf06357f5b20bf2c188bd01811f8015837fc0a5afcd925aa30ac0f400000006467e0002963f036057a027ab124e8800000015a8278d83201014000ac0f4000000ad413c06c180a2b03200ac8bd0002b1516c1924b142b069e80000000015a827b61300142b22f4000000015885a8278490053a59bdfb01bf52a7ed92297f58b2287e47ad78f66e7e1809faec3f68bcc9645133b3f2f4980c022d0a84316d28831ac14c866d7e01848b45abbc192adbf290bf092c174599d5f88ce8fc6737e0299b1f81b19bfd66a7ea6697eef1205f99a1f966727ece2fd9c1f94319bdfb373f2c02fd58baefc8a0293bf1668562f540cd6fc0d65830849242d93f160df885267e403a0a019a13bc900e63f52443a4fc8409a292bf02c062af40bcc336bf069a88a1f8ab03363f66b7e0624aeb003f5d67f18a82923f0d2fdf8496513353f2c6905a9a291bf18796d28019b8fac16a8c31e45ebbebd7796003d018f2d5911ed600c79481f8432dbdace925b226697e408108a44fc3097e5b5de58019aac17a56687e01b016508f03654432c6955893d565808cccfc0002b021b2acceff4b0749f82b333f116400000a3efc000000002b323fd3c07ecc4fd97df9523f57fdfd78f51b7e6657eda3c780fc3323f006617e22787a2cabfcfd755f8331bf00daa0018749fb4053bc90a34fc805979f9074507e840400000413c0000d60000014d61b313f27b30bf052c77d6000228cbf279340b303f26038f15605cc65f7e00bfafd751f828c3f25f3f0c5ad601823ab18622ca21d27e58d20b5345177e20f2da500c99b5aeb1f5816a8c31e07a18f1afeac27e88ddf5ebbeb001912af43604f02bd1b655ea0f3f279611e474104f2f423d979fb61c57e5800f5b1657f1f85d37ed917a37fc1b637fc58b62fcb00fdb2005e8478001b0021967401b018005167e0000000032ebf0364fc0040056281e8000000000d83504f6d40000406000000002b1002480105a8001b2ebf00000000d8a2afc5909a905fb7e00361971f88f0459588f16985fa7eba4fc1451fea3d96dfb2c3f000626151e061108820880824364fda13bc900d8bf5d0832dbf0fff4c84782255901ffedaceb2d3f24b2cbfae3262d83f2bfbfadaab4fd35137e744794ad7e0fff201b1308bd06587e8f02b24ae91ebf2fc1745fabc7900028f0365d560074b512008913405127e2ca22364fc8118d5f9d56580a84057e7e2bd5c79ac21b2a27f4b09847834f5df5ebbeb0203fff40063d30ed600c795117e8f04cabd47a34ca01b00b13123aa99514cbd02658568b5031441f82c2e932c8ea90c1626c96fc80d590c593057d7eac06297e19758192a981b660c9dfbf64a7e2b5478c6efc22c091ebf0fc015f1f958dff0a1cfc6577ecacfc6d8a1fb113f2c36497e8f3a63c7e05f77eaf6febc79955fb68fccca6fd921f86457ec76fc00becfd741f8af4fcac0fc1435f92f5f85401eab12a4dbf0efdf87a986527ec8efc019911fb1d3f024f04abeafd73df8af2ff631951f80ca6fcca4fc318cdf98c5f887492ef20c758c1fab173f77b5565f950b7e978fc958fd2a1f9231f865201f962c7e6267ec42fd869fb0cbf03a2f97e6517e418ca0fd93dfb273f326bf1931f80ac96fc863253f324bf6487ec8efd8d9f857a2c5f47e0b9cfc2b1bfe050a7e1b6257ec40fcb6929aa3caf0fc5602222049a16bdf8ad0fc0a779210016247e48428e03f209111b27f589368b018800c8cfd58d6c3188dfe966457e6447e001b6b3a37fc18b5cfcacefeb6aac3f2a0cfd2e9f92adfa53bf245bf0c0375e990df83d909f9905f86241dad901f86ffb1fbf18f9fb1ebf6eb41d7e18c78fd8edfb1d3f05f37e0b9afc00a0afcd845e8001bfe2b22d4000c222b8bf2afbf317bf35b16bfd1bfe12a9f8662b7fadb0fbf30c3f0191b27e6367ed2b6397ec70fc36377ec6cfc8eaf93f5cc7eae0feb1bfedb0f3f2bd0dff1222364fc868c6afeb006680adefc15e3cd61036c3afc9649a31abfac018415eae3cd610d956347fa54126337e482d1411f883cbd5658066d6bac7c7a6c3193f2c2756b01112102c62fc8345459ad8a0efc59a5116307e408c5efc92b015021b2ac38ff5b5015f9fabc7ed71911062e7e4082bf3f18b5f8dffd63c808ac346ff8671e5b61b7e46ffe94458b1f902315bf246c054202b5bf0deae3c90c54ff4d8627f5b4217e81afcb6297e18a1fa3c890313bf283bf2f423d899fb12bf6247ed8691f96c46fc007ad8b2be2fc2e5bf6c8bd1bfe0db1bfe2c5ad7e5657edee60d889f8d6cc42fd881f80330fbf61e7e4c3afcb01042be0fd729f88ad4fcabafcc38fcb6c36fc8dff20017a0c34fc0003600432ce8006197ec30fc5697ed8dff4a97e196f4c22fd841fb073f3063f233be7e8f60c7e0c06fcbfefcafdbf8cbf0fd7ddf8a3d5b0bbf0a02fc001859fb0abf760d9249122255c65997e5ef7e1bac232c3043f47b013f3dfe2bc115ee7ec28fd1e4a3fc62d84dfab26c9849f90106117e6107e63181df97e9fafb3f05007e257feb30fd7b5f9ac518251fcb07bf5605c626b03be7e0823073f2460b7e5c758c1afd819f8aff3f2beafc0104b17b1f8947f60c7e4c16fc82316c0afca3f9829fd67bfcaff947f13fdf9eff015ff6d825f9eff2db0d7f26b8d65dfaf5bf6087ec0efd819fb02bf300bf005f47e09fafc0000017a9f8002277e3023f000d80aca180dfb013f2c02fc0404fc7e20244efc55816007e8cd60b63c92b2c7795ff7e7bfd7f9f958b0ef56bfafd19eff16dd627dbf20dafe3f3dfe000dff0422fdbf25fa7e4568c28f3602fcbf318567bfc592b8db16c7888117e1f97ddfafb3f5f57ebe8fc0c62f9bf2f93f0ac8b3dfead184fa7e02f8bf5f07e02bc3f006ff856205ef7e5ee7ebdafd7b1faf5bf00005ea7e00000009f2fc1b0055e77e462b292481ad18027c3f05e97ebd0fc3648a6ad4815935e77eaffd3ddf95ad19258611afe6b8c9ecfdb5e67ea9d646585dc7e8f5d87e6315c97e242f2bf21afe8f16bc8fca06bf9b0bc6fc8f5028f176df9749fae83f257feb90fc13d1f80235fcaf13f12d58f000220bc0fcb47a8bc2fd769f8b5d57e8f5cf7f8f1525ffeb8efc016e792f03f2d1ebbefca3f8d7f23c5aecbf28fe5de7ea4a3f80ae33f15ff13cdf8d7f4785b655775f8d7f2cbb8fd76dfaed3f5d97e5d77e00b9cfc000b8afc0278bf00000c3c0000022ec3f2ebbf242a20ac13c1f8c3c2c0abacfc8f24bad4b63eb02c435fd755f845815751f91e35fc580b88fc2b5c78d7fac513bdf8d7f0daae9bf1afe58a2e93f4795a880361745f91e158d7f16428f0b1f5a3c45845d07eb9efd739f8ad51e2e6bf2e63f0ac8b1afe523c05c37e15837fc09dcfc1b2b96fd729f96102e4bf5c87eb8efd719f800002e2bf0005c47e05c37e0004ed7e0d8029008920c4ec7e00bd26591d52182c51342b12a35b0c5709fd66a93342bf3fac07a00b84fc1078000000004eb7e0500026b000b640ac07a00d92b5665596edfadd3f0650fd000273bf01705fae03f6d56b1f800ae300094cfc35ab7e0d7f46b7efd6f9f80c35b22debf5bc7e035fd7316edf8009ccfca5c3f5aa7e22affcd64801269f86a57fe558c3c6305ba7e2dc3f0005b97e2a20b52fc2fff0d1e616e1f8b6efd6d9f80c16d5fb6b0272bf25bbf4a57e196f556d1f96cdf96a1f82d1afe07a5b27e00b5efc1391f800061e000000002856c9fd600189c6ff5b0187d6d28019a36ab02febd5030d140181389f91b2ab62ff5b5015827fa4aac00c35b0c05b07e49580a9a36aaccfebd288ad7bf2045ae7e49580a810d955ad7fada82bf3f56dbff6b43c0b58fcb56fd6a9fad4bf5a87e00000000009c2fc0d80250ac0f4000000015f9f8004e07e360d40092040415f5f95616cd603d2b2969df8300d919565a07eb3efc1953bd7fa2ccbf000057c7eaf6fc004dc7e02d33f5a57eda9105967e082466abc35a47eb46fda2329689f8ab35b0b42fd5e462d03f05987eb2afd641f8b0cfc15e9f87aaffc26dbf25abf3592049611f81265f86b5877afc63059f7e0d675fe80b28fc47582cf3f005797e1ec655e2a0c859d7fa4605977eb26fd63df8ac2bf2ce3f501868d7f09b4fc968fd291f865b2566dfeacd3f140b32feb2cc3f8d65df8000af0fc004d77e00000000106df81659facabf5947eb26fc0000002bbbf00004d67e0000000000aecfc006d400ac2c93f46b22fcb18fc036a1641fc6b1efd592ac63fd0015d5f809aafd351fb6558558e7e0d611fb406c8000ac503d2c63f000ae8fc000002c6bf6c0a032258c7fa159401ed6003201b2a9a6fc86caac5bfd21000000002693f6d401629f8201d72ffcae6fc036282095832cbff2082b9bf2ac2d8355897e495807a5657e7e0c0362800012c43f8d61dfd72ffc00005727e009a2fc01b01412c33f8d615f8ad65ff860565847f1e9418ad45727f1856a2bf3f8c4d07e036a07a0005837e00ad0fc0267bf0000002efc000028405837f5800cd61339feb602efeb69400cac13facd1b28400599fd600cd7a50065605fd604cd7e41b2ab00ff5b142b04000000998fc6c1900015f9f804051682b030d66b61abfbf24ac1a56dff595f9fb46c46afafcd657c7eaf6fcaf4fcaf2fc32af0fc2bbbf15d9fababfad5d1fe95cdf8ae4fe35717eae0fcadefeb0215b9fab6bf56c7e1bd5567e4cb7e966fc946fd5e4877e1812ad6fdb56a7ead2ff4a2202b43f02b0fc836b0c4159df921011599fd60403655595feb6a583c3feac0fd5ffa653f0c4b58c3546ac2fc1d8ff2b23f2d3191afe992fcab1bf0000001588125a805621589fa32c098fac16a462ac2fc158bd0036263bf02c2d8ff265929ac7d6059158a07a00001583504f0006c1a827900080000000098cfdb0050007ff8098fac2628ab03f8c563ffd30abefc1579f83b59d8ca86ad4d568c262bf0abafc6eb10cb458309aa43f0b234a06209074500cab8fc400254fcea81fa00a0fd12a0b690314a2efcbd0796030d0506027450061a5dfce8036507a06c032d89d14019004e07ede9323c06d23c120c5a91608eac6188b15571f9026c68b07b6d28019336b5d63dbd11504032d10602c23aa432a43f00005a0b2780036abc544402c07a55b7e00ab2fc000041e00004a9f800000a255b7e58d20b5341e5b4a019335b5d63db145df801629b6953080ab4fce9b2c054d6d758f6cd026288aacbf2045587e74d9602a101559f86f571e488365555dfe9141b03d0000000036a5dfc0d8600283607a00000000aacfc01381f80006ca0803cb08f1d9521f84fd6c5e8953f3b2f4a2efc2780f71e2dbec0002efe4e07ede82001e2d88047a993f2d8e9479f89eafcb67e3c5b69d4fd37df91e132c2a8bf00110623c59278bb001eb6c7902180a98fc953d7e2a3afca87bf13a5fa6f3f0124df923cb23adb1e1ec1555f8242bf02109162a5bf1551f82a9bf0006ebfce3c4bbf96c58315ff47a05bf221aa83f2c011fad947964fd0a78fd1ea56fd471f92de8e3c8f6d3a1fa6ebf0985854f7e002ec1a3c59ec93c1fcbf001eb6c788f3b4177e244354e7e585527e0ea9f88f07a0f28f2c9fa14c5f94a9fa8dbf47a873f25bd5017e4f87eef1e2da73bf4dc7e0aa2fc2a83f2a7bf0a9cfd1ea8cfc4a9dbf5307e12c7e45147e286bf0d40df895007e9eefc5a7a3f56ff9ffc494e67eadfd36dfa653f0fb0b63f97e10796279535f85047e2480106593c006d12210040090c00a90fc05a02c9e000db8f16c58302a63f2a5bf023d529f8a92fc5487e4f0d515f8ea9d3f52f7e12b7e8f0192a3bf09faa04fc4a7fbf4f67e47a79bf1aff33fc18d7f09e29cafc6bfa6d3f4c97fa141aa33f5457e497a55297e582863f0741b27eb6ecb1511faa1bf25427e1806c09245397e40888a82fcbd765b5b00cd2efede9d7fe3c01c585008f10b29c3f0001b20d3f06d1614a1f8065b2a03f53f7faecb136693c0309fcfd3c9f84bbf96d4f9f9c7e8a53d7e53c7e53b7e0d4e9f92a72fca9c3f2290bf5267e51f7e51a7e5459f92aa16ff49f79d257de0c4e47e4cf7e29bbf29b3f551a7fa0f202cfc055f9543f2917e5357e0cbb14d1f8a66fc2da993f0a5b0d4c5fa983f52f7e2765aea93bf20a14fd3f5f8278bf054b9f8b6c49fa444cfcb252d7e0c135df84bbf8360c8e8b292bf00f5b1644a9fb620f349e0190d9a5dfc52c7e6f412594adf862953f5297ed8b5287faa4efd499fb610a7e5a92bf01e8dff16da7e3f09e0fc37fc189c6fc99cfdbdecbd360167e44cfca3df8214fcb079491f81a823f227ea91bf6ca44fc6ff822245217e58093c448840055f97aecb00334bbfb7a5207f8f02da0f1ec5945df88a2248451f7e5834004267e5479f9475f9471f8628dbf24ea8d3f0419fb603d6c5197e28c3f028bbf27e925b4fb7e13bdf86ff831389f9335fb6409fa28495167e40402663f3618b06c9e1455f83680d89e847a8a3f000f423cd88289bf47ebb2da4f0a24fc066977f6c9445fe3da1423c365107e0cb278000400d9065f943df8a1cfd435f82863f285bf50a7e003284bf5087e4a0efcb1419fa82bfd76585047e693c0c29f4fd3b9f9b132df9315f92effadc3ff38fd0af5037ea04fc0dff204b63cbbf8dff2d863c8bd87fe0f1e4de89095f80ed059f960bb1405f91ea00fc5a7fbf3dfed8b4fe7e9fafcec6d3f1f8b4fb7e7bfca3c9f4fdb178f177f362f1e51e71e4d77e4f97e2485793e1fa7bbf4f67e1bc788d965dfcc78b6f1e4781b178f3645eb60f1e37a7613d5f9364cf2008f4f47e2d3cdf8d7f6c5a793f4f17e76369e0fc5a77bf1afe51eda773fc78b6fb0005dfc9dafcd800086235fcb27b62f7de2c9ed0b00d7fc784c023c9d8fc1964f0000f463c2d88a003d01b17a9d6fdb57658007a2703f092753f1b19e4e97e4e87e5b273bf2733f069cafc9275391f81ccfdb138df89c4fc07a09c2fc0002703f2efe2123f26fbf0a0c3f40a7e82afc9bcfc9bafcb64dc7e4db7e0d369f926cbf26c3f4d77e1359f89aafd351f94d37fa5349f864d17e9a0fc93a99efc0d57ed899cfc4cd7e4cc7e06996ff45dfc854ca7e992fc964c87e1bd4c77e5b2c9fa298cfcb61a1ff8098afc49c781d6cee3c1b66977f0d932c11e45e8984fd1e4ae91e4c6a972fd2d9f95ff47912c1a93c00260bf12f5f8970fd2d5f8011e4c3f90c92cc3fb605a93c988fc0b62c8f4c8fff2098b4c07e530df93c4b77e968fc04a27e1211f88fd6ca93cae95ff3a4affa3c6bfa803d155960064c26c35eae3cb6025b549fa485941c7b62f5b2f44938fc34c27e982fd301f94817e40960978fc04d02942fc1920df87000a079600 stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3:=rdLv WT 1024 512 [] 0x1fa5c702a3f83d87ec0a8f6cfb0fa1fc7af025f88a3de0552fcca9d1b60fc847e5d86f25c96e376a2d8bdc7e2371ec55117d0ef13297704096da91125f123df94c5e8b2c44bd0fc1f6296a113f83f12f8897c1f878c44bb0f78bb8154bf687b8088b7328fb04097650896e24317e2bf125e88a3deaa3fcca2fe44e027f12c153781faf98fef51fc6112ec82d45e1798f64ee3f08a3deaa22faca3de0564b9b878fe6cb1fcc1e37c8cc85f1147f687748ca5f56584b380e1caf1871bc378e98fb818bd30751789b63f2638ee43f1fc436b2ec1be44527e4b639e4552fda17e3222dc1deca2fe44e22ee4812cec17b81dc0fd83dc1fd902537c3d85ff6c0bdafd8fe35f17f8a3f883dccb25bbc47b87ee4c147f07b0fd82b04fb0fa1fcbb02ee551fed0f7808fbc08ff088fb8a8fbc099cbef398f7e6f1fc451ef02a97ed0fe22b112babde3f66ec7bcdba8be46f1f906c5d80aa5fb43dff404af2a98fb9b317b04097e111f62a3b7fb02deb3e3f902c7f4d78fb5771fc451ef55117e591ef01632e71ee37e6ad45f2118fc64872f03b63f9145f92d8f7551fcf23fb42fc647b808fd651fc4ae2fc89c7dc08fda91fc222fe247d8a8fd591fcc23bc5ec7dc2c5d87e1db1fc8a2fc96c7baa8fe791fda17e323dc047f1db8fb14f1fce23ec837e5f06f24e9761bcd47f328fe25717e44e3f6047f548fe1117f123f442a5f07b591fcc23bc5ec45e87b80fe9a71fc7be3f48a3deaa3fda1ef01717714f1fc4712fa7473895c7ee047f8447ec42a5f9647d87bb1d03f83b62fc96c5bc047de047dc547de062fd61eee1fb2f4a1e3fb9ac7bc6d8f7008fb8a8fbc0c5ddc6ce5d799c7dc6b8f76bf1eec3b327c3b636e58e025f9aec7df318bd8a8fdc0c5fac3ecb1dc5d4023ef023ee2a3ef03177717397a8d31fdcbe3df96c7d551d05dd837c75549d5841a33bcaba2576106acd78caa92b8cf8ff31b4bf1e47fb42fe323be02827ec2329ea17dd47f076c77c8aaca6dc37c8ea5bd85165790bee4ee047e8cbee5ecdae3de5c6a2fa3db1ef61ebc09ee01549f8953a3ae1be4b92dec1bb11dc6511267e51ef60f79378154abd80223af13024dcc17a9ee07f640ac9e707f238797e3187473c070e47c61c6fb074c8fa1f909bb42fe32c11de07f651ef640c0f703fb07bc945ffb604eebf662f6f11efc9417684a8bf3047bd76063f860ed96f07f551fe791fed0bf8c8f7808fbc08ff088fb8a8ff308fbb2163ce0feaa3fda1ef011fb811fe111fb10a97e591f61eee820fe587bbaf4bc97d8fd36f1eee16a2f8cfc7e6109ccf40d18fe43694f1d517a1d71be306025b6e46ff28df1ef19f219d95f1871fc1be722ff8b02de88e62dde237f25056c2545eb046faec0ae886393f8f237c047f308ef858a78088b70dee820db3c8ef0df011fea91f7151fe22c97e611ee1bf0317eb0f763884f911bbec7b1e46f808de92a4beb08ef818aed87791c8a6ac0477aa47dc82a5de062dc0458dd0decd531f4b0ef72159cdcb1bec9ef2b8fe4729937631597c52297a8bf1fc48bb2ba3263f80630caf21b4b38ea8be0eb8ef49183013ac4e4f2ae937253f92c853d2794a7f2390a7a48f795e172196e1531f26fc7e22dc647524df8ec85ba0326578e47ba2398bb788efc9416d09517cc11de92bb032581931beac6429e023dd261639c32637d58c853d240447718f8f643232ac3ba4ba0849403a4f05f20c996760096e496527c63e3ec86465ae062ed61f6c4972938088f715317d61ddc8275882e4f3578ef16e3f0447b9054b7818a77209d615593c55e3bc599906e2c3dd8e16b3e5c6e3be68c77838cd06786f6383979e2f17fc56827ac99f27bc4ea2f9a1de0262ddc827588264f07e45730b59f4a868265d1e47f685f8c8ef01317d61ddc827586265e07d30b5a339f8d6e3daa198996a8a71dfc463be28c7f06f808efb495b957ccda0adc7545f83ae37e306401694b82fccba0bd1df1f4791df011432de1fc43e37fc3e82fc0208ca1432577
theorem stop_l_7_3:LV stop_T 7 stop_d_7_3:=mkL stop_x_6 stop_d_7_3 256 4096 18954 1917 0xf7b44bfc066fbc00648bfc026d9f957cd93f38f2a517feabf1e13b7a6ddf834c924092ba00067a2a5f8800f576000f3d802ade03d50064c059e566d9f95789b57e9b47e3decd8bf557a6c5fb43658479120bd0780edb16003d079d97b8f16d917b8f0604833f4543f1b1a2c066b600320f9b17e04d9bf2dcd93f38fd56f1e9b17fa4dfe6b1fcd3bf47dbcb7cb7f360fe6bdfaecd5bf9a67e9a57e2b348fd1e9af7e04d53f10e7f062c2f29a37e592803004f1257409e9ae7e0e6b5f92e84f5f78329057e8a77e13ef504f2ad8323707e10f7e12d80a9ac7e1cd5bf9aa7e4f257533cfc40a27cd4bf2734afc9749f799047f14cfca8bc4b6a279b7bf10e7e496075409a77e9a87e0625d27de427aa40dfa295f9ef0625b504f2a36e7e10d7e36205269dfa699f8006334afc8b04bbef151178a8b62a0c92c28073f84f249024ae922f213d45e4c9027e8a47e12da827b6086dafc218fc1413b7a691f834c924092ba00067a28df84b6a09e001e10b7e00a11e9a37e13c92a533afc27925771e2d745ae3c19202fd144fc42d741e0012a7e01daa95bf27fe47aa17f99b7f334fd1e50cfbc294bf1613a6689fcd0bf02671f82681f96ad2401fc503f6ede594cfbf0c3ef56e645f840488a50fc741603083c04e84cf3f004cebf141809907e11091292c8468020f1ec4d2b07f0c14c593ff02671f800c923f178a82923f0d0f5f925a8308091148df8917aa00cd97a6ffd6789987e5ea85e43199b7e45efbc5800c89791640bf59e978bf40e64fca40fcb03a6d8fc8843f20af080911489f8e82c019a4dfe9997e265df96d01bfe4dfed57e3c263334fc8b249024ae80019e89d7e20002cfc055f8003cf605080910a3df8917aa03266b3d4a665fabf57b2f4d9611e45eb62c007b8f16d917b8f0647fbf44e3f6c804a5f80ef41eec0d840488214fc741600c3330fdb29977f8f683cbd28b127aa79602532afc023aa2f02520fd5ec909644ae9983f478bd4c11209104b1f886473f859284593a4c49967e4b1328fc2178095bf28f1a02c59957e19328fc160f08d050024b0900024874010a7e141ed5060088489496423403d89473fd368bf107911220efc8429f8824a4b2a3efc08d00598f7e26fe3bfe629fa8ebfb79f29fcc9bf98e7f316fca91fa85fe625fa8e3f9887e8f096bef25b54c93f0cb23e9917e89a7ebef6ede4b2429907ed506108997e2d0419f82009e0000009b0000083c00000531efc398e7e04b00004d84d04c6bf98c7ea1cfe98001573f9316fc0491bf05187e43c7e062d48b047545e188a840488a2efc48bd50193359eba978bf483d75d97aa2f13d314fd312fc0f44bc27e8179df7800f59e4bc5fa4e3c813c00e9b5bf578813fc7e84ede9887e0d3249024ae80019e8967e203d409e000f3d814d9611e4482f41e03b6c5800f41e765ee3c5b645ee3c408fe7e8957eda251f8622fe991122b126fc1e92106ad8624c1122e089f8a9e0a09877e45e096012120000351784d832a5844185b10d74505cfe0a9f8004104480b3a02005a80062c924ad178b524405157e21964e3f5fc46bf7317e3697e19847e4dfc245fc11e098a08f4c217828a3f28f2615f92780351e2605039867e9b660dfcc13f8227e7de5b9767e43450c404019747eba0132c9fa124c2bf0873f88f125748f245eb1f8fe231fb983f01b43f4789a611f873f91e09e9ecc1bf23c0193d28f178d7f09e40bf63edf8d7f88b7e2fd11e409e074d9dfa6202fcea3c2f4d42c1e423c8ecc13f1600c9e8bc5ce7f22c817ec7d3f9cff114fc5fa09817e9807e581d3667e98803f3a494c08d2d444004445820fd5ec1cbdf8a24fc59a522fe19044ff549a561fc0fbfd53cb012129112fc8bcb3f565e45e12841fabde961308f069efbc8f02039ff40025e2fd67a5e2fd11e75cb9f95117e8f03a6cafd30fe7e751e17a62847834c924092ba00067a221f88097f7e001e7b05132c23c8bd6c580327a2f16d917a2f2647cbf443bf6f412fcfc03b4f41eece925a60a2f408f095d23c91798f87f10cfdcb1f80d91fa3d401222883f10c2c2e932c8ea90c16a52fe2579f88bf89bf91f240fe3ddfc42bf86f7f0b8fe55dfca93f72b7ea1efcd8df87ebf9477f278fc7ce7ef92fc444173f95c7e45fc2868f9677e8847e3bfdc3fdbcb4d2faff5054fc22fef78fc534be3f0d4206599f917f00477fca9106fc8bc25edf86b0a6fc80322fe4b2bf2a47ec413f42fed3fe529fa3d4bfa5e9f89737f2c8fc009227e440bf42dbf050d7e43a7e348bf801ea93c18522fe0f5312f2fc1a5c9fcb1bf00948807e45e220d29117f0e5e9fcbcbf95d7ea7a569f8b09567f2a2fdca9fa863f2ca33f93a7ed9787e1cfe9777e4785e1e99627f4f8f67f0dafcfbcd89f87dbf56e571f868f2bea0e089fcbb3f9617e5c363f3ef52ee7fe917f0c8227e24da2c062a78a33f92eaff45e019f23f1a245fc910cba3f211069412e6fd2e4fc003149ff242ff66ff833b1eafd27fc353f8557e394bf6ba7ea12fd0e1f9025f833e07e3617e492fc3e9f835bf20147e00efd27fe8fff83e5c5fa5c1fcb7bf4b33f0e5b9fa589fcb0bfd4b6bf96c7e93fe5adfcb53f9697f2d0fc7ffca59dfcb33f22fe1cb2bf9647f2c6fe589fa585fec993f369fd27fc7a3f8697f0a4fe121fc1e3f8357ee50fd421f9b03f0f97e117b05cfe0a9fcb03f4c45fc91d21788b500030890f4fd0b2fd2aaff527fca83f4a63f03e37e2515fa4fdfc9cbf49a3f12befc395d7fb4f4acbf95e7e95d7e4acbf43cbf9547f29efe511fc9c3f95c7e1c113fd53e2f9611e45e853c006453c8bdb6fe0c98f37e3bfe1a1fc2a3f207277e5077e5908fd35f7f6f0f87e7492edf2b6ff48bf895a7e09587f2b2fc01851bfc8787e8587e9537fa3bfe539fa52df80cf89f89437e6df26efc97b032fc22fe1c113f4ad3f40fbf9597ed8777e3bfe535fdbcb78ffa45fc4ac3f81f7e00c059fab2f22f0107eaf7a5420911411f8b683cbd53cb00cd67aea5e2fd20f5d76584ead3c04449024116083f57b161a2869821d9f940316a45880008121adf880d50da507e8152aefc4ab3f01a555fcaa3f29537e3bfc04812859e564d9feb6477fca444bfd3bff2fd3bfe2f4a93f0da72ff2a2fc06d444bf17a541fca7bf2539fca6bf00323bfe05ef1284fcabe4d5f9c791d4a63f94b7e1dff0bc9dffd57e3c276f4a53f069924812574000cf432bf1009497f290fc001e7b01528efc32519fea934a2bf9447e5286fede0242521c9f957967959427e55e2505f99407e51ef64cdfc9fbfb792af1499bf6c9f3f50d9611e45e824f5f803b6c5800f41e765ee3c5b645ee3c408f27e8647e3693c7e049dbf93a7e031272fe4e1fea4ddf9600641f266fc22438bf42b3f49b3f2dc9abf38fd20d8fe4d1f96b0e0fdbc7867c2fd266ff51e2f1dfe548f17940df9224b0c17b3ca04fd5f8f4f61bf86a99d6795f8f0eff2b3c1bfebacf2bf1e2fd53decf0dff57e3ce959fb264fe9e77fc5ecf2bf1ee5fc32d178eff1ef1a2f67ea803266b3d752f178041fabde960e967a967f2ca4fd14d5cbf877f8494bc59e019785b00a4dfe4bdfdbcb17c98bf9307ebb25cfda7f951d92c7e8f4983f012be4b5f812292a7e583234a0fde1ab78291494bf2f45e0cd6790d0a92f7e1c973f92d7e4f0004b09a0ae1fc98000b60282083dfaa00c99acf5d4bc5e0107eaf7a59419249aa279124901234b3c032f169078f60284ede92c7e0d3249024ae80019e97880f504f000f495bf029b2c23d254fc27eb62f5252fc2780f40005dfd2f6c82f41e009287e01db651e2c6bfa93c2982e495f85f244fc1965efe15e59e05a93d24efc916a46bf932c48bc9e586bf99267e4f081afe51e2f13d5e1e4fd524afc6bf961979d0cbc2d94cbf8b3aa6796572fe4c02cf009aa2c01930117967ea924f0107eaf7a49517aa4f6795e0a82d16f796f2cf02491f927920591afe0a9237e4f1611afef7b3c81ef13c372ff244fc6bf8ec90bf164f17b3caf2c2645e811e4ae848bd51e42ff2f7247e035c7e8f202444ec7e21805e932c8ea90c16080c32f28062d48b6930159e005af78b0d526128cbc8bcb3ca5e45e020fd5ef4b59207e4bfede58bc892576031fc8f3f4790a869a1d9f83a054903f0c104904491f7faa4c2cf28897e2f34418b23efcd16ae1fc98000b60124904a4bd000083c7b134a13b7a479f834c924092ba00067a5e202475f80079ec01423c8b249024ae8000cffa5e2091c7e03b507bb028bc8eff010a2fe0e9f80cdffc2f42fe0064749b237ff52dff21922efe445fc7ebf8f77ee44fd3a5f9adbf0ec7e092ff0f9afdf21f942fe3bfc8ea9b0077fbdd3f117841dfe246df848d3f02465f96c59e1ac283f20c8c3f0eff06cf01dfe185e4afe43bfd226fe449f83236ffa1dfe4aeb90bf4e87e4b6a6b4fc3adf81018fd0bf8bd22efc0c1a1afe17c8b3f9157e030d67aea451fb6035fd56ff9226fc004e67e42e7e2115efe477f950611d56c352f7f21dfe26dfc45e1224fc064a9ad8a820357f0c2f4afe9117e09107f21efc06121cfc90d7e04e57e42d7e59e56431f96c205a35fca0c77f89007e47b3f2d94d1b7f485bf90a7e5212fc300000a4023a3bfc500cd67aea421fb6455bf1dfe69df21f12520efc1883bfc05b000143bfc07aa0030059e56419feb6a24c58bfd45fe400482bf9047e240df89027e182cf1202fc002a401f80189c6fcb623a9bfcdbfea803359ea51fefdbd58987e9bfc44d5006420d16781ccfc420011a280302713f2d859e563f9feb61d44fbf0d7f080092a06d0010ecfc0547ebf00604ad27ff285f1f8fc3bfd1f6fc47d3f0a9acf528f97edeac33bf4fffa28eff47c3f00004000151eefc47b3f01a3d5fc7a3f28f37e3bfc04812859e563c9feb6477fcb112ff4effb17fd3bfe2925fe80c7e07a0012f179240c3b3f256225fe99e25b3a814fca703f2ad8300069f8389f945e497f821105e4af080c7e0302f2a3c5f88f07e0f54d82f21897fc743f8dd7f190fe2f1fc4a3f88d7f10afe211fc37bf0eff7207e9bcfcd65f870bf02f4063f31defca4bfc8ea9b097fbdc3f1178425fe072f08ee7e0c76bf08ec7e0441bf11798eb7e11d4fc2bc10bc897fa385fc703f0652fd12ff8c77f176fd1d2fd16efe24dfc413f257485fdc7dfa6ebf25b53587e1c0fc5e8e87e1900411cefe399fb40bc51cafc4723f0c71bf5d4713f6c1791c2fc0f42f45d3f08817e1eaf7f09b6fc854fc24bfc900c62d9f91d56c3525fe32f11784703f07a00be37df846f3f08807e1e8bcb62a08bd1bafc3341780f42f3172fd1b8fd406046bf84da7e4297e8db7e56369f96cd12f512ff4bcb124fe1fdf877f9b71e7e9b2fcd5df86fbf058d97e0ccbc97f91d26c1497f91a6fc460bf8b87e097a361f838b77e25fe3122fe1f9f917f92ba2e3afd361fcbe18df98d77f1acfcc6abf8d47eda9ab3f0de7e25f1a6fc9752f2c483f87d7e4dfe71c7e9aafd351fb66aafc375fa5e16349f838b67e11d26c5344bca00f65e0332f009a6ff5b97c313f468bf2b1a0fcb66804bc92540327ff12d90dc6df94d27ed806a8fc1b8fd519efd19cfd19afc8cc7e0e5f31fc5f0f8fc8cb7e0e329f9464bf6c48c87e8c77e019663f8c47bf087c7e22f0b62a318cfc4bfd18afc4623f202f444bf110ff07b186fd4a309fb61a808c17e05180fd17efd17cfc5f17afe5f31fc5e8b27e8ac7e8a17e626df83bfea2f43dbf86e7e4925c69f94d17e4812d86a6fc1b6fc445e3f45dbf45d3f45cbf17c5c3f598fe0497fa2ddfa2d9f9d088e7e5487b7e2f86e7e3bfecf2a444bf17e9341f802bc369f8830497f88a07e436bf0b6068bf29a97a2d5fc5a3f28b37e4001462c9f92ff006477f868a01a2c5fc583f0c57bf528ae7ed8d53e5be24a2b5f83001097f9134fd0d8fc02d841c563f512ff01945ffaa003455bf8aa7e00341f8181fa2a5f958a87fad941904920926819efc629dfc533f114afc4523f201146fc4513f015142fe281f80329bfc2673f2d8cbf5401a27dfc4f3f0c4ebf5289c7ed844d500640022265f9120cbdf81aafc4d02a26dfa269f9132fc0c8d7fd280344c3f8977e04cd7e5b0339f817dfa259f958957fad828947e8937e0a249fa245fa241fa8688f7e4473f1792d90dc65f94cc7e55b10249508897f0d6fc321fe16780092010d6fc8846a4fc0cd7e224a81b4002a235f87a0bc3505e128c463f12ff445bf1114fcd2b17f17a225f8c443f528877ede8525fe8867e0c9a030ecfc088181417a215fc423f8837e8827e8817e8807e1943fbf43f3f43ebf3a87c7e43dbf17c3d3f8797e8787f0eefc10ecfe1adf870eafe1d1fc39bf84f7e8367e4b8c3f265bf4277e200bf0f7df8130e4fd5f0e2fe1c1fe9437bf086e7f0dafd0d8fc10d6fc06a77fd0d4fe1a5f94343f25fe0250cefe199f8128d45f9578663f02f3f2195f958647fa4057844804925b3a432d81410c6fd0c4fc2bc220096ce92ad8300547b87f85c7e3bfc5f0c2fc4b217aa3da7f947ab4ff2a2f217f258779fe16df85ebdfd329f8625a8bc3505e1c37f4303f5217e91791afe992fcb60517ae1fc9b4ff2175fc2d3f25745e4bfc8a5e8bff497f8445ff2f36e2efd321f960f85f7ebdc2f3f2d4d41f865bf97a2ff0a17a137fcbc4c77e5bc2c2c37f265929a978bc0b0254030027ff4bc25b21b8b3f298cfdb0d3df8329f81400000039fd3077bfc77f945fe42f2b61e07f1dfe8bff48bc190fcb650f07fbde9bfdb1afe42f16ca1dd7f2a6ff7bc6bfea8bc431dfab62175f8122f2192a2f060b608bc90059e52171fa16df8c2d3f1cfe0c2cbf8587e542bbf245e74eff9d17950ceff8bd4d1dff0bf44c57e2159f8578677fcc2abf8547e9ffca4effb48bcabc319fab65a145fabc908898212df91e2c0203c893110a6fc8507eaf2078211222636f0b4d1e0f2d3db786a583cde3c1e5ade507871ed83cb5d5bca0f429bf8527e5c27bf6f1e7bcfc1e5c273f0f4bb7e96145fc283f2222cf36159e84d7e0c00036a15e084f7e24bfc35c3f0f75f86c54bd098fc1800d8a3d3051f09cfe135fc263f0b7f60f23cb26ba2a2c8e90bc45a84040dea803266b3d752f6f483d75d8212dfdbce907a967f2ca0fd2a684a7e2de00493620f00f615347a9657fe125f8abd099fa937090fcb255ea5b65421bfd423bf015e24bfc1091f850d95e0c108cfc4213f0142c11e459095d067abc890094d1e44912490249d08467e4678cbc4d080f1ec04b3a4b3aa39fd32115fc223f50b210df804213f08b61ec80f028448b260788f22f447c1fbf2574917ac1dbf8387e47b5bbf00490fc026ffb09968417e183a7eaf22492479102593aafe35fd1e0f2cb082fe9e1641f3f08b63d85d16ba2cc203f260cbc2cf0107851607aa2c01930167eacbcd809641e5de96169ff8d7f38f6c1e5a8707efc8bfc1f3f307afc760f1f9759fceffc1b3f6f1e0f2c050c83b7f074fc77f80411072fc867806c050db41c3f2be5e106efc0041b3f0425fe6b67e0da654478bd258abd42f496157a11bf52c997fd2560d5f964abca5c1a3f0f54b015e2897f8844fd5e05b5d4bcaf0600280b4e0d1fb3d5e22600b224754a60b0408124092ba33c52f083caec002d7423c40102c1ec80f02e69c14bfd3ffe5d2a2f4c8bf87a4948448b26474592ba085fe031fa05bf000dbf29a3c48b4c8bd4c0668f17828f0334e0cdfe9fff2e9517a6fd6fc3d24a5e8198861cc093024496a2f5dffa49311fa85bec3f23c6c093f178090a65c193fd22c9517936a964d4bcc38317fb022fd03fbf53f0d30df912645e44a587058fd3d8337e34f35ae9fff58247f9a6160d4b258327f046fc1e62d60adfa65c18bf219a7ad79924da5064259044fc2d94d1682e7f054fd439fd30000a0c1fa0bdfe60000082e7e0082d7e00ab00000a0b1fa0adfe6148bd00004153f0bdf3f202186b002947c143f069c14bf34f2e9fff23c95a7e6749947816079f88bfe60210024917f0016c0b050fc45ff33ffe2f49245fc952c008220a6281804c000ada6010001a8b0475630c444428b01ea8032602cfd5979178083f57bd2c1e6b9fc888b3a2877fe91dfe56c5fa4bef12ffd1792ff2bf1fa157aadfa6dead8594e3db17ad96d2731525347864cb0144879809a00a09df830016c0a49cc317997e97e0c952c0130029a01300016c04542f41104cfc00a8592a704cfc360fe12552fdf8a62c9d517a494b256a68fd298b5478903428001e6b9fd2f9f9128b132c648000608bd42c01a65e8040185279201800ea964d1f04aff49e23c325d8257e23c13257408107e2f4d1ed527a3c21cfe3a2409123c24f4c603df8bcd26a4f1fa1f8873f875347817913ca3c00996301cfc5e6a8580ea674924496000824c028f149f984c2d816091fa085fec04bf52fe97aff34d48bf879a7046fd040ff45e45fc34e091fc11bf1605de8227e41869f030fc486b22651e0a22fe2d445fc5ea7986a2c2fb9fe45fc317042fe081fc06bf8037e4fffc0fbfd7e27e45fcf76fc3127ffccfea4ff369fce28fd2edf9a53f0c47e0067e008fcfff91d2c0f3f4c45fc91d28d4693d03afc3ffe45a88bfe9fff117fd116b010fe071fc0dbf7e77e193fff02eff6055fc09bf29a92f4535d3fff00efc77fc0d3f22fe1e987f2f6de5e619fff517bc7f22fe1e9252f30d4c0e3f0effd57e67e1e91dfe56c2fcc377917c0dbf40d3fd517bf2bf0f502cfcafc7e61b6065fa87030fcc0bbf17ab00afc77fc0b3fb7979a6a6055fadfa4abd5f91f87a6deb028fcbcc3acc09bf17ab008fce3db7e37e1eb65e90bc77f87990eff5ce049fe89992ba95fd0bfe623bfc1a9cff23bfc4b97e0cce7a85e1dfe1a57f0effd23bfd5f69f85efc2fc34afe43bfcad879adff4b87eb98651dfe1ae62a6049f8eff06a2fcc317c08bf54afefc0fc3d23bfc96efd5bd143bff48eff2b64bfd74d810eff16e029f8ea8eff156e02dfe655f7df87020fc3bff603dfc073f21dfe56e009fe61a980d7e1dffaafbcfc3d23bfcad8e62fd2998179332574e680c7e05e0d5ee5f9225b3f03305e25ffa497fa879c04bf17a5abf5cc3292ff0d7305efbafc3d24bfc968fd5bd11dfea25ffa497f8305f96d74d8405bf225fe56c880a7e4d7f5497f88603f2d9490f3028402f06002d8022f0050df65f97ff0404bf005f010fd00eff4a6019f840fb8fc3dabf005fa8057e0259bf1008fc578bf30c93ab006fc4bff6009fabedbf0c8bdcfb5497f95e17efcb6434a00c359eba7ff7ed83a06bfa8978665e1a5007b2f103002fd49ff9fb7aa4c8f00316a45823aa2f2a0324b169e041faa00c99acf5d4bc5e0107eaf7a58248124921021a41e3d80508f22c924092ba00067a005f885a8278007a001f814d9611e45eb62c007b4f16d917b8f063ffbf3ff3f6f41607801ff5fbb036137f022f31b34dfadfa8962fc3301326fe7f57e79e281fdfa9f92c1f99bebbf06981266512640899800593ff24c335bd3504998262084008e6005b7985937fcc0fd2fc4316ca737d67fa000106148662181cc2ce90d740822409242c00a0979a96da9d2d30337f47e2f1fa1f937f26a0242edf8844dfc13ccfe6fdfb5f81a3bf0b97e26fe0d9932809326ff9bf93f7fc7eff6fdfe5fbfc3f7f67e7ffc917f2daa64dff37f17e48bf96d5330fe40826ff9a82209bf89cd433fe3f09f99f8e656c0fa6ff30041822f1cc285f19fedfe6505efcafca846ff8662f219945ecc195fe9f917f7f97e540fdefc8bc254bf0cdf49f943114ca47ff34d43fc3fcc98abc44fc8fca664c0051fddf805b1fd9fe6131fb9f8b33f1bf6d4cdf45f9b229a95a652cc324925926a7e17e4a67eaf0b87efb4fc5e2319a802bffe2f3fabf052bfbf03f24252bf01f41f84e6a19cf0bf31f7dfab6662f10604fe8fccc2d8fd8fc9fcdf84fbcfc732b607cf7f98020ca05f98a10922f7dd7e542523f01210005efe4fcfe2ff33f83f07dc7e007ef7e04a37e015e5fb9fb6a07d97e002fcca17b32313612493f6bf2fd8fd73467db7e03995b2bc0b77e0cc5e44866041947e17e2f12014c49ff924fd6fc026412dfa9f937f179f81fbeebf1289f84dbc03e63f0583c9bf828f2589a96989bfebe5bf32fefd2fc4593289bf8eff17a503f4c9f29fe969e8bc4d43117fd26a3efbf17924047898a11e5fa1f937f0917f04c287e77e22fe26fe1f79fbee3f7db7e2f7e67efcafdc45fa4fbf3467e16cfdf91fbf1bf0117f7ce7ef92fc453288ff90a4df89f96477f8bc960953d290c5f85fbf03f7df7efbcfdc41fa4f3f3457e16afc93f83bfc1b43bfdf35fbe43f179123aa6c08bc0eff505e1897f9f75f83ee3f17bedbf0eff24ebf5785a3f8c25fe0da25fe1201791d26d400c011793aa49fc2f013aa4d6d035fcfb4fc5e0a65998205f61fa6204484cc84c5b312996faafd9929a3c49bfb300854c0937f03ecbf22f66a5fc8bf849b7e0a6022cca187da7e66b7fc77f849a7ecdcf05e67a506039ea490fb2fc4e62f25fe1265f893317973d1032ad47d87e412df5df937f1f41f8bc07cc7e4424c3f22532c4dfd5f2dfe6facfc4a659f55f89bfbf7f17abe53f25259fa65b351f51f93137f03e7bf0fa6fc5e03e73f7c97e3e93f092afc164fd37d17ecc5fa43505e7d07f992ba7cf7e2f500f9afdf21f8024a3f57858bf07efe0bc00202629e00f9cfc0007cd7e05e00002c1f81350024c3a2c1e047cc7e5a64aebe5bf16f94fcf92fc01f21f8bc044937e44cb000c9bc4a69cff1dfe4a4acd1cf50178003d17940bdcbf179292bd513369e2c12654d67aea5e2f0083f57b259a4b5004421609d5ac58680890b282658020013259d259274a0f04c005b02800182c39fc85312418a88023e0bf10032cd8024302d8a610305440063e03f209132c4062548605447ff840c6b1011efdf88006109880007c77e4b0030c3f816001f15f9d0fe0b30403dfc0150202c7c77e0d48040580000c26a031262c498009003016d92c01948bd00002108404196b200800802048451ac80140000718b50600d6092d4000416150030b042100868b4f24342d7a10200210888204b0a000207bf80940c8eac6194865886b590cb10c49963241969e480000308422cb1900a03596016b2c2001a513682a7a83454b1aa9804586ad3c5809d5ac581f19f803e23f3183de3f245fc0054bf801bf0220cb98129f19f80049bf8027ffc009f890324d400002cc4950400f7f0002020410180c6254308a461140b31179502779505182200c209947c37e45e03d6bf0d4d80031260c6501a60501a6084501eb1f96c0194260f84fc4081b2a003dd3f23bfc006b7fc005fc97f28c128191d5cc44355625292fe4803500477f93aa73fc8eff04ea9359a0d7f54603e2bf006cc950001a57f0007e90fe8c000808104061446541047c47e3187b87e45e00880c02323ab98886aac3000004123045e4957b97e45e09d53b58010818c0d992a000a3018001eddf8002ac0000480000a000023408cde0f6cfc5eb1830506f179465221f956c182837807c47e0008c0654649fc1ed5f8003e1bf179090efc03d5bf001f09f8231110480903124fe40424f808062230291f8818ea9079117a98bcc6d3c58327a00039ffcf7b97e2fd04f02c0e80ebf4c28df9d24b4c0a78b21cfe3de3f0c53c0bc37ba7e3bfdee1f8bc30812682fc8513f2492d307854b7bf7e0e7f0090c7c17e3e03f0161cfe0f7efc002210e1afc4857e20c15074b03d3164754b0cbd841e00f7efc14c8002441211f8b00007bd7e000048f7cfc80140d303dbbf1065d16a45b540f4c00f6107857bd7f4f0d26754f2c1aa4c0f6cfc8bcb3f565e45e020fd5ef4b1487bc7e4117f0353ddbf22fe0189328f6afc8bc4d83d53f240650eff0673fc77f8f74fc0f40eff000223da3f2d8b3ca8803bfc30bca0f72fc97f8f70fc0f412ff08023dbbf07b67e0f6afc45e447b37e5b1ea5f95000000cbad4b475816b589320003162b0d63358196986b4f2584561964a604003da3f1b06403d93f0000000056a0802b0184601ecdf8d83500146000056a4cb08f01b62c003178b6c8b0c5e4c7b47e7b37ed8601cf1f80ecbd83f2494cb56005532a580600007b27e8eb0c039e3f0000267b17e0000000000f60fc000011041ea1f960a064c92c28c96007af7ea0000c58163240c2d3c90f4efc805eb9f90a00326007ab7e027781ea9f801eb5f801e99f8007ac7e00080c00040f56fe3007a97e00007a47e000000a11e0325a810e7f1ea9f86000679ea5f8801555f80079e85f802800fff0c4b28f50fc7a77e43ffc7a67e1bd2bf00021e7a47e50f46fc03caaafc24b002033d13f000000000007a17e00000408224090927459e1e65f8125e0102490822409092ba6dfc1e7df87987e468202a0bd005000b220495d8c5406125a8324b506020004340b4f24d02d7a0083c8478214f000000000000022104a22c934000020f1ec0a6f48006a2c11d58ca83092d40649640060008002c14018b522da0041814d152008b05754f166d3c593ab58800060a61611d521802d449896048c08b27569e4b04957a07fa5803d000108c03cfbf00003cebf000001423c8b249024ae80019e79f7e201505f80079ec01423c8b2244092baf3cfc000879e75f9400f2a0bf0920002164101111212124e8c3c3ce3f0a22f400000153c0000f38fc0000294c045887bf825b442bc5d53cbd579b7f9e8a000c14c2c23aa4300088bd4c95355e2d41800299614c4b06aabc08b27569e4b343cd3f6675401e8007997e001e5df800000000281e80041106f00f30fc0003cb3f000000508f22c924092bb4f16ba2d71e0c7997e7987e5039bbf0040f760522c092ad16b9831e5df9e59f95d9cddf849600173065907558f05904084849247957e1e51f804205117a002a780000001e55f80000148bd00000054f0000f28fc0000a02c974001e29f8bd347963efe997a09ae8904d1e000442001060b50007897e2f14c2d4de0104c2f10fde15fa07f7273e1963843f47e7e67cfc281f92ee6a2c8e946a6840fe454b0d03fbc9bf7927ef22fd4966903f9248b527937e5edbcb3c93f20d6de54f22fce96c917a00000209e0000ab00000a4445e80000820083002917a00000041e0000ab0000a04b4792a75e41f85f24a968f22f44332574ac666c1fc4f93df0c59cd43223ebf066e542d360fe8f245ae62d3081a0a03068 stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4:=rdLv WT 1024 512 [] 0x206d65f0240c9e10e746b85fb9417a020c79d439d12fb9415d0fd18f517e93b1fd06e327d8a3bf9505ea1b8ed00f793ed0ef01415eeb717fdaa2f8a7e2fd14c043d98b0d19e47a96fd662f483dc8ccc5f342fc660574e45fe293c4eb685f8cc0af1c8bfc51f63917fc5264a136685f8cc0ae9c8bfc5317be259e4e4a0e05bb43bc0424be0defa3dfabc7f548bf891fcdd63f93ec7f13aacbb685f8c8495e0df7d17fed217e81d595e3917f8a3f9647da066eb3fbc4770fb923ec9f63bf25702dd01092fc47d2aed0bf8c8495f41f4b78c725fbc477e484a8fa687780e093f4a42d9a17e3302ba722ff14c5be4a0b50fa13824ec3fa9605f28392de13824eb4b051eed0ef015d2f8866e55b42fc6574af10cdca786c0af1c8bfc5317de23be4a0b60fc123f88392de12a2f8ba8c13d8124565b7a9d45f343f8447bc11bcb78ff1f9a1fc223de08365f47d8bb0d58ff21b4b7fe8e97a0b45f954c4499f947f91ea5dc90a5d5fb0d1de0ef821b9cdb87dfe84c0eef518fe474f9571c38527bd3682bc3a411d682858ce6e87780a1193f1e63f343bc0521cbe3223bcf80f7a2a2f488d65d1e7455cc5c7e9072c978c8fe01168ee0de02da578773434176013cb2bc3b808fb0ef1d517e011d72bc3b8c19004f50be4b92bc6ed0558efa8b9111b972a9112cfca3dcb4d45e8f18ed1ef113789152da8f52dc3dc2a8b72771da6762fc8cc85f05a25f12c255c61c5f8e98f7603517a98e3e8dac6fab588af0bd9044e7685f8cc0ae9c8bfc5416e1ec2545bae8ac790d18f6bd682e74545e2a78fc446b2f0f3a29e023dd55c7d88c5cbe40f1ec833e4ac6404af106f80e8af06fa07dcbf009e595e1dc047e8778e80a8fe0de023ae57877183012f8d0ef80b896f0fe3f31fe711f32fce92f2dc37e8713cc3d93f8dfa8fc0ee37ebce5b87b22a58df9dc4b317e7f622de39d45aa2d8fabc63eb437c0674a7a598bf3fb517c8b63f1178cb60f98f74ff1fda1be026a5787cc7b913fcbb0be4b92bc6ed0568efa8bc2f71f88dc7e08e25f674779a88aed48896be5716e1bcbac7d969a8be25f1f878c770f78fb11c4bf4e8ef35112f89152ecef52f837a094cbb0fb0aa2f8bcc7b2771178d0ef011fce23dc837e5f4e8ee6a35ccec5f9198fe111ee2ab25cccec5f91990be30e8a78c38bf1d31177051749b63f2638fc36b1bead6411ec17c9a27c6467808fe711ee41bf2fa7477351bc722ff1605f2c8fce1dc37a0c4be2cf1ec3e84a8bec11ec3f1174b7685f8c8df11c4bf4e8ef35115ea917f1242f82fc164bb1c8bfc5717c1bd0625d87d09517d823db974b60df9ef96b22ab94f00bb477837c0503ee75c3bc75457c306e2fc011df21f9b89fc9d1128fe5717711c4bf0ace94f23d4bb921447ab437c722ff8ae2fc8312ce12a2ec45d2dc768afa0e25bc722ff8a82eee092f40e9727c3a77a4fba4c7ef478efe8b118f62c8f723a17a9298477c0c57ac3bdc5f65dba1c77f41a8be687f088f7818b7719f96abbe62f161dee33f2d6bbf7a5f0bec7e9b799f97cd0bf191fc223f9847bc0c5f5877713997465db2f161dee2732ed7abb65f0bec6fcdf8fd41b79399f41a31ee3563dc67c7e91b4b70be4b92bc6ec67f298ba9658f714b517325f1f63c6225b47bc7efa8bf233217961d12f1d31fa436b2dba17e3302ba6be2ff14c5d7c477e4a8bce08ef5d8269f41ec73e063f0f23f742fc6477808fd111ee2a3f5847bc2c5b743bc047e888fb10a97ab23d87774134dcaa38f78eb1f7cfe3de41c45f07711599761dca8d45f3638fcb563d8aad965fb9ec77f3b8f591557ecfe31e514e707e53e3ec68c7baf5a8be54f1f888d65e076c7786faae8bd8d58f7223b93719552dc81e3ec833e5b837c88a4fc96c73d8aa027f03f2bb1fda1fcda3bcd0d45f0eb8eec1832f00fec1db27e4b62deaa3fcf23fda17f191ef011bf6db2329f61bc83f837c8eaca7b87e0ef614597e6525726f346a2fa37c7e6c31ecc44327c3b636e44e025d6c5527e44e3f81fe0594bf197dcbd40b6b976c010b8c4a6
theorem stop_l_7_4:LV stop_T 7 stop_d_7_4:=mkL stop_x_6 stop_d_7_4 256 4096 23418 273 0x4468000009747e000ab0000a07a000140e60000007a0000209e0000ab00000a0645117a0000880220050003117b65fc193590fc6bfd1d3fa127ed500014f04f2c847e9ca3fb78d5bf3a49b782c2a05f9e79664ff62bf8000030841a1482fc053bc9080d8b3f24d0155ea8000c28bfe53ebf50c3f59b3f235fecd5faccdf9a45fc3b3a7e4ac3f303afe9fa580cfb9f8b047e6df5e0fc97b4f8fc77fd9a3f29ae8fff96a45fc3d3ffe5edbcb04812682415192101b157e4840140c7faa00033429edf82bc79ac206ec51f92f540d93f10c6afc8159a2a4011609d5a78b04ead6208591024aec62a03092d41925a8000622f483cc0dfa76d7e00029e7637e6327e58660de7493982c04000868169e49a0aaf54000065a8000001e608b05981a2a4011609d56c586d3cb2e7e0a9626fc82249200885672fcb387e2034548022c6a9672fc59b595fcfc5b54aef7e024492c62fc801122c6b659c3f1600a7a7fbcf000000006a2c11d58c311116a45b5483c21979801bc445e90798a781bf413c86608379d24bcc006000202c0b5960800428f9f8888d0b595000002a31fe9cf007a53321400b377e1822025684600ff8fc306a80c04a566cfc77f9174ac1340d7f00000c92b2a6fc8eff04ea93581010a47f2a8c7f1b473c0001cc07a7799928644d230618f4178634a0032e7eaa3f80ff6fc306bbc07ae7a36885e4b357f668ff4c6bac7d6001b56373caaff801179594e7e81a7e0c7ab8f3581e7ec2ff0cba58a32ccdfad7a2a5948ffab1834a5bf5aecc9f80530bf22f00354bf803d106a330d3d52604a20bc4a0226a7664fc18002524c1a42f148d8597bfd1fff0c92b2b0ff4fff800c06a8bc13aa4b6027569e0b2e7e187f01e8009b00000000165afc000015662fc32cc1fe8a4d2b0fe5c5fb69e5965efc5973f3440bca5303f22f596bfd597917862a7fad9420fd5ec96d4c0400c240b23aa4305a85312116b2c7e6cadfd3f4b001e7aa2f02cd654fcad94bfd2c000188bdb3fe0c9ac77eb3fe8a5fd08bfd3b13f313bf08659d3937f6f1a67e7492edea79b287f64efd64cfc324bb257fab3fd648fc094f0432f1afcc3f8ed8f3f16b3feb19fd143f02de1b237f99623fe98b08ea85e000a92edafc808845913f2c85f8b0104944cfc5a724fc42c59f86a3efe9888ffaa9e5805903f163efc8111100400cc9f8348fc4d2d8f3fa7963de578dff7bc8bd5279892e891510d911e406c2f54996a01b0221210204925800a02a5fc14beff79e0024058b3f10a1e917f058ebf0c2984a52f3f22f694002c65f8b137e030894b4fd42cfd624ff567fd883f586bf019f63f1606fcdbebb1fe964adbfb1c7e1e94b23fea057e95b7f636fc3b187e5987fa597f622fec3dfdbcbcc3223ffa4adbf22fe1c0c3fd8177e61fe961f8effb0e7f6f2ec6df917fb177e484a577e2cc90b66c69f86291ffcc142c65fac61f962efc31ab5fe52a3f50abf07d6fc2c59f8625ea88ffea9e583485eb157ea5628fc8112589d5a78b137e20044d3afbf1875f8b000c530512bf280018b00142f1dfe578dff219477f80cac49fd88bf9537e3bff541e60924925aec2fcb0e3f2ad8324b641bc447feb98303bfd40de8ffc0a06de78bf41dff95883fb0f7f29cfec39fee60c42fe780001bdaec0fcb0dbf204091bfe41bf3117aa11ff85f61afe52df94be792ade78bf7347fe00917f3c6f17eabc6ff925a8deaf0bf32949fb637fcfa9fdbcb2196dfab995528bf6c6ffdbc5930fea45e925562bfa247e1a78219674c3f9d24b30fe5bc039914591d28d469bc48166941fa97f142b0c7e2f22fe1a7616fcba4f7f614fec25fc0cbf7fa7e1e987f2f6de5e6744585bf2939fbfcbf0c4444a5ac29f8eff201691dfeb9833a02d80000145612fe069fe801784ab502cfc005e06f2bc6ff935a8de2bf30006212c984ba8c32026a2098123024c92b610fca6092b60efc93412d60cfd3d2996448812576c15f80010f511bf2804a4bf9487e0f092c01402935f98c068cc01e883566189ea93025123126094b017e49a9800ff0fc3129260d28c52b047f6f0aff7eaf97e13aac6afc8c4fc006035631aa4a1bf5bc13ab582bf9fade20008c124e9009427eaf201022bedf804641bc0a0d32b037e9437f6fd5279824924969240957906f29d7dfabe9f9098b7906f0516fd000296f099d0022c00507604fcb017e531b27f600fcd5266357ec84fdb59657fbf15fcfc2435fafebf1f94a4c7e6330f2b5f6ff631282fd028fdfddf8641e56be9fe9639a6a4627e6bdaf97f6f2498e501f9b784b1b7aab2be1fead61284262de00ba2c9a95bc58050734d76b1daf87e5924c727cfd4b20ea96d4c04018240b23aa4305a85312cd15eefd9d64b01ab181165b2b5ecff4b000188bdcc19588fd444febd7693d7e10c80d92b2f3065e8ac73c0b02330525bf3cf034cc07aac1a8919801853094a4a7fb195eafc005793f15defc061565233f25773f2bb5fb9e6e619ecb75d6fc962666a8818fc12af47e0ceb5af17e2ca83302915f856b8fcc6e4edfa8af37f986d6ba9fe65a832bc9fee62bc5f81488fd428fc7f67e1b6b0c4b240c7f9eab2c1aa8cda95783f2044962756b15defc04008b1ad926efc5803d5773f000000126cfc6c19000000560503d0015dafc031f998ebcc00c8957b18049abfc7815e8c1b2ac4755d8fd26efc2192aeb7e61d7e44047e5753fcc100006f222f7306d8dff16041bdb217a535900001b0219674001bcc10cfe909f8622248a810042bfcc0801b08808fc66040365b34f73af4014c000631266fc0ba2c984b1200042a034af0326ae97f5d0ff54f20259ae77ebaae67e58000c024a92c24613ab4f2582756b259a8c0001930975186404d40000c99a146740163c809024d0482a3242035cefc93402e3f540d3d3d80000000001256fc0000a009254fc40c0b08ea90c01641509252fc5b542c0336b5d475816b196d280181212b63159466b086cad733f259a46ad48f40ac0f4108c00009287e000041e0000287991631c93bf52c4933f1afe3a6350029888b0035fc5e02af2e39257f980d486017a028c854b0ca6491f879c91bf22c50c73016490574f7816f2c6bfec7244fc28d7f8da77a306bf8be30d7f3bc9740046435fc8b508c6bf85f5cafe31bfe992c53efe53177fe73016490575ef1780abcb0f3ae57e2f42f47fe579600063125401925a8324b500000191d58c4432222d48bd0823cea99854064964006044010161400c45e00dae47e2c19313dcbf179ae37e995713f2c0006d463f8c031599280003125930975186404d441302460499256b8df94c13ab8f299a50c7916448812574800043d8f2801e91d7e125802800c14c2c23aa480160312c0918116495ae27e4b34464a822f40000ef4657691c7e12580148c197a28460b500036a8bd9e3bfc0e8bc77fb5d55f96f5fa2abf00e41f8665f8f7f0af8c1affa49fc18d7f200b1fe323a41925691dfe0745e3bfc16f1f8661f80af460077f8bc0f40048a3f03656d5000000000ac0519a00d7f1f69fab85f8000002cc126b121aadff110eff06aae07eac97e2f1dfe16e5fabc65dfae62f1067440d55877f8be30eff0bd4ae17e056fbf0ae07e180b70fc8a6fc686bfa32b79f80008ef3c1a9995bcfd5befc319ff7ee7fe439fc08bfd7f57e4f8afc33aea8fcb6afd149f8173fe0057f980099fc73c800037e7a99fc6f02b79f866e61ab75f973ff5b4fd5b0fc2ad67e569bf073ca8de7800f40486bf000558000000001406d37819b9864935b2fd5aefc04ead6039e0032b75f89013aa4b669cf50bdb98673fc9d257f678eff0121e636b71f877f80c5d4dfe6b68fd145fed6dbf0eff00e39f8655fe7a000f72fc73fce790d661b495fc195b4fcad97e055aafcad27ecc211e791d24e64ab52bf8effd083cf52bf8effd7527eb66fc9ad4e35f8ca3f4afe3983bfd45e077ff3f30d6b61fd6bbfcc3d4afead47f5a2fc00cad67e2a1b9864e9ad57ead47e39ea8db5b3354ac07a0000090c7e006c00000ac01b5730615a6fc6b0dcc3275bad27ead17e0b79e007a0240df8002ac0000000020000080220000140f55a0fc004813f00055800000000a07a001678002ac00000000140f400480bf00055800000000100ad07e18010ace7ed50004378049cc5440273150f9e1483cc1477f83345b000281e8008ff7e360c2b4f3f800000000ac80909088101acf7e49a0aaf4002959cfc0180083aa0001823aa483307cfcc540f45678effd20f30492492d7517e56c5f956c1925b20de20d7f5cc181dfea6f5afe00a41e61691dfeb9833a02d80000503d280000023f9f8d83200000ac1400c008359aff42d7a155e80080004020c0b5860028028c068ddfc07f68332141888088200824346cfd43493f8064a821bc047dbf407bf24ad663fd1dfe7f47e184ea9359a035fd51800c0d51dfe23e9fa039f93aa4d61a076fe8f45e3bff401477f83345b000281e8008f97e360c82b2df8000000002b200202020001400c022041aca7e49a2abd0010042005430000a8c7fa547fb9e00f4a6642801592fc30441a504600fe6fc306a80c04a5590fc77f9174ac1d035fc0000324ac79bf23bfc13aa4d60407523f819563bfac67f1e6fc77fea83cc124924b5d3df95ad7e55b06496c837888ffd7306077fa9bd1ff852b15f8eff201691dfeb9833a02d80000503d5623f00000011e4fc6c1900000560aac37e00023408cde11cafc00017e85a27e0020de08c0f4000423002391f80002ac000a000008d02324fe0cbc0005fa1685f8000621f82303d000108c0471bf00003580000503200ac684602389f81b02b690002b5008028d586ff4000bd584fc003d11a830319b9864957b97e45e09d53b5808aaa7e8c0a8122a3df8c60105e146486a4d6044a8e7e2480017800b306b2015e0300046fbf0005580000900005000011a0466f08de7e2fd0118378bf42cf3f00106f0465613f0f42306063d178602cebfd8c00f519518fc3d8c00311191d5cc32d61a9580fcde7800150b30eb01f969552fc46267f46e3f178b38fc30efc011d60bf097417955ab01fe6de78beaf1fc7570fc3cd400f40bd4181178275496c3730dee5fe805f2f25fe0243cd56afce925fe2fabf7e6ab9f83aa87f98dabe7e25fea977e07516fc873fcba6bfcd66dfa25bfdabd7e25fe05785e1c5bf0c2bf20d6640bc079aaf1f8bc181e785574fcab77eccd0000bc95d0bc3bff45e4bfc400e8bc97f8b34fc0308fc57b30d730f457d5b3f03d000108c046dbf0000358001576fc02801e88d41818cdcc324ad5d3f2af0d649572fcc7aa5603d00000000a8a7e02369f801b02b0684603cd570feb0181e79b986496eaddfaad9fed44bf17ac83f0d7300bd56afd63dfad61939c7a53301192bb194693f022c73f0662f5927f195443f17ac8bfcd1836a32a1df87b18003088c8eae6196b2a01e965e54058c7e6b1a00a064097e92ff07568fc0012f06a59f926a19f92574b5fceba63f2b16fcab60c92d80712fc304fc146897807a25e0332f00b1aff5b97d10bf559bf2b562ff5b007a000211808d17e00003580004dff802d0a019242400903566ff42d7a2d7a2ac9f940f4a0000000150afc0011a0fc6c190800a1682b00f45ac06401b2a46cad58bfd6c823503188cd7e45e495ab07e45e090d49ac00600bc00818c844663f22f243526b00446a847e00c0008cb7e000ab0000a0338fe231809580004653f000557bf0010001541bf3180100002325fb600a8c05618a00000046007a8c3a8c7fa0046085e196b2a0c46a0630495aae7e45e090d49ac04017800c400082462315f9179256ab5fe82f0c2754ed60540040102a11f8c6422311f917921a935800600020a837f180461bf00005563f000000a0802b0184602309f8d8300546000ac314021231504fc45f17cfcb10fc4aaa7f1804178040aa97e4318045f17afcc6495aab7f98bc961df91ad619874399518fe3d17c5d3f2c33f665553f21847a503305ea04aa97f9a35093308c3031905f172fc92b550fc8bd98b0afc8d6b02491504fc6322f8b67e5847e31998325d05e2ad748c0c924606e619256a9df917827549acd05533f0140f400a417e114afc0000558002dafc00281e82442905f9280f400b182002200b63f0281e800084602291f80002ac0000281e80001480fc032f00005580000503d000108c0451bf00005580002d6fc0281e8000051fbf01144fc00011000000b5e9548fcd6a03bbfe408409546fc818055900190933450bf3585513f206601158102a99f90a0032742ad5540fc000f321ae611bc3d500f79e1273151ac5403035ff483cc891249122d9fd7e89f7f016fd730646bfaa95f82d74b7e5609f95ac1926b20de02a91f9d3546fc31aa27e41483cda424821bc89e7e006b000249bc0a41e600a4bfc189a2d8140f40004230113afc000002efc0000281e80041560de02271f8d832001787e00001590100844d0b191080d50bf24d0557a046bf93afe3536fc8b53f359d22054ebf20406a69f92060b4bf0556420019084254e3f20144dbf01a997f98482d0fc095880816a81f8064912265f92d0599f94039846f0f79e0f04fc41637ecc00cb9e900d730cb595032448925b3f8fd130fe029fae60c16ba53f2b02fcad60c837808ebf9483cc83aa9f7f53cfc5589d7f3a6a75f863538ff32213788977e01ac01627e0520f368237805032a9b7e74d4d3f0cd4cbfcc59792ffd20f325fe5a987e1528fc1bf56bf9bc496ba4bf2b00fcab60c812d906f00a41e604de05a497fae60c0e80b600503d000108c044b3f00003580000140f4004a000158378002255f8d832056140881518fc4406235cc32d6540480311a8731256a5df9178243526b00194610c1120fc5562a02310004410124240d4b3f0c2d618155863a000447bf00558000002008c04ac20023088e7e000ab0000138fe2046000111010841a957e185ac30aac840ce84820040041816b240a3e7e4140668404860156411012106a51f92062ab2a07a12141e9403210824844083526ff40b5e8557a02befc4010080051f3f2010605ac316300d51ff1aa31f804664a0c6c60c40008091888b7e45e495a927fa0bc309d526b0800020246422229f91793aa4d605518fc00118d2a3378444bf05e461828378bca32afcfc9ac8302837d60a07a000211808887e0000a917e0000140c802b1a11808877e360c0151800001591102200040002801900024841a907e49a2abd0aa897f1aa05f94f4fca777f4e0fe9a1f99fb7e8817f012fc09a617e2fa5f7f4a0fdae90fcaf4fd11df88ca4d7ea4b7f98578551efcc61d413fcf55482fc2fb2fcd473f0cab321183d0418c2473044603688c0f5730d41518fc004751afc31b1927f002201f802979f8bf400af2fc01494fc1181518fc3d11a80c0c6102f2b516fc8bc088cad453f3586a25fc64ba8ea01fd3cbf2d3b3f533bf10fafc0be975f8aecfd5d5f8524bf01504fe3a887e298dfd3f3fd05e2ad4688ca877e190466963022f2a405e56a19f917815d1f90232b50afcd66a3500e324fe10f8fc014b8fc5e42b9bf005243f005423f08d402f2a0df8002a09f8069fdfa9e1fe74eafd4ccfe31087b7e000296df8bc85727e0008cd23bfac16a05f85403f29fdf814cafc3f93f14a8fd49cfc1f4bf2911fa909f9482fc3d461953f3f29a2f253ebfa7c7fa6352a7b7f5813ab18a7a7e0daa637eaa797e0e9e1f9a3781a9bdfd323f117eac3c3f403bf0fe2fc30c6555bdfed607d0fc0180021d9f8002ac0000630000aa777e0a767e00a757e043abf05e000adcfc00029d1fd39bfa727f4e2fc46146f02f156aa707e24fe191bd4defda49fcde199fa7e2f8747f00cff5fc1f849fc3cc0de2e8efe356d7e888ff449fc3e77f1837e615f1a9b9fd36bfd127f0761ff30a6c7f4d6fc5ea6a7f4d2fd4d0fca677e74927f14ccfd1d32bf5323f37850e6fc005eb4a6fcde2f256c7e011ad21bf37d6aa637f4c4ff446082f156aa617e0002fcc6942f378af2ad6fc96c8302837b6a2981f805e1829bc2f0aa5f7ea5e7e1952ebf17e9a5c7e0e96df952d3fa597f0f0fe961fed2bbf27c37e1e74acfc6955fd2a3f0512bf294df8de0bf5d19f95a9fa21bf100df87ccfcaf0bd4a4fd4a2fc837e66941f82f527bf8077fa2800be939f9bca2f3794a015f9fbdf87c37e00bcd02bd5a5f8935a8de2bf3526bf0004634a8cde10e4fc579186040de45263f2320c0a6f4615496fd494fc32a497f595243f291dfc7b48cfcab7bf22013f2915fe62ba447e0dfb59486fc6f2333f2fdb8717f008ff5fb9fe67c27e1803606f671abdcebd003bbf8d595484fc95e654383f1b5667a48804fc1f2bf8c2b351a906c1e7828ddfd18bf0117bc0bf0d1c3bf0579f8803cf5406d2999287a8d4060d8c19a49fe3d05e1882f0944115d7e633451ebfa397f460fcb458feb8c571fad61e7a528b9fd1dbf00c93fa80649fc810068adf9503460adbf02ab24248420506ce3064921051e3f51c3f345efce628d0dcfc0068a9fe62d6230569f809588822108944cfc9685af49482fc354618169178a407e18c51fbf2040840104a367e48422d3182b0fc422210d2421adf8083782200ab0051f3f0063000281e8501927f21006895f920602ab24100050a3d7e51e3f00f46bf87ed7e19dfdf80aabf03b3f6a80ca8edf94c60252a3a7e4bfc8ba56001ea8b9faa8e5f83a387e6ac668de06523f892b0d0fc92ff04ea93586a8ddf893f8646f51b3f6927f01bdb3ecfd0cefe009fabf63f093f860b5d0df95667e4d641883781546afe8d1fe893f8629bf4519d519bfa327e556a317f1a8c1f9d524fe28bdfc6249bc22310ccfc005ac0460aa3f0a8b9fd16bf202b40460140ca8b1f9d3456fc35a2a7f9a8a5fd143f8687e4bff541e64bfcb44efe899f82895f837ea3ff37a8bc1bdae84fcab2bf2ad83204b641bc2a891f92ffd0053789402f6925feb98303a22f016c00a07a000211808657e0000a237e00000503d001444fc00020ab06f00010c8fc6c1902b0028c10c4fca217e22120121560402a02865f80022300ca9032c86b592c0d1d0fbf73d432e87df85b1899fc2181f8bc5647e1537e02352e881f929a2311116b43efdbcf17d0ebf8e871fa6592522f45e2e879fe639fc2f4ebff85e39fa73fce925fe2f39fe41e668e7f8bf45637e01517eaf0bf350f350ebf17b4e7f8bf79eafa1b7ea1e6a1c7e5b5c7bcf6e86df8bc95617ea105eac4fc5a301ddff1000006146430055a801e6435ccde8c19e788d7f3194d654bd200181632420d0d3f240c155950004e78a5bf0c732c6189674d0d3f0cb8dff3096265fc9bc74fbd7306427de2b5fc0b600518cef3e369cf8f4c2dbf73c5e22b03f73c0a197e4346298c32e6179cf0e17f8d7fa157f428fc928ca187e6b58f9e19be85dfeac6247f42c3f5af9f19be85df9779e7632a1d87f8d43791ea15df8be31bc0be355e7e51bc08c2e846e793efe0d0b3f8587ea2fa157e6f28bcde5de78bf732a1a3ff0245fcfd47fe02aebf00e7c641fd3273c3428fc959bcbb59d8ca8600755a310acfc46f1bae03f9e7ec6294fc3cc2d09bf2c98ca5d6a5a79ae9727fca137e0e17f8d7f1487e64ff9749465093f3592d74b0691fc6fd58c91fd0a8fcd64b3aa7dfd32a3ffccd08bf8547e5891ff5378942fd248048bc51ff816c00400001800022a0426d1cfe58044682621a5188b17559600300980020c04d29306ac61a45fc327569e4b04ead64b34100108767e430ab219202e84a2f15d0bc31a50a107e1e805e503112fc5fb1a9505bfac0685260941a2c3005083f22f034b007a20d59860d280e6030475732a2066185f98a8732841f87a2f0e60032e6475732a0d62a000c8823ab1862222c8080010d02d3c934155ea800181261611d521802c801aa01933428ce802ec809024d0482a324d02d3c9080341eff5407a000211808017e00006b00000a45e9ec00000000008007e000014000f4167aed6480074280019008017ebb5968028064f7b2425073f6802001fa80062a2c11d58c3116a240c92c834a01933428c904d2839f817bd5000061611d521800445ea64a9aaf16a2002c00000c99b5aeb1f58103cb1284984a349a9580a9b5aeb1f5e88b5a0d7e75596354981508505bf15eae3cd610dead3f4b2845063f2af4b01e8007ff7e360c02000000002b503d0000282df807fe7e360c002000015a81e8000001ff5f800010780001d5000320ffefdbd1400d865b6a80019007fe7ede80a006a0a7e2007fd7e7540fd0141faa001891608eaabc328b2623c4864a2c092a6abc9a80c04c04783068b00c99b5aeb1ede88b2a829f9b083f5b14088226041795205e02755b25b4026000c404ea922f013aad92c40bbfc24cd513020bca902f08984eab64b6899624ad04bfd4c01a7fdfe8d7f0003109482f22e9b2cd0081fc007a000009b000049e0000140c8a22f4000110010c0284f400000136000093c000028b220495d178a80c92d42183f832354000668bce84d90802d50b00019a157aeb1e000b0d500064cd095eba6c88021aa000335b5d63dbd2800580400086829b24100d043fd20006a2c11d5178622d485cfe240060000056c880b1403404c0a0c826d25a89008b04eab623416a39ff42640116504c8040580a4f009fb7fa2f00007a20c292503bfd297f0d3d52604a20bc4a0224940cff53000c2520bc8ba6c02f5476d7e234548022c13aad8b013ab4f00b048121a029bd0281792403406fcab41781941781040944afd5c796c405e56809f917812049a09052bc9354364900d00bf2a346d4980428427e5f86f571e4883656801feb6503bf0e819fa6044945db5fd02bfa7d023fd2823fe45a4917926453fcfccfc3f9f57e449179d7407eaaaefdb124c4704fc27efc25b02d5266a860884149f77e45ea037e56809f917844500bf2b400ff5b030685e0604ba36035fda2441f85e0031ffc85e0c23aad86a8ffe5485bfe240064a9ad8a80c20ff8178a90bc0064ffbf120275496cd06bfa85fa4afe1c8b3f295fc096814033426c94fe3f2d00a000c3414d9019fd7e490c82bf24220401049a1364a7d9f9101024090d014de8502f248067f9fea80f40bc9fb7e1e8bc00c40bc8eab654805e2a007a017a83022f04ea92d8d0bc38e77fa0bc104ea800333fafc9a13642000443aa00ccfe3f21a09e3f053648818a77fa40600026c000480058767e0000027edf8000178d127e9f82ab3f0002bccfcbf6cc44bf00009f87f3eefc2f022082221024fb3f50d0af04edf814d9220019f57fa54f48bf864eebf0939587f03efc483549823c5f917967eacbc8bc041fabde960e90c9674a675434c011e0fc418169fa2c0f5458032a02cfd5979178083f57bd2c20c96749649d20b9fc153f21625f5f800b600a11e03178b50c5a8bc99039f3f2aa3f092c14316a18b597c7e0e7f4c9f47e4f9bf27c9f93e2fc12c8025f1f9246df91dafc40c702fc1397e2e8b522daa1cfe98197859e1ec20f2932c23c8bd9dc7e53cb0064c8a791640bf67c1f8eff9ef7e2fd039ebf2a9bf2c0ecf73f4e7b5f9d24b266771fd3f45801932baa7960d5261234fc8eff8ec7e45e2cfd59791781c03f2989c3f25883f57bd226584780db160018bc5b645862f2648cbf475bf6c300e78fc07667b1f924a658a11e0325a810e7f25edf8600067a3a9f8801555f8007a7adf814347a87396fc9d4787a47830123ca9279aa032a6b3d752f17e907aebb2f4211e4b5d00448f00b60522fe47cb2bf9b97ea85fda7fcf53f248bbf8e87e5bd3d0fc4a79df91e44ca791fa3cb04f3a2627a1f839fc8f00c999e97e47909fa051e2f3b22cfc6bfc73bf179027e808f3a6fafd31377e751e1784e7a1f961cfe12d1e204c4f160789da7e4792574a3c8d7f245eb22afe399f88f4c9e037c7e8f4d3cefc32765f849cec3f24354982395f917967eacbc8bc041fabde965064920492482008e47e2d20f1ec02847834c924092ba00067a38df880f504f000f4f33f05132c039fc27eb62c0193d178b6c8bd17932451fa389fb6417a0f004f2bf7674929901220aa2fc48862ca6d209e37e42c1ea3c9af7e5b64c1fa44dfc70bf1541f96f002c1e8f065823c34f4b2eff007aa2cd0e7f019509277e167eacbc8bc2a6bf2213f083f57bd20964cbf92c9a527804020302802e791f91e4c5947b6449fc703f2de590a86594c11befc44de9f940c5a916d513c800a29d77e6932ea9e58354982379f917967eacbc8bc1bcbf29841fabde952789f904b9e17e26fe9117f1bafc54c7e136f0f98fc583c9bf8b29a3ede498f7efc2d3c6fc1a640004880a96fc40c88f2996a9e07e8f13c4c08002441f82fd04f0009abf0020f000000cf13f2025939d57e9bc7fa4f9967e0487bf17822a53f27889a3f34083c4c59d102f1150400911521f88601611d52182d503fa785f89d47e00c9267f21cfc8d7f05477e4417e4e9bf2ba4f0032a6b3d752f17e907aebb2c82480892109090d7e23483c7b0509dbd3c0fc1a64920495d00033d1b6fc407a813c001e9df7e05360413cb211e45e8edb161b3bcfcecb01ee3c5b645e863c490c7e8da7ed80004e23f104009587f2c4fc1a3e735fa73bafca81f7e009dc7e0000276df9398fd386fc182e9e19396fce91ea1ce53f4e769fcecbf16d53b0fc52f4fd519f94e4bf03152c90333aefe5e5fceb3f166721f839d57f328fe751f9515fab69a71df87a9d37e29636d2715fce03f04a6e9fa67dfacc93f9707f2c0fd398fc8bfce93f9d17f3a0fe73dfce73f9867e4ae3f249249485bf45abf0afbc4925ce9f95447e48dd9f8461f84b602ce6bf29cc7e45fc39cb7f394fe725fce43f9c77e9867eb2b8fe561fc0fbf96f7e583116449749f7990a7f168fca8bce72fd50df92d93757e22efc92c245fc4d13f4e33f9c37e9787e16c9ba7e9927e9c57e11cff37cfc01388fe70df99787f2c4fc34113f4df3f298a0039fc92a04073f8648bc8645ea039fc9097e8b37e12d90dce1f95427ed901cfe1ba3f08b3f00a0e709fce0bf4789a17e4bbbff7826c214e03f4173f9be7e002937efe60df834113f4bbbff79b4153f9be7e200d0a03019bb7eba8f0c2c11e45e88f0c495d178a80c92c831423c8b249024ae80019e8af7e201505f80079ec0a6cb08f22f5b16003da78b6c8bdc7832421fa2b9fb640e6efc077a0f7606ca448b06a788f22f423c24e8922f59077f15afdcd9f803737e478196211091e182d77c7e5cdebf9bc7e489b97e548fd42ff370fe6ddfa3c92d4ddbf50000000c001a141e474967deadcdd3f0cb5cfe4dcbf000316a45823aa2f0c45850eff01ea800c0167959b37fada917f8cbf517f82f24bfd370fc0f412f3a05e77de09877e072eaff59e4bc5fa4e3ceb9abf2a7cff1e578300dc9f9def stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5:=rdLv WT 1024 250 [] 0x48f8fc491b2d83463f4c97e53e50d45d7c7c77f8d8b47b06ad83cb723ba0d7cf521ba8bcf8b8fd2789e8fa18ba9e4ee7878fdf0bd17c9db9d72f889d36ff3f1e0fa2dc892e5d25f8de1cb1f60262e4f8647f19b7472e55c7cfc0d45fa54c7f00ca795e25da0bf369e595e2871f7dfe3f94bc7f2ff8fe277d96e01452dda1ee2871bf99b012fcda37cd0c7b8054bcafa5d8f72ff8dff7b8e97d0094395f368df9a18ea8f738f1f9a1fa86d2bc3e8e8eb9670138f41dc1d50eb9f899637860f45b80532caf21b4af0fc81fc3aa2f83063ae5f041cba93dd19637e33c5f8c8df1bb417a17c972578ddb0b95ad0bf19216e17c9725786f1bb1df51f8268b70be4b92bc6ed0568ef97b978d0bf19216e17c9725786f1bb417a3be46e5e34545e553c7e891acb6a3b8fd42079571d51791d71be30622f2426b29f7237c6ed056c77d45e4bdc7e908dc44ee685f8cf288c932a444b3f28df7172cb2eda1de0222f9522259c3ef9452cb6c04b4cbef798edf298bb9658f714b2d351f4d0ef01117ca9112cfca62ec52c7996992f97c791fda17e323bc0445f2a444b3f28df71731765963d8a58f32d31fc81e325f3d83dfdde578770fd2bf517e94b1bf28e3de835d1257e5b7bad04f6249a27687bc5a34f1241ab34e323de234e020cf9a719890133c8ee725f123aa3d83de4864fa73c7b8af8f796eee31fddbe3dc2151cb3f81fa89acbb1218bf15f8900aa580fcc4d65f3d46fb09a3d96ed0fe0f720b417e37a97a8f6e265ab42fc647f76d8f79c317f123fa72c7f4e38feed71fdea37d84c7d854d3967f23d8ee1f482c7da71c77fb4e1454f6ce18ef1bd4bf23d8ef20b8551f4d0fd37a96e41682d43ea07ec2a8bccf6685f8c8fef51bec2662f91ec7720b416c1f903fa1545f09dc45e67b06ac7f21b4ab87d8ea0b7821564ed19da346b87e01f7ac9bad0ef2330141ba4ecf2e462ec25f3b2f45bae5056c77d45e4846e4f48cd0c273a53a89e4878bf90b1d327d47c7e436795ca56377b1c7f23b0cab8bd921449286ac6fa3bc0a7dce8b588c5ca7911dcaf28d8fe1cb1fc2d14f34341570fd1d517e1d71be30702bdd7e82ea3bea2f85ee3fa046e5f0041190aebb7
theorem stop_l_7_5:LV stop_T 7 stop_d_7_5:=mkL stop_x_6 stop_d_7_5 256 4096 10132 434 0x34f4f600000000004f33f0000509e8209800013cafc000083c0001402b0df98c00d0660000024801601ea32cf1f8000da230243cc46000c425930975186404d44040183a0409204002da5f8005b4bf00000000920040060a61611d521802d400000248010609029810000000024801001823ffc930b00c4a90c016a0c1092413252da1f88305858c1264196d0fc2c19c6092982c66524600b522f4edafd4f0a65e6018ea60de22f493cc53c1bc5fa7687e6a67e413041bce925a6045b6b85f8d7fac27f1e82796d4ce925a609e5b4e95fa6432fce9253058018c31afe4445a612ed9df937fae07e2f121a91f91241698000108102c0c15beff46bf96cefc306a37fa3dfc0ca60015bcfcf3c000346600030204630406d7df9179a23c798cd207f29681fd6f2c41302460499256d79f94c1254071fea600625836bc78116496ed75f92cd03befd9a92c239faae7a3c7806add7fbcf0003109482f2291b1a0207f0524ab71fd5f3f7677ed44fce91f908bf22f4b667f9db2bf0e7f4ed91fe62c85fcf22d308b0da783260273fcf3ed8df917816c4fca76c2fc97a2f00eff1a85fabc841f917b4f179279e8bc77fe891229ab6dfd5ebf0088dbc2f4cc99d2cedbc2f0b2b30208902c0ea674929812408998164fff30bd4c1008040248161adb03fb5c7f6b4fed55fe61913ffd2de4dfadbcb1b98b607e0d5b4fcf3c01a4ffc5832669cffe795afbf178daf3f4cad75f9601a99600b5c7e0dbcf17ab65f9e780e8df94c839f92cd178eff2bed4dfe61ea63bfc02794cb073c4d08e78bc4f057906bf2d3b797987a6de2c9dbcbb5b7e4334f5af33a4c26d6dfab61fe61a7a51dfe2f224cb22555aeff49265834f4f6000000000abb7e0277df8000140018b2064c25d4619013500d5acfcf3c6e600c425247a55bc25acbf67a41df7ecd409e067494f31b6b4fd6f064c84fd36f57f3c93cf6b55ff3eae9fabf413c2de01d1bf5ac3fcc2bc01325742b51fabc27881d4ede15e4582d5df84c00cd03befd9924b597e2a14daa455cbf31b730c926d61fedabbf1440b780cc2bc16f160332bc2f4c03d0000004ef3f000020f0000517a9820200804902c00cb567e246abbc3730c926d51fad49f8d50071f86600f56acff301ab4df9e78dcc308071fe6d52c0c9855eb1f1b5317a0027808062c331b6aafc56a8ff31073f2c0623b6a6fc5f3c8b10799ad27fcfab77f436ff40053179d63b6a4fcc635d68bfab67e0010cbcf4aff9d257fcf3c00800884020199d24bcc09604c95d0b38c4f135122da262f5588c0937fb517e248b2626ff98209df8862d94e6facff4004410010040908a359002800036bbc496a2fc546b1200181449e800022008801400f40000413c0001560000140c8a24f400011004180284f400000413c00015600001400030b08ea90c01640064a9aef16a0c00b50003d0000104f000055800005032288bd00004401100281e80000082780002ac00002801e8000024c01100a000032612ea30c809a801e8000082780002ac000028191449e800022008300509e80000082780002ac0000281e80000010780002ac000028024d1bf10302c23aa43000b4593c006d778b506005a842c00f40000413c000156000005032288bd000044011000a07a00000082780002ac00000a007a0000080c012600148bd000000413c00015600000506833b3f1601933563f8d7fd23024c5a5bf2c00354032668519d00024bf500000c9855ea3ac0932f5590000ca8017a04994648425200680b064cd39ffcfd5a7bf17969afc5a53f2c0000326685192000507ea048020448fcbd56581930abd63eb02c000066d41faead39fbbc0b4c7e2d25f96000f45533f280007a13bce802ad40c0935a0fc4696bd500c99a14674015640407416bd5003342779d00559000d03a2fca064cd0a33a00ab50960904cebf21d0e93f02806684ef3a00ab5000030b6a86741000020336bf10cb020026da83f50bd28009cc5406125a8324b5064ba2c008b300c92a40c92c800000150c016a0312c0846040bcada7bf25851eae3f4b000007aa17a1bfe5ad39f800001e718a80c24b506496a079c65358c19d249254b6661fd1e41922a2c8e946a0c6f2c28f66496a1e6492492810cbcc01124204804a0432f301ef10c8f7826f05a800c14c2c23aa43005a89312c0918116495b4d7e4b04952247fa58000033455a63f0001892bb18a80c24b506125a8322c08008f540af4ccbf092c14118c25f849641bc492404a0532f30044910580506022c43dfc12c354ef36a5696fcbd50497f9eab2000c14c2c23aa48016003254d778b51001600312c1aaef022cb656d29f92cd00a0fd9d64b0000686ffd655692fc8745803315018496a0d990cb507a5ae8b00cc54064952c0c199322f400000369987e125802e9e7f000159216a45e8dff06f0188bd20f3dac18f4cbbf0865b7b59d24b61ce7e5de58660de7492f30360432f303654432d08804444584330040092c00080200043414d921a5a7ea9db5fa9e445ea8bcc1249255a2d69e2d7306567bf550bf13b33f333bf0092c39c7e1cd7e0510582086a839e045690fcada3bf259a28bd14b0100020406d21f926aab2a02ac68a00056043656d1df92c110440402d19f9688fc400d52603563022f54b04ead6480892008842c6a6101bf10000010bd14bd12a00800082c0251160940090244b0d4c40821201120809f8800d2c00188694622c5d565ea8104401108cd1f8400fc58004840020406d19f9221b457e412220020968afc81000092b532046667e00010203688fc935458d4d418b13aa8c5406496a0c92c80000d459a50323ab1862222d44dfc77fc64b31bf4ca96988b45abbc1a82784960a09e125802801e93bc45686fd5684fcb0448042b417e59f3f100025682fc044113077e4da03f2072df90967efcacf9f8808340000000000281e80012b50180224905673f2a81f806641fe802abd0734fc1ca7e500064c034002ad40000c11d52404998a80000e62a20116600f518000da8c32475730cb5950e6000018c32475730cb5950f358d32c64800352608eae6195b2a24e62a07a0026c0000000413c0000288080061d05923aa4305a800c0164a9bef16a0c2d400960087bf8323a2f30c8e97bc4545bc7f4790648e8b0c04414783309496224402240199bf0715f89a50bcb011bfef7a8bd20f3125d122a23dfc9b223c80d85ee60cb500d8410908102492c0050398000062c91d5cc31128b0d2654b240662a0324b20d477fbde37fca3bfc004fd20f30492495d04f2ad8324b641bc427ae60c0eff20de05009fa41e604fd20f32f78d7f000037e813c081237fc837e7aa2f483cc4f29635fc95213f483cc27de35fc37e89e01efccd8dff25896dfaa6c6ffdbc2c974592ba5633378fe8f2258352792c51e021e644458290798213d73067405b00000a13f483cd518d7f095213f73063de35fc0dfa27807bf30006212c984ba8c320264006a4c11d58c32e654730d60c002304924497409e408c1413c02320de050027e9079824924ae84f5cc1afbd6f20de5027b3062de41bc00a49e600213d730674008b000284f660c5bc01745b306b78b00504040183a0b24754860b5001802c953532ef16a0c2d4059800018b2475730c44a2c349800198a80c92d40f4a02b04924497413c6c190000015814027e90798279024d7980000df59027ee60db1afe7783655e80278432f304f219820000de445ee60db1bfe2c0837b7a0432f3500006c08659d0006c08660801b08660b003610cc9600089e1745b30674001412630000039848c00152efc8bc003164090f322d317862d48b4c2092a51f94000c5800a0002561917a283cb211e092492ad16bef06b4f16566bf549bf28278492161ccbf0e0bf010824a957e500031600280065a80625160001ac960c8bd00000020f000055800005064c28120409800000c693198602220888820d02779d00559048441111012684ef3a00ab2090882220209342779d0055920005a16b240035483c88b211e369e2c193117a29e05fb598fc6bfd493f17e827816074e5dfa6376fce925a6d25a890089a04c0bf1ac47ff8b684c04889004489a04c03f162847916448812576cf5f80010f548bf2801e97f7e1258029161a000acb7e8ebd12fcfc00265ab04cbd25a826058a0f222f53179824924ab45a8bc5ae64caca7ea907e504f0092c3967e701004001041104000001800012c9a259730204060502cf1fec60000112cc18c0003685000019135730cb9865aca8151cfc8bc0d30280b300886aa5fc8bf80024009418151afcc6058ebf5863f06844ca45fc3289bf8ac97e2cddf8bc9245fcca8fce6bd5fe69948bf9126500a8c7fb1800003d106acc312410140006e619261ab3b7eaa79600799516fc8bf4e7fb9f5ffc8bcd05843f2bd9f8cc4ae91dfe2fcc3d2499609024d0482a324203654fc93402d6540ab0930d25559606685453f0578f35843653b297e4b008000011a169e4168aac8202409342901f829de49a0169e49a02ab2409024d0482a324203640fc93405564812049a147efc14ef2420363efc93470155904404111106800000ab2d stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7:=(stop_d_7_0 ++ (stop_d_7_1 ++ (stop_d_7_2 ++ (stop_d_7_3 ++ (stop_d_7_4 ++ stop_d_7_5)))))
theorem stop_l_7:LV stop_T 7 stop_d_7:=(LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 stop_l_7_5)))))
def stop_x_7:=toC16 stop_d_7
theorem stop_n_7:2810=stop_d_7.length:=by decide +kernel
def stop_d_8_0:=rdLv WT 1024 512 [] 0x269c7f1ef8fb6877c05c5f9c477906fcbe9d19e111f710a97e591ee1dee817e685fc647f8445fe247f9647f9846fc5ec7be062fd61deebd2ea1fc5f637f37f7a5f43f8dbef4b787f385aaf4fe0fc67f7a5f07e4139de9f8791fba17e323bc047ed48fd1117f123dc547eac8fd611be2f63de062f6c3bb9349d0fc3b63f9145f92d8f7551fcf23fb42fc647b808fe651fc4ae2fc89c7dc08fea91fc222fe247d8a8fe591fcc23bc5ec7dc07f1338fe22b17ffa3bc70c7f1858cbeb0f61f5c3f87ec7f1b38bf2c71fc5ce3f4c1db2de0feaa3fcf23fda17f191ef60097e07f63297707f811fea91fe1117f891f7151fe591fe611df17b1f7818bf587bb905e984bd3e8f237c4d15f0bf011fea91fe1117f891ef151fe22c97e611de17f0317eb0ef7209db084bcb778fe4517faa3f959c7eb7d8ef62b1fc32637d58c853c0477aa47f8445fe247dd2454bf18f8f72191957818b7587bb904f5892a3f105c7e2ab1f8791fed0bf8c8ef8098bf5877b904ed82d65e7cdc7f12b8bf7071fde663ee67c7f1975cbd35b8f754350b59f41f904c5acbe0fc6262d65b8f23fda17f191df01692fde5e3f837da450c9f9138ef0df694732fc7563bcd272e5bc37c81c7f8447dc547f9847de062fd61dee413d60df491fcd22d65e9a17f191fe111fe611ef818bf5877b904ed845e5e8f4c7f3818ef993417a61ea2f0f23f742fc6477808fda91fa222fe247b8a8fd591fac237c5ec7bc07e9158bffd1be3863f4c2c65ed8770f6e1fa8bd2f5345f0fac1fa4237d247e8b58ef690527e43b8b0c6fb058f730b052dc3f1e8fce877c047f4447bc547be062dee413b628bc9178296e2c31ee6163bcf544f8ccc7ba08fe791fda17e323de4025f03ff0fb3cf1fd523f8445fc48fb151fcb23f984778bd8fb818be0f66292f6647d1158bffd1de3863f8c2c65f587b0fae1fc8bd2f9345f0fcc1fc423bd247f0b58f793496e4117e791fed0bf8c8f7c804bf787b9e78bf088fb8a8ff308fbca063f8a45f587bb904f58051f817e40a5f1a1fe111ef818b7b904ed8a27b22ff2f8abe3f9bdc77cc5a0bd3bf51780a3f1a1df011fe111ef151ef818bf5877b904ed8a2f43660a5f261c5fae98fe9831df2fe3f8223de4152df0314f7209db144f642ee5792dc5f94d8f74c31de9ae3f918c6fb038df088fb8ff8a97e53b1eea6e62bd61eee413d628be0ff8297c6877c047f8447bc82a5f9847785fc0c5bdc8276c513d94697c55b17e2a63f9bcc77ab9a0bd1671f4791fed0bf8c8ef8098bf5877b904ed8a2f44de0a5f3cac5fcbd8fd34bb9766aea2e8f23fb42fc6477808fda91fc222fe247b8a8fd591fcc237c5ec7bc07e9158bffd1be3863f4c2c65ed8770f6e1fa8bd2f9345f0fac1fa4237d247e8b58ef691de4c7c2f890c5f0fd81de42e37cc6f85bd07e343be023fc223de2a3df0316f7209db145e48bc5fc87e8d98df1ff1fa4dfc2dc4c62ff03bc85d45b9e47f685f8c8ef01a17c1be85a4f8af8e721c997c17c99a5b85f0d1fd523f8445fc48fb151fcb23f9846f8bd8fb80fe22b17ffa37c70c7f1118fe30b197d61dc3eb87f22f4be4d17c3f307f108df491fc2d63bda47f1e47fb42fe323be0342fc5a3bc87265f668de17c34778447dc547f9847de062fd61dee413d628be028fe2ff1fc2ee3f851a5f077a70be343be0262dee413b6289ec877d066cbe7938bf9631fc64cf2ecd8d45d707e343be023fc223de2a3df0413f6289ec87e8d98efa6e976f2317eb763de57c77cad8f76877c047f8447bc547be0827ec1c72f4d0ef808ff088f78a8f7c0c5bdc8276c2ef2f2d0ef808ff088f78a8f7c0c5fac3bdc8276c1be049208c2b6a7
theorem stop_l_8_0:LV stop_T 8 stop_d_8_0:=mkL stop_x_7 stop_d_8_0 256 4096 53461 0 0x2000211807397e000088000000888888ab000008020e00108c039c3f0000440000011111115600002804617c8b0cebd1a6a3fc46f7d57dcf0cd7f9223031aff8c31cd5f80179101f80479f800bef1862594351ff19644de5211865cc17a800f81c57ce9d7a34deff81dc8d49fa464a9bdcfd31fe4847a18ff1192a68c7fc7a39a3f01dc002f21fbf235adc008ebf08c5c4b06f98d5cf90003afe04bc9cc9f9224b00aacb56e7ea87cfd0f5fd6125853cfc238fc0015effb88d47f964f13e00ebf80025e5852b2ca07a2a8ff0cea6279224493a537ea80278ac60d424bc9e044fe0979509e0bc1a93f41e4f2b37f32f2005043c7e4f15ac1ad7a0f2797b27ab053afc236fca97889fc003ea37c0a7fc0398bf978022adafca1dbfac29c7e11a7e005000001af4c4b3a5c32dbffcc424de3a5deb98304ebf81cb9f801ac002ba337a27f21bc31aec64de0022b1ce970cb71ff322137857466f3afea1bf4bbd73060a27f0b1e858c81cb5f800b9bc02401187e04ac040000888823003963f00000558000000c62400030f0081c046baf023739bca388888044021c7f119bc0e56fc0003800bc10e9f800070001e339d5d7a6538ff18926f0c6139cde2a7fd4de8f493184321191c7f137aa3d09181ca9f8000b9bc05ac04608bbf012b0280122021cbf100032f9e8d044fc6be2ef81611d5218024c1117a992a68bc5a8300014cb2afe000658bd191cfe298c3e1025a021bbf160061aa779f35f8e7c65f2c03266a1ff5d4bc5e0581ebaecb2204a4b010003a20f1ec4d2967f003200fd0fce8559d2980af82000803cf3f2185590d48b68000a4fd11c30a498442a44c4a219f244c1a51a8e7f2432fa7aa4f0e15350ffaea5e2fd28b03d75d97aa4f223926d2593444c009022083830127ae84c011cfe430ab2196a930242504f917943ffab2f22f13aa45fc320fd5a792c25083f57bd2c11f0f5af4cd28de247127b4a357b97e47fca9f5d59fac03024ae9b7f16b07e4a3bfc182d56c7e50d9f956c429b7e1157e01447c33a49fc36747e4dfa14dfa21fed60fc77fc3cd7c977da7db28087fc1acbc00043fe35fd407a012f1782e4abe936fe0d5efe5e0bc1802d56b7e50d5f956c4029a7e1147e01437c33b186ce6fc812f26fd0a6fd7587e6af7f2f4be63e4b3ecbed949e0d32780e383e78bc324f30df9ee2f0c55fcb573f479234f10d347817a60f3af0c982793792549bca86738c35cc994f221ab53f4d0d1fa3c02997e1137f9a68f0bc13af3275910090d3122c11d5178622d406496a13cea64f007cf0bcd5cfd1e1a629f177d1e1a6a2c092a68bc9a88869925481925a832655fc1a609e00c5e8c31cfe4861f4c0313daa4f24969f7ae60c83788b3f96ad7f4f5cc19378d3c0a0f1bf453867531bc89fb0f26f58f65f18de14a79bcb55a5f94337e55b0641bc00b5e83cde5ecde6c809d5160193350ffaea5e2fd28b0107eaf7a580313daa4f6abde6ad7f4f214faeb0fb601e89bc20f0a61c093c00000000d58fc000000558020f0f6000010492100120169078f65001937b5413c41ab1f9d0ab3aa74c9c93ca65c010f3886ab7e00001ebd80079c00a4581255a2d55e4c73883d44f2449600a09e001e7000a70c4c4f3e8a27e94ec64f2b55bf0793cbec1e1dc9c9397279249c78e7561aa9f87601b01e00776006c000c45ee3c18e76f4b62796c432036580f003bb0360b0e1c4f393b589fa6cc793ebd6aa7fd93cb03c2782604001c7c17e82001107e024f04dc9d5002f4d741e13dec81000008247e22789964f01cf917c45902f0f8fc7ff84c7e2f0cad0fc864fc81252cfc887bf249226589e70c96a1c9f2d482f0c9524b654c113f0000002afe584abf809964f15265a9c0841f000036f82f0c00218bf000873f00132a58e7f0001302c09e13d2afe4f0064c93ea809fa05e4fd522f27ab76f8d7f84b7e2fd027826de83c9e4fb2d93d5a52afd310d7e57fcaf0bd327809ff938367e4f027fe05e09813c0000004d800024f1dc174c00020f03d9027800003e83f174588527924b48b2fbc1997df7c4acefc85efc24b0a51f842df8053867530d8f913f557f9d45fb2f3fbc41e756f7b6dcb2be6bf0000000b3f9612cfe53057117a01278000000083c3d804d8000003f43f0000010027849d29c33a989fa59fc9ed22797de0c9becbe527eaaff27965e45e013cab60d4526fc214fc6f41e4f2f64f36052780cbf860afe8fc997f2780203053000034f809b000049e1c247fc00000f3cfc000000a1c21a99000093e178842e7e004c212fc0a4f0e4f4523fe9eaaff513d978bc9941e13dec4ca39fc0000009838a4f008040980000009b000000473f80000005386e986889949ce49fa29369245e499135f337e8f928bf557fb965ee1796ab33f542d7ed892651493f0843f1bd07b97b736057b97e00003b88ff800eeee739ce5595f942c7e492d8522fc20efc4055fe52f0521fe01b7f00053970025e4e7722f577979b7f15647e50adf924b601483f0833f17587e00025e0501e69e7057e8227e39fcb7cbf53dbc1f9f35fbf43f27bcf3f0e7f7b97e00021fe5d61fcbd9e4f649e6e4fca153f2492481f3f220afc927b0789d3c055f0e7f181d7f038fd010fd1e0019478bc86dffc902f0ddb1fb7ff7577e2f0dca5f8e2cfd1e435637e50a1fa3c08651efc8823f29a3c2f4dc15f8e7f4793c307a653fc070e1cfe9b3c5e53978bd9e41e49ec83d3157f11cfe29e63e8f1dbfc7c53dfddf8b7d57ef92fdf05f91ef66fdec9f8a7bc53f163bfdc3f91e7747eed6fceacfdcddf8eff02b13f213bf108f251cfc881bf2492ede19d9fb3abf1c15f8e1d4f2d9f4f25cbd4f20f24bec06467f4f6457e499620a7839fc6df0dce073a06df94f2c0873f8f62fc366fe65ea79979643fcb3c29e45902f0dda9f8eff7557e2f0dcf60720f3943f29e1585f9099f9024a35f91027e4925a613ff1cfe8f29e18fb5f83eb3e1cfe49e8f13ff29fe8f27d9f53d034fc8067efecfdfb5fbeebf7d47ef90fc7b07ef88fddce7a17eef26fc8f3c4bf3c0bf42fed3fc8f42fe69fecf32f23b9bf7697e7547ee6cfd0bf81581fa803f4257e3867e0f641e7b20f0a31f8febf1017e0537e0387e8f42fe2670e7f23c8e7f04fdebe4780327a51e2f1afe13c817ebb43f1afeea6fc5fa23c813c0e945bf4c401f9d4785e9bb841cfe38713f59e27ecbc4fd70784fd7ec9e983f455fcb862ddc9e0e7f2c9e6af89fd5f8fb8fc3e03f1ebdf86f24fc5af7f7887e4f00fcb379fc497677ebdfdd49fb9abf20b86fcabefc844fd085f9d2bf0864928a7f6f0ff7e4324bb794ff24d3c83c873f96279cf86fce1bd03f2d9e192e5e1b3c83c93d9079a79079a79653fc39fd2f92640381cfe593c7039fce62f8b021cfe3d73f0e5e2f6799796cf0bc5b57f22c81786eccfdabfba8bf1787d9079ec83c055e7e4207e4092897e43f9f92496993ff13bb86e0473f9dc0e4f0d6fb4fe93c7db7e01e8e713cf22fcd57f1afe1dfdf93f61bf831afe4fd6799789e2ecafc6bfba83f7347fae4efdc79fb8abf70e7e083efc748fc8db5f833237e39079cf64f078510fc7f1f87ebf0877fa0377e03afc6bf8aee73bbbb90f8a2fc9f3f63f7eb7efb4fcfa6fdf1df9efdf9eb5fbd63ff7a9e4924afbc7647e7477e124955d7e5079f924b6143bf0793f02b783f8bf27c9efa6fc1ea53fdc9e5dddc971cfeeef88fca9e59e4997967907927b20f5167f2c23c8bd38a7800c8a7917b7bfc192ec6fc77fba33f7307e40ab8fc83afcb211fa50cfede1e2fce925dbc3153f6297e3a9fa39fc3783fa7e90ff67a9f2fd66ff2f29fae0fa79675fb00bacfe9ebaafcb1473f81ce53c478b737cbf002fd3c967d27e51eaf56fe5ea7997ab3d4f16bef16bef23c7627e7457e3d9079ed41e02adbf20e3f092c2857e0f07e050cbf9a79c0f42f89f0f4f69f3ecbf1f19f81bd53f2df2fddc9e41e4a7fe93ce19d1cfe1bd0bfd0f20fd4f2517fbbe3fdc0fe0c97617e8bfdd11fb97bf32fd21fee45feef2f767eb933f53dc35f9569fa7fbf41b7e746fc6d8fc19913f1423f1fb7e1defc205f9ef5dcbbbf6e0fd01b3f01c7e8bfc5386e709e49525be09e495d27de427afbc18ec0fce86fc25b504f2ad830a0df83b9f80bb81dc27ab8e7f03be4f56789eb2f13d5c1e13d5fb27907a8b3f90c5c897716e4ba0fe93c07af1efc5a6ff7877e4ef6fcbdc1fe0c975f7e9bfdd09fb973fd05c27e5597e4177e82cfce81f8432ce9413fb7876bf3a4976f29fe59da7960f3bdf3867473f86f40fc89fa43fce9bfcebcbddd9fae0f72cebf6e583cd3f41e69ea53fc67e2fe8a39ff76fa8e7f38317d716e13ce4ab92724f33e495d97967997ab3def16ba2d7de0c75e7e7417e3d92477ee0f21f0fdfb50780ab0fc82afc24b0a05f83b1f814cbf89e73819cfa04f7019770389fa39fc393f5e39f9a7fe35fc3bd3f27edd7f064baebf1afee80fdcb5f927e90ff2cf399787257ee3afdc49fb863f04147e39f7e4f1b5bf06642fc500fc7e9f875bf0807fa39079cf64f07806afc06df8d7f09ce0b92ae0477c39fcf3afc327de43257de0cee4fceb8fce7efdcf9fb963f096c86aaefca09bf2ad884fefc1d4fc0ae195a786ea4e724f21f79d7e1873f9679265e59e41e49ec83d42703873fa65c8f027039ff4a3c5e753ff8bf439fc9a7ff17ebadbf4ffee7afc5fa23ceaab3f4d049fa3f439fc3207e749f9fa61d2fcea3c2f4dd1e769e1cffae4f07700e39ff487fb3c73f8bcebcbc73f8bd9fae0f1cfe99d7ec73fa60fd08e7f5a7870e1cfea4f00073fa64a8155f00e7f53e1922f21917997967997ab3c2f263ad3f39e3f096c86aaafca08bf6cf641e7b50784c27d7e0e87e0508ff9ddce738ee77031f20e7f70ddddc97a7bbb9273e93cee1873febdf359fc93bfeef2ff5cbf9062ee2fcbacbf3bfee76fdce9fb95bf72a7e65fa43fdc77fd8bfbcbdd9e7247ee38fdc45fb85bf2aa3f4fe7e820fce79f8da9f9abbf0663efcc79f89f1f8fcbf0e77e0fefcf7aee5ddfb707e80d1f80d3f3bfe0d3ce717b9a79ce7f785ef4f08102010ff12fc7a9e4aa9bf281efc8124f6fc8733fc7abd2f087f99e24f9783c5e43fe5e4f17b17f4bc5e39fc3870978bc1eaf22fed5e0f0bc4e1b9c27927dfa709e03d04cbc4f0021fe978bf49c7902781d27a7eaf0e57f8fd4bc21feaf55fee09fac5fc4fd1cfe1c38978b83c27ebf62783f69e41e421fe4cf2179639fc4bcb62fe178b9716e4f712f3bde2e5c5b93fde17b82087fcbc9e00087f897f641e7b20f01549f902df90249e5f90e47e5abc04bd3a7870e97a64f211e0333d3f791e05c138060008021fe978bc311e435517e5029fa3cf641e7b20f02193c3f21c6fca68f0bd314e70324902e4abe80010ff097896ceaa83f2812fcab60c2777e0e17e5074bf69e97e93d2fd7527eb17f4bf473fa5facf2cfa5eae0f9792afdcbc83d436feeeeeeeeeeeeeeeeeeeeee46fce20fcb82fd53df9021f9ce3f1b4bf199bf1773f2767e0e07e0fcfc8000e21fe19e1dddddddce739cee5dddddddddddddddc21ff77fcfb87bf70a7eb80fd539fa7ebf4077e736fce15f9b43f3567e664fcc75fb8b976bf2757e3f0fc37df83ebf0527e0e738bde5eb4f0e1d2f527a5eae39fc97a98bfcbc9ce73b917abb99e22222222222204043fe5e2492a9afca033f2496cf641e7b20f09d1f8379f94897887f8d971c478b927259ca3db7c78b6f1e2dbc791e39cdd3c027e3f0031c7e0fbbf0ecd978bfc0079653fc3bb2c73f870eecb67bb2e5e1d962847a62dc53c967299700033ce5a7800e69f8001f1f819e50ec703d473f870e19e07acbc0003c9b2c73f81ce53c478b7703853c96728f6dd9bf9978ecb21ffdb3d4f16de3c5b78f23c739b1053c27dbf000fb3f0019bf766c508f4c5c9392ce532e000679ca0f2ca780e65f86cefc001edf8cf00f5ec1e593c0f529fe1c0f51cfe1c386781eb2f00789d3c8265a0f91e41b19f8bc0c110d3c21a68f02f01251e1327fe8f4c9e298b7102f50788a7883c0237c95f3984c1e8f27953db7cdc4fc0a9379526fcc917f3c9331e6a8f0bd59b62bfe7b5d3f17e627fe5d1e69e9839fe9e4c9f98e7f26c8efde9e8f5669a3c0bc954b7e5015fa3c13af32759509c5f8375fe69a3c2f0098a792213164f1cf91f9947ab663f28f3cf245ead88fdae5f88f04ffc434f093d1e583ca9e8f2c1e1249249ff82a53f01383f04785a09f904cb067c8f20d86fc5e681a39fa65873f8753478178113ca3c264ffd1e27a62dc40bc83d44f2f69e4c1eba0f1764d475e531ce6530af88787cb6d3f6d57f18be78bcd84fdae1f84abf810c9255fc8649655fc04047e5bc083c69e298a824f2e2590bd41e2469e20f02d69e21310782011c90b4d471be2c336a3f006c17e2fa7883cb5a7883c08012492490012404da05f979ebcb39910262c8f97f5fe9ebe7527931f3c2f27917ab603f6b77e693ff279d4da35fb463f2cc88fc313ff27e960f27ad3c9e583ca927febb0ff46bf93ffaafe35fc928fe98806fc9e8f2c1e4f5ec9e5926f7e1b8fc030fc021f93ff777751f006d37e000038190df80002ac0000127841e1dc2ebd3000006067e0002b8f4f204b1b49f8084112490d3c0016c0a6fa7a93c59dc9d30041e229e20f02819117c9be0dfa141fa4f386753037b4fbd730641bcb1ec3cde59798cde232fe5e9eb9835034f02a5d77e69e6f01d5497e5009f956c1906f2d7a0f3797b379b000a4879a8a792327fcf85164f726d98fc5fbd4f56bf7ed6cfc5e43fdd65ee2f53465fd754f0665fe9fa32fea79649fa197f29e583f44d3ccbf92daaa43f4017e4dcfc369f960f75edcb52a7997f29a01f86ee4f04b00268168b7e0c0005b028cbf89e77274c0107913c69e2441e2ec1431cdcb3aa6f3a545de2d7de5b5f3f6b57e6967f0219674b3f9d24b2cfe01ffbf2de041e26f2f402b9324f2c87fa96978bcb5078d3cbda78b07ae83c5d8b5378b0283c162995c31cb811c90b000d3c41e34f10789a4092c0041e5ec00b00a487992748b02b93278b25deaf7b5ebf6b47e487f93d65e4f17a9a65fc9e755a29f8324cbfae9bf24fd2c1e4f5a793cb07ea8d7f32ff4ffc6bf935a87fcfc9ed936bf0d97e583c9ebd93cb500bbf0077e65fc253cc0ee5300359bf10816897e0c0005b01dc2d3cb0a4f1648ff8041e2469e20f00a67f7e8f03a64aea6a01d7c5e681a21f8873f875347817809081d1e4cbda79627ae4f272c9948ffa643fd534bc5e9a83c9d3cbda79307ae83c5d9302d3cb11d1e25a93c04044c00206069e20f1a7941e098000b60501367e7e45ff3d7917f4f377773aa6f7d24d5ddcde5ed3cb737be9164f2932631507f2fe9f0bc87fbacbdc5ea688ff9d56877ed0cfc8bf9901f86248ffae93f34fd08ffad3dcb07ea9dff359fc8ff935951df9febf29363f0d87e583dd7b72c8059f8033f23fe29767d7e493f8eff77777729bc77f89bdce73aba9f14f80342bf0c7efc317bf0ba2fc6dfc22225519f93fc7e492d84d6fc1aefc4dbf920057e59e4000087facbc021fe59e0a059f1f92ff1dce5c00025e2f29bc97f89bdce7722f57710ff05f02f803423f0c7cfc003173f0ba0fd2f088895457e4fedf924b601353f06b3f10055f8011fa5ea079611e45ed3c5800c8a7917b2f0675c6bfbcbf4104f08659d2697e0f0d57e7492c0781c4fd1cfe1c389facf24bc4fd70793cb1fb27960f1164dfc147c0bc6df0001fd3f006a3f000d04fc00098164ffc70020f00004c81989024909084924a600593ff3312ca354c54f016a4f1098d3c593137f1638b7f3178b39e2f6737f9f67c5f98d3e09ff8b912492492a23f1fcbf0b97249343f21a6fc924809a05f967b7e449b40bf2c4ffc492492996d7802584001279958ccce1f35e04d69f983f87e026bd8669eb30e933ab4fcc264f199d319cc0989bf960197c4316c4d00fd9e9fe80083047cc84014c54f1262ec5a7960930a103310c0e60b224754ef01653e659319968dfd4b0be3024c5d8b5a78a65ea626f059298eb9888400809162997b02ca98b02d3c0bd00216149bfe6a2c2a2982be0ce346ff9a8bf38d4cbfddf24352d3cd69e487ecfd9969e6bde65a9cd9e5f91252753a7e659cd327e964ef20cab539a6045e2c3e262d94e64302004982e2d48ff900a62a780a6f2c82604ae606be1788c3e0003f57e00d17e0019fdf81200a800e048ff800009812a773be6092492f95bec7c5e59b97179127c011ff2b917f00aa1bf27e8fc9133bf0683f0b976c280e1f3e7ce622a6cc288ffa625cd32b5e48544a79909ab8b0126117e68d1bf90bf38d4bdf35e04d69e4b0fcdf833135ef32d7733a0544f414266fd2d63241357245ee4951c7cc6dfcb1f1dfe4a893f8bc02a84fc9f93f2496c2667e0cf7e0a73e68f9d3e2febf98a6fcc29bf3127f17886ca011bf952000237f2507000be32573039c2f36fe0a7c00000fc5f800578339f94093e36f8000bf30a6fcc8c4365114c29e8f74c5dc53dc5bbb937714f178b205cb8bc77f81505f8fc1f9024995f90cd7e4925a7af053d324b2794f2d7dcfa649e583c8be28fa9e5b3d325ea790793b2c1e04c08001c17e93c04cb526f27549ea93d8c013c00027a0f4d4bd78804f000663f013d07a6a5f60074c5cb8b1c7cc5e2f9e49b37e7b8bf3157f53c2c73fa9e24924925407e3ef7e4092647e432df92490132c9ffd3c9bf325ae66f2d69e4b8c29e5492eb0a7809960f007152654b37a6e2dc1c0000702f4cb078003b80000001f73f000653f0260b000c988bd24f3d7e7b8bf413cb03a99d24b4c13cb03a4c6fd30c97e7492c04f4abf93c33793aa27ea93cec6191dfd3c9e583d49e5d7bdd64f2c130d001791351bc2f10e004c0a4f0e04f541bd3d87a89ecbe300007dafc13506f0013d07a65ec0131c52784c283c808080000004381300000156000000175e25a61be05af28f88b2230f8fc97f64e7f186157f2c8cfd915fd3c5ebc02afe573df9249253f7e3eb7e4092627e4321f924969957f000df880df01af2cde192d433796a48c3521c055fca97d9735960f5720035e5a62781526fd513c19311663d53196a447ba7c6bff9f8f40d3c27e83ca991df93e9e580ea67492d304f2cd7a0f27a97d93eb2c074985fa618efce9253059c06bdc00720f88b2230e43fc60f0fc87fe3f18627fe6447e2f5e01c09ff95ce7e4925329f3f1f53f10d78b97249303f218cfc924b4c9ff8004fc580312c104be402049141ac8008e1854cb11c3210053153c498bb5000001bbc5a882c2a1863d7e0c6cfcb50c0e2997a98b378e1964c065a87f52465aa62a789317605310a3817a983831042c0000532d3c01602997b0359600200017c33aa6f01c1a65ea624f0a60cf8316ef150a87f0d498c2cc2a0cb4c35a792c31e3f358c6afca832d30d7b01efe030714c000093e036f80000ab0000049e1c26f0a0f4c000000f6041e2834cb837e9135d278de724fd2898de49b4958c9a841f3792c7b0f37965e6f46223feb97e9e135034f02a5cc7e69e6f01d53d7ea7d0fdb09906f2d7a0f3797b379b0029daf0062991c38629306498c932243e5cfbdf8c8372f1911ff357c8bfaebc0b96fc08ff8b917f010d4f1f93e77ed9031a3fd7825f7e0c37e41b976c091ff0005f9470e24fe1c880653786537849fc70c6dfcbdf1dfea4893f8036fe5ca7e41a9dbf27ccfdb59be49fcd96b0e1e49fcad830979f8309f89b7f0001f9400143f849fc3220143870380000080dca81c9bc073a324fe097c00002f2e4bf107cafc6be028f8000182fc1194980381dca7964f014f073f870c0f394f2c0b81c1cfe3914f22c397a9e65e5b3c05e1b8eff7178647b0a74fc7c8fc591f3d816fd3c1e0492ebf2180fc924b4c13d6e35e49ae32639c4380001c07670561304eae0faf0043ce21c0000e0070003ca48082002266a77f1792312424fa6096d102f1754f2c8ba6cbd53789694980012c000c4a659affe79682ff182df137c0b08ea90c016a6f122a26f0445ea64a9a2f16a0c048014c92d532f496a6f0104cb41fe2f2460a628f8585312c1aa2f022c9d5a792c5302755bd2c0064c9d53789d5278d31ffcfd517f8da4ffcc7c55fcc03d00007c00026c00008888888de018782cf80000032f140f400208837800be0000136000004446f0c6237936fe006be0bbe01423c8bd2a14f024aecbc5ae8b597831ce205387e3e27e12584b6fc17cfc05819f829e53a4f01be47c0efa9fa39fd4fd03d487fb3e9e65eacdfe5e53d58f83e9ea59fee9ea0f117a00000093c70a600008027800010786067e0136000020f0f600a4581255a2d730641bca2cfea7849641bc04a6efc7c0fc24b20de0014e19d4c0dfb0f26f58f65f1853cde583c9bd6bdeeb01bca60ae22f4000000000048003b8000041e1ec026c00002916049568b5cc1906f2827849600a09e125906f000a70cea60de4fd87927ac7b2f8c175dfd3c9e583c93d6bdeeb279640300000049e1c26f00000380000009b0000000a4581255a2d732641bca23fea78490025367e3df7e125906f00293c6f3927e8a4f61e4deb1ecbe305cc7f4f37960f26f5af7bacde5a88bd00153c000000009b000002222222378065e187820f85117a000000a9e0000136000004446f0c6237830f00cf822f813a6e493794d4de00879c4380001c003cf600522f400000153c00001c00000888de14c46f061e07007b0eeee4924a9bc9249c78e72870000e0081eec00a45e8000002a780000e0000011111111bc1c0e0083ca2c1afa3f4005e67e2f4d1e58fbfa659a0904c93ff0e8f4c74a27a6f102f28a9e251564d4a6017af4c72fe65af6bf5ea7e4e31e7af2bf5df7e240b0c05bc24ffce2454d3e2cde2590bca2a780110b4c96a98a8e020c3e9925a9bcbd2fc005e47e2f24b5a7812088040922262cb7e4fe92799d3bb9d49fba7c9537848bd498f9ebc6fd779f93ff5d87e59739f8609ffad3dcb509d4d4d1f9ef3f2ceb5b96a4947f4c969f85ebf22f400000413c0001560000093c770baf4c0003841e07b04e2e52ca3ebbedbeef22c49778bc4fcbbafc41759faeabf01735f8b90fc167f025337e3dd7e12584b2fc178fc0015dc94dd4f964f8be14de588778870167f14ac80858af98f800169e44ae43f0216015c99278b005378b00259fca614e478b700000000011054f000001560000148bd29cb3a989e489124e94dfaa27b48b2bbc1ac7a58cb1a7df7ca04fa78496a4fd07952ebbf27d3cb0028278496b5e83c9e5ec9f5904b0fc176fc0021614325f0a654f967f16000005a7912c154f2042c05565854c5e6000000220a9e000ab0000049e1c247fc00000216721842600051e5a7a600d6015c5a6247fca600a6f12805cba7993cbe6e8f279049cc535661329bf3245e7324cb1e62178a3ecbe223fe5751fa3d69e987dfc047fcab98fde9e8f0022a64fd4f71fd6249888ab04aefc174fc00459ce14d4478b71130000028f2d3d1e0553d1e01ac0011674867311004490216015c9932fe24b0a5e4b1379d01558b1ce90ce64b02b9337967f5378b026f8165e6f0e9f06005a79bc240959f804ac9d339d08112600147a8fbfa600d6015c5a6247fc929852f2989bce80aac99dce742987329857166f104c01af8165e6f147cb6f86002d3cde120012b1dddc70e124fe1c00039f055f00015600000000000004e2f700070e18c38001c0e0021f03df000005580000000a7dfca788f16e01c0ee53d49e53d473f87009be9e4b3947ab8978b5978b59791eb2f53ccbcb3c738814c5f8f69f84967b20f3d90784aafc170fc0a703efe1c328e007100fbfd3d1e03053cde1f7f1c326a18b50179301ce25307e3d97e5a853c49648f60951f82ddf8148bd3800000000055800002220de083c0001400847c10000cbb7a3255fc41f09acfc1611d5218024c168b27800db18b5100040e25f80019232988be11ffe24b054215f17aa00180ad4b3f893e12a5f9603266d6bac7d60581ebaacb250930941264914443e744c02b509be9ea8fff4c0a9b5aeb1f5e94581ea415911c931aa4c0a8404f8af571e6b086cab92c491420f2af4b077c3d6bd334a37911f40ad48ff88bed8936feb01e8001be360c161e000202877d5e927f0057a6dfc127db56534fe0000002b501e800003801be360c8027d3f00005601477c323000057b2f049f022c3f06cb08f384fd6c5e9c2780f71e2db22f71e0c73b7a0b278001f47eec36580f011f13f473f82be0ef89facf13f65e10a9ff613c1a64f01c707590e32639eb0c380004f97e0007cdfbb0ac13079d78613564de49526f2a48c3561d86132b24c0cd6d527800000e360d4009f0fc000002b1bf455619d4c6f2bd878af65e01b2b283c47656a03d137841e14c38127800000001c000001560083c8401760014ee4e49cb93c924e3c73ab03db21fe00013ddf8007c9fbb00364f04c08001605f91e82000093c13727540469ae83c0e40801495f8009b0fc44f132c9e05df38f88b2230d601ff3d5e5fc6195a1f957df90249249132c4f3864b50faf96a48c3249501f9ca9359f9cabf2d4bdf8a5afc126bf2923fcc4607b2a3317e41bb3f0132c9e2a4cb53810d3e00002bfbf230c002af3f0000132a58fff000a46fc1302c0a606ecfc9e00c9927d50279211ea93d1ab55f9ff3d5e1fc7a04a88fc53e7e4c9fa0f24e727ab4a68fcaf464728fc84d39df93dc24c7e5227f988c13020000008200024f1dc174c00020f0382ac000012b1f8ba2c4293c92ad16b98315f5f95cdf8959df9565f84960029c33a98727c89fb0f391ceef094ddf9ca92a5f9c93f2f30652a7e24b7e51d7ea38fd425f8017bd07925bf21a57e300fc1e9f960dd5f94c15c45e8049e0000000001561f800020f0f606b00146df8002004f093a538675306eafc09eb98315f1f95c9f963d8795398c013d73060a4fd0792739028e45f93f3061253f28d3f2a613f27be60080c14c00005717e0155df800093c383747e00000ab000000287086a6400036fa310aacfc04c0149e1c03747e9ec3c0f1801328fff000a32fc004f41e1c4c1c5278040204c0000002aabf000002ac00000029c374c3444ca4e724fd149b49319264547cf9ffbe4b1ec3dcb3dfdd1ab5599f9551faa3bf2a1bf14f1fa614a6cff41ee3bbb8124dbf3987e720fc9260925f9461fa94a5fe83dc9ddf3002818125749e001de8c409eb18300291867530efd141183d48f683fabc09e0077811829a7f09400080ef8c96a4f008ca4f00ef0002bcaa4fc24b05008cb2e3c00ef046051c24f04ca001de004604c3bd1885517e000985063c0000ef00281e820400002a83f000088802303737e001ac005177e00020f0e0777739ce76bf47ca9efd519f9509f94edf81003737f0f0534fe021e5167e002739ce71c9cee632ee87a8df53e54e7ea8afcaf10028b0fce5df9c73f0814a1f8921f9455fa8a3f5087e04231c24f0ba6167bf90102111110460143c01f7c000000ab0000144df8000522c092ad16aaf2639c41ea279224b0014e18989e7d144fd29d8c9e53727e42780079449f802bb2783cb3a64e49e532e4f2555e4c7394dc9f801e980576005117e0000f77773b9dddcee4f777772ddfc967b93ebbf9cee77393edf90a9f9c6bf38c7fd7ca56fca4cfc91df9441fa83bf0cf07815be4774c593c64f91dc9649e472bcb1965278b557931ce504f001be14f863e26f81eacf03d5bbf8079650ec00a1efc0001e074c96b983800e5794380000726593c098297cb2c615132fb000a1cfc00001c9964f03a620190381c000074621c000992f82bb1c800f00050d7e004ca45e8000001c00003849e14c3830f0341fc026c0040001e1c51316e3849e14c38000000001c0e000156000050000f0ec9acfc7ff93c69df9d84a97e49e47ffd6936ffb0000d3f9161fab00854fc3b00dd6701ec24f4c12b982a02be9800021e8c43800130281c5bf0000a0cfc11800662fc24f1c26201a81c13000043d1887000130051ffe0004ca0afc00a0d3d3800f61278530e0000e410f0e00e000001c53f0000c13f000eeee4695f8d8bfec77cee773bb9ceae07892497781ce7771dcee738002929e603d3f093c2e983b8700000000e01c00000ab1c38040f000002960ce303957e40492492981633292304a247b1509cfa65b5e0cc4601ac496bd9025898042ce313c1357ccb0728fc81327e89af7996a1988c132780f59f8662304da2220724fc1258001599324b0a325803daef62a16cc193789be000b5e85ec812c50cc58163cc84f05f350722fc9e660c149fa17bcc002d6cc18156014664a65278bcc49824091823e02f9974730fce41f848980bde85ef3000b58913028dfa23e6001008000810037c0004cf872efce39f80460000002d60460018f822f80005049d3164f24e4b24f299700033ce2e1c0f527871afce31f81b2bf065efc175bf00ecfc033c0f529fe07a87615f03d473f83be18f86781eb2f007a9160495d0043ce504f092c00538626279f4513f4a47594070793cb52b2c4c4ac00a706fc9e0f2ce035849e982573048994de9800021e8ca1c0000001c5bf013003c0003abf046026a0d3d1bc012b093c2988de0000e410f0cbc01c000000714fc00200787b00a0253cc7b093c5d7a60ee1c00000003807000200222222ac00f642081e00000284eb00b7c3ffc1a653f3bac087ff892efc30ec87590e3262323f22bbfac300848fc00008fffec9e41e34a7e193d31386561ffe9ab31f1d69800e59f91fffd9585bec7defa4f87fff64f20f73007e8f27c5f0992fcec25ebf257bf2942fc9259fa4abf1747ab4897ee8fefc8e8fc3b126bc791e455e3d1e118df9159fab00211bf0001ddd803758984791ffe09e6affdf0d5bf47e92f1f84f064f51f9f947c68e2fc6bf89e488f5189f8d7f4557f1e88f4c09fa7f4fc1ffe3a99d47a34ddc20fff27a6e4ed627ed627ee3e3af7b6c1dc9e9b7a72afcdd9f970c5bb93c1ffe593cb9fc3e1aa7e404a07e24a3f0d1f5fa39bf168e0fd5ff91670ff8928c2fd5ffa2a3f4407e410e5f90c9f9089fa10bf4047e10c9261fc864930fe694fc93590790fff2c4f3864bac34887e5d6192f1e1d648fbdf9cb65d603007e1ffe77c93201c0fff2c6f93c7ff87587ff9759cadfabe1a97e58976fc4ae7e43ffc4937e1e3e3ace3cbac8f8fe3168defd7ff9164461a303f5ffe8a6fe30dc0fff2d80862fc840fc8124924b4ce51f89e4a3f86e0e47ff9dc0e4f267e0f86a1f947f001927dac4fd47b7e8e4fc51fd1b9f8d7f09fb63fc18d7f27ed671e4fac517df8d7f4527e87eff415ff041f7e4037e4f1fcbf3f87e3ea7e195ff27ef649ce4f6c4aff9ef3fd1afe57ff63f8d7f777751fb3fe7c95afd295f927df9249fa483f24925de22f3f223bf10e1fa183f20d3f4007e3f77e3e97e3e37e1edbf014ad7e0f01ebf23c7e73911c7014e073bbb8ec05be00922fc8f4fc0236bf00000004197e03600093c0ecbf0ead47ff80228bf15a9a7f00d81c9bf0ac0c8031f0048f7e1a77e2bd07abd27ab0c7ff84897e0000015e9a7f0e000830fc00006c0942b03224ba4f00000000ad413c6c1a803909e3b95ab8fff00056bd81db2b53927e6eafc862ee4e5ebbbd617f7e5be93caf49e0328f2fc2363f3a45d7a37fc188bafc88cfebd04377e42f7e4177e82cfcffdf8432036481ebf1d97e470fcbaf7bac5fdf960fd5670ce8fff0d221f913f4d3f9eb1ce37fc23e07e72db35e83d5af60ad0fe8a3ffc0e15916438015e93c00000000000364157e1258029c8bf13cd65c9e3865c1727f5e813eb019770389fa3ffc393ca3c3f08d6fce913ebd1bfe0c45c7e4457f5927e9a7f359ce3c81b04147e3fe7e4f1fb3f06d95649fbd927393c1b25020b8158063ffc000001111f8004137e360c80015ab93c1dc0cf80001b56a1071c3ffd32e0b1bfac34d607ff94777e11a9f9dacec759308b6fc886fc6d59d42e7e9a093f47e9fabf07ff900da6ee3ffd1f5ef7583fff49e1c071fffa69fc8fffacebe3c7ffc6361ffe74dbd1000ead49e001000ac03ffc000000000822fc01b098029cc3f3747e720fdcd67739c32eee0aabf2e1b5860fff1dddebdecf5b9273927eab0c3ffcc1f1d7ced6746ff9062333f22d3f2213f4417e874feb38fd34feeadb7fb86ff80ea16bf2820fcff5f8fd1f9f9bf1f3bf0db2ac7beff7b71dddc1b238f7e073bbbb8439cf5b801039f8760d8d3f89249af1e4517e7036207278dc000158d3f822222ad8f0000040d7e000360083c24f1156c780000dd68781ddddc21ce7adfb00069fceac00818fc3b00dd68c31e07aefaf5df5800f431f593c000dff63c0d813caf0601b21e27abd6dfe27e8fff037ff4ac63c9f1f6d84fda4fe0031e5594658fff18f2db7f863e3164f000000dff018fac9f1d6593c00dff000063c816fc2480d9758800763d327908f01ab00000dff00c0063c03ffc0dff000814fc0c7920806d3285607a000380000001025f8d83500715ef602c7ab52788ab63c18f801b521ee3bbbbb8276fc39ce704367e858fc810fcff1f8fc9f8f99f81700039a7f0d8e5df9b9bf38e7ee3bbbbb871dcee773bb8250fc39dcf5bb8d3f816fd5f203bf3fb7e3f17e3e57e00d9409e37001dcad5c9e56ae3ffcad4dbfc0001c200222222c78158d3f8001019f800000dab503c3b384fd73b2f4e13c07a1db645ee3c18e76f4165b13cb621901b2c0781c4fd1ffe279c9dac4fd3663c9f5ea1fec9e581e04ee4f73b0e49e72e1d9279249c78e7360e000039a7e7071afcdc9f9c63f77777173bbb977777707c3fedceeee4f777772ebfcbbbb724bbfb93e1ff9cee772efe076401e58fff47d9f2c7ff9d1e3b2e2dc9e6cf81f9acb7773b1b716e4f28f6dd8face3cb10edb278b6f1e478e7364f00ecb278029f167c61f07b4fddb65dfddb6ebfddb62076e98b7773b09676dc9bb876dabc5b6af2639c4039db61ffe0000ec939c93cb3674c975a6d7cbac98f4eb2c3ffc4c00fd8387ff927961d87ff870c39d9601d60707ff8e1876d9161e3e3ace3cbad1931ced8603b38b243ffc07654f924969941b22f5c0000000000380001db51d80736a4f36a3ffc38da9a7f0dad27f364561411e2dc00756a4f56a3ffc39c0000000000000703800d8292be4ef9cc260f4793c824957cc3f9ab37e6acdf9924808a30762fc756fc41d33f0001dc00072cfdd935a63ffdd926ac7ff8007c5f800c5f80760265853e4787bf93c234efe8f1d83f8c26278b0801d4d1e234c1d1e27a62dca23361c40f27597b59307ae8ebca639cca61df10e0fcdfdbe63135fe79e75efcea9f8074afc072afc08649b790c936f041e358a62a093cb896a8c103c48d620f1ac42620f040239205f2d351caf8b07bfa2f8118a0ff23ae7f1800d620f2d6b10781002492496009399390262caf8a3fe9d49f77ca3f9e7c663fca3ff3c98d4eb5f9d4bf2bfe28fe98748fc9e8f0b6cab92c0e51f93d3d147f06632febd2c1e4f5ac9e583c83e0fce80c1f947f1afe0affbbbb82f802df00000e89f804004444455805d80000127841e1c298032f030f00021d841e281e88560dfa2abd27ab0cea637800015ec3eb2cbc00e85f8003605403937e00015e83c9d9580050c5e63dfce59d5379d2a317d58b3afe0ac03a07e03927e0432ede02b041e3597a015c9925d6a5b1f58103c4562c1e74a6b0f30f7f24e916057264f1707c144fe015ae3c9e36ad439f7e4f0dab92c0e45f93d744318c3f0af4b0793cacb07e8036047ace992ba9a9182a7fc15814789a4cea87ff83177e40102e53159627a4f16429d6a9b1f5a65160788ac983ce975e531ce6eef59d537d7aa98e70137d7a4593ca4cef8271fc09be15837fc071f06cbb9642730fce41fae89aa3f0c3167e62afc15e960f72b2c1fa00d9cb9ce632e2af80038f7e00628fc1ef7eed580001c0979dab1493f81ceeee00000020f836a00808455a1e0001b39021e0000015a8207acf1bcbc038000000070000b7c00003dfc3e1c23f03537e0c4df8000006d407bb253fc803cb08f1cfe07ecb8b727b62ddc76736e2dc9e51edbe3c5b6e65e3b2c87ff6cf6c9e2dbc791e39cd8eece413cadf63e0f2c9e06a4fc1893f03dcfc0283f005efdd965dfc3b1594d5fb0021e728000760784028081fb172996e4f576593d62e58b93ca6aefd800000879c4000770000703d47ff81e752b010f000f2da800c0888124924b4cabf873e26f82c23aa430038b003441258012cfe1cf89bea032668519d005d9d5ac048126824151921017246802f655a2be9ab5e9828de447d0048ff86be24fa80f40004230017c000013e000016b02300000cbc0e7c137c5098b9164920495d00033ce216a04f000f039bf02bb09e0df03d473f82be10f86781eb2f127c0f143b22c891024aef600043ce216a09e0003f60f2eb04f81ea3ffc0f11f52b010f35af605be07ab6262c9e0183a60087a3287000038000727e00265ebc99758130a6f11854000996522f4127800000e000070000008de4ac2988de443c0cbc08003c0f61445e89bc24f0a61c093c00000000e000001558003c3d9003c00a03a64e49e532e00879c40f521fe00007000f0383f0501d32724f29970043ce50e0f0980576001e1827e0052c19c60812484242124929802c6652c8d4131562d6b1098d624b098042ce311f04d5f30947f0135ac334627acc3a4cead7984eb19a7a23026545582c305602f54056016acc9925d6a5a3ac09310562997a98d65e91650cc5856b1e60af8dab92d990c2b2d3cc01bdac7bf912529e959699001b19924d5c5e65260902475911f04d5f30920420564f6b4f481513d05082b244d4263cc0011f06c145590f00006c97c2df2b50001b00000000aca08002b08c015f06c014442000010114656a00000360ac99611e98b927259db1d5e2db578b6d5e4c739b0702fbb1639fc00f6bf00173f07765d3dd964f7623e49e583c2be0efbb2d9eecb978760992d73098021e8ca1c0002ec9964f0262bb118540996aac04ca5608c000261a0007475e8278004cb560265a93793aa0232d741e072004f002ec004f41e4ec996baac0002a4ca966f4eb163dfc00000e8d58007000132c1e00108009bb0460010d04c002b2870000400000022ac09e8aad3d87a89ecbeb002650788ec0131c52780204130000000380000055604c1078005d80002000182e892c00040030a321802ec8614de3890000181632420b9203005ec90060a4fd11c800280064c0027c04ef00df003800af8003db8000a7c01ac000080c00040e4002f8000823e460000067c29f0d60039f049f00001423c12540873f8e180019e710037c1ea39fc000dafc0703d69e07a91f27821f4be03d7b18f883e19e07acbc01e1407fff60892810fff1c3ec000879ca01c000ec49e0ef81eaad353ea56021e001e5b5001af0d313c34a6fd513c92ba0000879ca0e4f001ea727800001ea27800f2f64f0003c0d8fc00a0d794cb278625a60ca6f2ca6f02d78e1800021e7100077000003cbd81f001e4e5975e003c0d6fc00a0d3d029811bc24f0a6237800039043c32f0070000003800400f0f60004063849e2f69826f00a60000000700e000000856003d9003c00a012d30008b0e32619f21fac30d7c00024f9dd62c35e0f63f76492530401af2cde192d433796a48c352c0076acb07ac9f20035e5a62781526fd513c19311663d53196bb1930ef92fd64027e83ca9c9fd9603a99d24b4c09f5966bd0793c0003d6fdd9d24a6017a25442b16a2002c2a18714cbd4c59bc00cbad4b47581262acb00013e19d53783834cbd4c49e00c580ac358cd616c1a9699572589585419699564b00c1c5300002be012f8000215802ec001278709bc8980000001078a0d3dac1bf5530237ab24fd2898de000057c2bd87d65978025f001b02a035f00002bd0793b0000eace0194000010f800d8305100443c0000000000eace01940000038075608c015f001b0600a22008c015814765d3c3877649e584780c0f4db1605c76700c5e2db22c3978ecb6785e4c73b61804f808073f81ea7eec9248726593c13100d40e09800021e8ca1c04c912580556004ca5600260ce316f0668c7af8698c35f9606623255fc17d3f02606646a01764306b4cbed30d4113002167196f826af98a3e026bd8668c993f430c7e616fc275e89af79a6a1988c93ff05f2fc1326608b790601ebfa4612fc896004b3f82f87e020661467300aed985378e24102066058c85be0be626f90602f798149fa1843f3077e358293f447cc0132fe0bddf800000a7c00137c000001833f002002f67e001204c00bd8130a73e64c0047c04ef025f0038022f80038000060afc0007b0967e0002f57e05129e6498aeb7e624c048123077c017cc3df113017bcc0ba3047e4c9bc17e3f16bd0bde60091ff05e8fc80200020720067c000441f02300000a3e0c0df86b000019780bcdf800a11e6de9b9479cdbce5d32ee000679cae0097c07a60e7f0034bf033c7701ea5e4fe9e03d49e30f81ebd9a7c79f0cf03d65e00f021d9b7a6e44ab36f3974d5ddfb0000879ca0070003b12788be07aab4e6fa9580879ad7b0178bf03cb6a70384f24ae8021e72827800007a89e000f0343f0005ec309d64dfa289fa223280e49e007ad7bdd64f07809d6532fb47a6e2ddca6f2c4dee5cb3b974cbb800021e71020fb80700000797b03e003c9ca8b07ff8019df821e003d41a7a04100001c0000e0000011bc24f0a64ac887819781000781ec5094f31c24f0a60bb000e00000003800000220ab00f6400f000011cb9ce5d32ee00879ca1c1e130500e000667e087800f529808b110113353bf9246227a41fd3096d1118a4e59175597ab589694980004b003129966bff9e4b7e300719f82c23aa43005ad624546b0445ea64a9b18b506000a6125aa65e92d6b0104cb41fe49180907f1614c4b06ac60459255c9609d5ac96d20064c9d5ac4ead634c7ff3f4b7e302bfe1cc7f980f40001f0004400004444445580026ffc000000547e281e80041106f0017c000110000011111115661e00009abf028479164920495dc78b5d16b8f0639ca00be003d2fc00777b4f77a4f047c15f77a39fdde81ea43fd9e76a97e5e020afdda917a00000070000bb093c298bb221e04be000ab000000717e2917a00000082780015638530000083c0e4009e0000010793b02aca60ae22f40000000000003800020f21004ec0000080c0000003800093c386b00000005d800000021e37249bcc64de4924ad687a5e21c00038007a1fbb00289f04c08000aa9f91e828b7e00000484fc905f80483f800080fc133793aa0234d741e07135d0781c0e262be015dbf0ad5f83b792230caa5ff3ca99fc618a59f8a29fdbc0869dbcaf4698935f8901fdbc41afc2067e0e33f0657f9918098101f95f26f24a937952461a9264c8ff370c9a8831fe6e180417e0027c72a074cde040ad1f80000550fc8c3000512fc00000023f7e47cfc00907f00082f9704082fdc01932a4de549bdbcf2423d5e7a356953bfe7952bf8c4a55f8a21f937bf1343f0981f932637fa0f726eeeead12d3f2bd192498fc47afc859f826416ff41ee4eee54398fc191fe6460981e91f0036f80000506fc0001378ee0ba600012070011d3f2397e0000083c0d3bf0a032e06f2496977ae60c83788a51f8a09fdbd730600a24b7e2387f6f660c9bc175f800a70cea606fd87937a9d78c421c0b6bf706f2985380f4001f0000000000502fc00010787b0011bbf2367e000050320e15f06fd29c33a981bda5deb98320de58f61e54e633796949bf1403f26d7eb983504acfc37e83c939cde05d24a7e2357e42afd983502e3f0bd3f37be60080c1ca6000075f004fefc00070e13780000011a3f00000050e10d4c808c84ca37a3104fcfc0000119bf026537800e1c9ea86f4f61e078c000541f81c38040204c00000013ebf0000001193f00000014e1ba65c1bf4a263871bf4526d24c6499422f9bc963d879bcb4dfcde8d5be7c4f8fc9b1f899df84befd35037e83c939cde05d2497e2317e428fc4932816df857df9bdf300a060495d87800778027a7eaf58c1801402326fd141183d48f697fabc01163f01de0011e83c38428001000ef011887807780002797eaf246a000008adf80ef8c008e1c13100c8994de004604c3bd1882787e0009a80022a7e0003bd300503d040800002777e0001110046007efc0002297e00004dff87777249249bd6fd5f13b3f26b7e2667e25e7e04000fdf8008a1f843d4dffc3c009ce739c78c926f731ab9bd0f523ee7c4eafc9a9f95e2004949f9243f113bf2117e0804d5f82d3f04231c385d30b4dfc80810888882300a1e002747e00000002267e0000000a0d30249692aaf2639ca09a5f83c130014e184c98df937e8537e8857940f9f89a5f8088df9113f03c26bd80003b81e1d3739c8e49557931ce50442fc1e135ec003e7e0000000f7777777777777777777772c9fce735bfce773b9ce2517e4a0fc91df8881f90fbf2107e41efc414fc40afc20afc18df82cbf19e0f02d7c8ee6de9b94df6f137b9b79c8e222249557931ce207c7001be16f86be26f81eacf03d593f800021e7e43afc0f09af60000f03a64ae60e00395e21c000038702614de99630900438fc04d7b0000070e074c40322653781c000074650e00010f80086df8e4007804d7b00265069e90400000700001111bc2988de0c3c0d2ff000434fc00017629b7971c3848703800000001c0e00000865f800000284193d29c309905bf24489274a6fd29bf4000043ce20ee00077000041cfc001ebf20e7e02c3f0782039739ca65c010f3943800007afc01827e0000f77777777771a77ee37fb72beeeeeeeeeeeee7738e311fce773b9739ddceeee739ce61e5c7f83c0b1f23b8dbc9b94df6f13781f1b78e532eee00000879ca000ee0784c1400f8e0047c25f00aefc0878001e380e1d3049cc81226537a6000021e8c4380013028070000567e08c0070e384c4032265379504c000043d18870000000e004ca41fd30050e33f20fe398fc34afc01d92492a6f03c8000dff84d5f881057e1d8002a60ce30b7800657f984609862c3aafc5af132c460130332350132ceb21803a8fc96e986a0898042ce319f04d5f34d7517c13af44d6bcd3500647f98460743c2fc1327ea6a3e69a9988c1369332adfa4ad60c02ebf001745b306000206614673004159026df824240cc0b19067c05f31d256b06a02e3f15e84ac002ebef8009e7e4028cd33994caeb7e624c12048c15f017cc756b1226500b6fc57a12b000baf3e244c804bbfcc0100800084600af80801111115600002d3f001177c0eebf0118000002824e6de9b92736f394d5c00038e1c05f077c21f0b7c31f018df82cbf00678703d69e07abdf27861fcbe03a6fc0f51cfe07af633c0f597803d41a7a00000076c260029c3130000aca0f03b602ef8000013df84103d66de9b80003d6043c0000001db09a80049e28f8dbead47ff80000d882600002b287000088ab4d4002b0a80051f0100ac000e1c131000000000aca1c00000127c0415a600a0d3d000000380004455853156443c0e000117c0000098fc520c9e94e18989e489124e94dfaa27e80000879ca0e4f0001ea72780001ea278000f2f64f003c0b0fc14005ef91dc4a65b94de5893c0f896394d5e5ee00000879c4001dc00001f01e5ec2f80e07070e1c02bbf010f0003c701c24f4c12732048994de98000087a32870000000e0260078000567e08c04d48f8107f6ddf1efe356fd1fa20fe0c9bf1efe018913d7cfe740a3e31effa282fdf3f89a3f8da220fd31007e8fd0d47e107f0479d4cea3d1a657c0ee41fc7bfaef6a107f26f24a937eac675df1aef6a0ee0e107f1df0d37c354fcb0679f8324ff30c582cafc1587e0657e082ff322c90622f32280fe53f899bf11e7e421efc1fefc219cc0987f21925987f107f399f0dc92a18c7e59bc325a866f2d4325bbc324832df9ca961be0027c83f86a20fe54e41f7df1620fe0c8bf1efea19bca966f0220fe0abbf0c4ddf1a97796b191618462c7bf8627efdf7f8993f8c37041fca821cfc1fcfc81024924b4c84f97041fcee1eb5f3c7ca3f833afc1907e54eef9f6eb98c53f0019526f2ba6f0323f0407f9961fe294ff483cddfa61feef751147fcc89f3f61fe262fc475f8886bf2bfe1fafc371fe869bf20c67e1e6192ff7b715ff777751147fcc95ff0bd7fac3fcef7f2bfeeeee30efc619f8c03f1757e2e8fc5cdf8b43f1647e2b2fc559f8a63f0a4bf353fc28cfc284fc4f5f84a9f88cbf222cfc431f83e9f86dbf0693f062bf05fbf05cbf279fcc4ff1dbbbb8b9bf07b8c13f71807e773cfe77ec7bf8b2010f85bf07c26ff5fef312ca19f60c4fcef16b987bf91457e3b279fc13c7e1297e203e5f800760015f325907fcfef9ecef966fcc29bcb10ef10019f00eeee5c17f7e1727e1637ea2aafc3b12492ef04edf84a1f8800f87e1d802917a09f00ef329cb3a41fcbdbfafdb9644892bbd830bf14dfa537b45ae60d41dfa5779604e9f849df880f77e0000ee0007042fcfd45c5ff60c0fc4bbc01397e1267e203d9ff6000ae720fe83fd8aa3f120fe4ef53b0e20fe70ce1da86be41ffbcc06a20fe9a8551f864c8663577c6577a6004e1f8495f9407abf03b4c000ae1c41fd31d907fccde18537a651df18801c1dddc67caefa8b83fec17df82c4fc2a6fc977a8a23f3b0977826efc248fc407a3f000fd802b972e3dfdf33bb3995c83f9da9cb9747be62883f924921627e542a6ff3ec179f8a6fcca6fcc92aefccaef1efe51437e763bf32bbd1e04d9f848df880f37e000003bbb00281e9dc0012f80000000489f800ee7e000026f1dc1720fe0e0480003d81c288e9cb751c7cdc0005d7e6f5d16b983020de210b7e0ed7e1258001471bf483f87706fd37fe4dea3bbc421c0de483f82b88bd10787b01dc000011f0000000000003b1f8000140f4b9751c7cc1c005c7e4a38dfa41fc3b837b4bbd73060a0242fc230fc37e9bff2a72ef37968853f075bf0d97eb98305037ef649ce6f01019c000483f8000000481f800ea7e000038709bc00000014e20fe9e97cdd7441fc7cc6907f037e933a498c930106f2d1097e43a5fa3d4345f841fd3000570e37ea8ee0dfa6ffc9bd47779be3146f3a60e53806378e0000008083f8000000001d0fc000000a7387a5cba8e3e634a107f016df8e1c6fd51dc1bda5de7320c0a023efc22efc37e9bff3795ebf9779bcb4421f839df86c3f50d07f9830df860a06fdec939cde050327003bc125751a9bff00003bc0072bfc795e0c0002bd7f3bf483f871de5ec00077c7da8efda3ff8f77abc1483f87796f5fd18b700380000000106ffc003bc0018f0723f092d400073bce01947000000000008083f8020038df98f0ef2426000a4c799c00ee00020000000e27e000004444444ef00000140f4e00104410000000385f8000044444446f30f018f80077773bb9cee77249254de878455f883bf0703f0d77e0cf7e0c27e004001cdff81dddce73b9dceee73b9dc1c92e5c957378dff8169f81fbf29fc3e0df7e1acfc19cfc182fc0009e371c385c83f853d7f0e00000381c01111113bc000237fe000de7e0000000522c9c01d824ae81eba2d71e0c0738f641aafc91258000a70ce907f0c325f97380ec9bf429bf4463c56f8355f9dddce00ece739703c924938f01ce57000000eeeeeeee739ddce77eddddddddddddddc18df81f3f0597ee5aff9ce5fff9cbbb3b9dccff8a41fd1f27cb20fe723c5b801c01d94de589bdc96728f2e07963caef2cb8f16b8f23c073881f1c00ef8a3e002cf8e3eed4cffbb56bfeed5d316e4e01de64b51c7cc2bc5ae64c0738873b5107f20005739ce401d966f4c29bcb292dde9940e1c41fc3860e0ed40e41fc0ec7bf80ca6f2ca6f083f8e19350c5abbe32bbcb5464c07395d9cb52441fc001d90f8148bd380000000000e00000222222237907809bff0347fc0523c5b8e1c241fc38e0000000000000007038000014b13d1efe8fd261cf8810f7f8ca3c074a3c13340460734c5be698e944f731118871293acbdac9974a6017af0d7c664621002000caff32189240b33891647be6625aa304a246b150442d325aa62a380b2618f801efe0462c3dfe3001ac496b58a8102104490111317a4a3f8ebc35f12389cd49e0cc24a9e7c66657fc21df8592ae4b6628fe9e928fe19d7a59cd6bccb500323fcd3d1249251ff31efe2f312ca19bbc5ae61efe75f0473f1010afc00000f4fc00e8fc037bf00d4fc0313f009cfc016bf76a79fc07615f325a79adf2c9f985379621de50003a3f03b2c1e07a7ea45e94e59d4c4f24489274a6fd513da2d7306b1e9632c71f046bf28278496a4fd0795393fb2c00a04fac24b5af41e4f00030bf76001af983e4c671f0463f10108fc0003cbf00303f760050000d79da6777729f35f41f4df24925de65f79f10106fc0e0001e1f801b9f8017df800b1f8076ae5cba6f993cbe6e8f279049cc52fa6a63f984ca6fcc98d5df195de9908a3137d87ca0209f80003b80001ddfbb2b5a60dcfc83f9dd69955907f0002f3f0015bf00ec8b2387cc220080049600bafc00159933892c27792c028ac58248e1f312c140ecc58117c14ef234f802f98e92b583500b8fc2bd095800acd339ae81c84980051e03ab589080a60015c591c92984ef2980515935331efe733abaf0f98a615c5e62098031f053bc8abe002f98e926b0865005b7e15e84ac005123dff31c385c93f83b800041f00020222222ac0287800000000002931e6000e1c2f183b8000e070014f8000101111115600000b4fc0001411e2dfb5a7870eed49eed5c73f83bbb24e4b39479703d71e2d71e2d71e47acbc7659e39c470e08f83be1af88be05df0597e026bf002a7eec99ff54c5e63849e174c1dc0000000007000002ac70907f00000002917a700000000001c0000ab1c241fc3800007b0382019c103907f000000000700001c386b0000000a253cce0baf4c000000000070000070e1ac00000f6070a3a6e00ec92b193050e00000f09af60f0a0253cc70e1720ee0e1c29872000043c38038000000e1c38483f80000a00012188262cd7f87bf18147c2612ea30d40035a65d60ca58826048c09324ab94c13ab59209084cd62756b151a63fc3df8c0a3e980f40004230027c000100000044444558700028f8a13b79c1a64920495d00033ce2002f80047c0703d69e07a93c21f097c0f51cfe07af60f521fecf01eac7e5e127c0f142b069e80000000001db09a803822222220795a9a7f02df000d81a7a700000000001c0400088888ab0e026ffc097c00281a7a00000aca09e00001e000ac0029c3130000aca0f03b6403c57bd8409ab2997117a000000000aca001c00001f597b2003c001582802600000aca1c0001000100088ab4d4002b0900001d37249bca6a6f0043d2f10e00007000f38101d37249bca6a6f0043ce50e000070784d7b0785026056fce316f19c609862c0664b009804b988c8996b6601ad32eb4c35044c0ccf3c2ce315f04d5f30b7c135ac338c0ea4f8275e89ad79a6a19a301353377856f220155e96b2cb58300010330a3398020820ac822819bbc058c833e0be61101080aaf444b58350af425600a332532badf98840902460af80be62d698012b007495ad32d69942bd0958280049cdbd3724e6de729ab90440067a5e21c037c23e003c87cb2f01c0f5a781ea4f097c0f562fe07a8e7f0a7c31f03d7b00f140f59b7a6e0005610f18f00000076c26a00088888ab03c00006c130423000ac43826a00ac01200a80110400ac00129e67003b8001de000000380400044444558000002834c856493a2a8ff0c4c000000056013c0001f5959bf90010001007d65ecac1401356532deffd698b700001ec0564bc0000006ce1259002b2f640205601e00036aca0d3d00222ac298ab0000208787b00700000055800400f0f601404a798e1278530b1ff00512f0010f000a5e01c0000010ac007b200780000294c5c7cf0446496e7c64c0109021232e25448d62a2460b2d615122262cea779e74475e96bcf232c95d31839e057c05eafcf05e29928fe11ad7cf0947f08d30bc4024801002c00179e4c92c5158b01464b00aac44b0a49f3c5e92b58350af42560047780cf83b804404ac00bcf8ca65717cf293d24d614ca0af42560090246023e02fcf0088012b000508f178b927259c8bd5fb2e9eeccf52799eecb27888888bb00002978044102033c1d825e0f52c19c60929802c06623016332923004a245b104b1300859c60be09ad3f3095ff1356c33460e92bfe09b7a26ade69a8662304c44410802d5b060005664c92c28c96014d8b0a1b104b143316058f3027c2d3f309023600e92ad83506f423600a332532b8bcc49824091813e05a7e612011b00755b12265037a11b00201000108c00df00004000000111111360000001423d316e29e4b394cb80019e7290022008820217603d49e10844444444445d803c4c467d4fabc204924924481249004cb896519448d6245454f101213167533e097d5fa4a3f8275e89851fcb2575328fe57a314f907c135a7b8121089947f0bc098888124008902c002b9324b095e4b0a2b16005562258572637c5813de3a4ad60d42bd09580143e1efe0d3dc090256002e4a62e2dc4982408af1d5ac4899415e84ac0215f14fa6069ee0480a1000eaf70022222220000df021f000ab00000000000010200050578111111560000011f09180001560000001409648f4c5b8a792cea3abc5aabc5aabc98e7293c4ec07949e1088444444444444400880220bb00f1c01d304b51efe00e0003a328bb0803c00088022000137608c26 stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1:=rdLv WT 1024 244 [] 0x68c77af5a0bd0fba2a2f953c7e223597879d14f011ee1fc3563fda60f2de1fc8ee3fc6be3dfe963fda452f61fc62e3fb3b63fd3ae3f73a63fda6ff2fc81e3dc67c7f1072c978c8095e20df0bf01d17e0df016d2be1de68637e97682fc0279657877011fa1de3a02a3f83787e80a875cef0ee1fc306025f9a17f192549ee17c83f82fc973527787e0df1bb417b617a92f43ea07f0efaaa4fc0fc5ef525f07e237a92f8791fdd0bf8c8ef8088be806f83fd48893f891de1fdca37ee2e225dc54c5d8b2c44bb0fc1ee296225ec3f8b4d4227f07e0fb512f889fc1f83f478c449fa2673cb783f8f78ff3c8ff685fc647bc0445f81525b82fe2444bf2bd1c9f1218bf15f892ecd0bf8c889f807785fc48a97e00ef15a927c1dfea37ec262a5f843bcc225b8551ecb70f61f641682fc2ae265b87b151fa1ef0a2aa3f83b87e8aa8bccf70f61fc4ee2a5f9a1df011fe111ef15592de1fc676b25f983c5f87f119ac97ef431f644d32f9a1bda917f89217d596129e30e2fc74c7bc0c5d9838f3603517c9b63f2638fc36b1bead637c223ee2f62a5f89e7e5b82fc9a27e3233e023fd522ff1242be2f702bc1df0392fc6be2fc3df1605dd11c7f107785f9964bf788ef0fbc9417e816796e1ee03f43dc260a3f83b87ec15827b87b0fe5d817e687f8447be04565ee6ec77cdba8be46f1f906c5f343dffa025f954c7bcd98bf088fb8a8fbfec0bf2058df5c71be111f71c3152fd35e3dd5dc7f343be0222fcb23be02c659fcec5fcd5a8be4231f8c90e5e1e47f685f8c8ef011fb523f8445fc48f7151fab23f9846f8bd8f7858b70fcf23fb42fc6477808fe711ee41bf2f82f9274b70be6a3faa47f088bf891f62152f83bac8fe611be2f622ec3b808e1410a7
theorem stop_l_8_1:LV stop_T 8 stop_d_8_1:=mkL stop_x_7 stop_d_8_1 256 4096 24025 2225 0x4fb5e989a4f0613d278de5493f543131bc936c9ff3a0849e3f37898f61e54cbcde8d461c1fa7068fdc0dfeb54bf35e4c0dfa4e9e6f05e8cead83f272bf3d57e09837e66bd079bc9f66faf308c0834f44de12785309bc093c530000001276fc0419bf000000558020f0f600002b5e99540fe9a9f93c6bcac7f24f032e2fcc9d3f8d63f93c1e990ff204a74f0bd1a64f5af7e4e47e7a8fc05e0fcb81f873df85abf11813111640012e0fc0bc9e54b078004de1226a591849e2200224d4f02f2c8c009c6fc0039cfc0000132daf4caa7dfa93c6bc010f49cbf11064fc00003d7b000f38015af4caa79fd64f1af24d719325bdfa4e1fab1062ffb09806d583c00eec2b04c08b6cb73f1aff26efe3d04f2da99d24b4c13cb696f3f4c735f9d24a60b0e000013c2602431a09f92f80b83e70406bc9e00c99526fd513f4000063ff9f26cfe3d04f09ff9af264fd0795323bf27804ffc2f46409e09d7a0f2793ec9f5950101f8731fe62304c0c8a687e515bf06f2a533afd27a7a1f869ea81bc647fcc53fd20f303798f61e54cbcc66f5186f7ebbfe0b5fb80bfd20f3037ea9a79bd7647f9dbfebbff56b9f937df9e93f020df99af41e6f5cfb37d79aec8ff0123f2bbfc028ff300a117e007af3a993c026bfcf3dcc606532c0729b92c007c0cdfa5a8492490cc000070c88a90c016b446fca697e04860059bc018ebc24f0a613f8fe7edf8a9d7e00a0d7e00000004163f0000005580000005003af141efc0a107e0c5c63980c92d3064969809bc2a01f0cb5cc32e6196b2a000185b4de1c248019ef7e5493f032cd7ff3cb28ff8c4abf870e1c2d4000000441925a608230054191966bfe32c0bc4640cc4309166817e19b9e1792afe34f012659c09f866e7a300a8b843e05103f2839f88b205e1cb6bf1dff268fc5e183cebca65493cb02afe19bcb21a966f0d4b0be32d488100abf8029e2d6bf26f3f20496ebf2394fc924b4fba7d654d6583e9ea5957f29e20000033197cf02109c1c10cf804865434f12afe0200304208124924a60580312a43001f0a8d61008204163312eb46071ac4991e9bf0ccb35ffcf2ca3fe30054400000198ce60810801218150d601f0b06718212982c6652460943861afcb27b3f0cc464abf870358b01aa71f814c00009337e020a9f80000ab005b6fc00024f13ccfc26f51af4c00000005069e8dea667e0613d51bd3e6fc93f543131bc936e27f3a084993f37898f61e54cbcde8d461b9fa0a5fb7fbf03a981bf41e54e69e6f05e8cead63f26e3f3d07e045b4fca637e699af41e6f27d9bebcc230005f4eae9f8ba5d7e1416fc0096c7e05e2a7800004db7e001c87e04c16aa7932c1e001509bc318540132a5927d793c93062c8a657e04f84fd0404f8db2d6fc6bfc98bf8f5cd788009e5b533a494c104d97e3cf7e02796d2d97e98e3bf3a494c164f132c9e05af2829f860035ffcf9307f1862afe8227e409249248dd9f9359f9024105f91c67e492404cb13c9bc325a866f2d491864a9269e49524d654b0013e0013c65a9ff3e4bdfc573fd0013cb6987f3a4c3f97cf0013c16c3fcc715f9d24e60b06bc0486340bf3808d7964c003039f181219ccb2afe5373e4b08cdb7ca7582fc9614c031865324cca60be70c4f05153f06f14cff312ff483cd2d2fca67f06f186d7e81fe085fb7f3fd6a87e4cd2fc3cc37ea67f3b3fd03fead5bf26abf3ce7e041bf3d4cfe0237e503f804dfe64f1bcae94f93f0d3d51bc89fb0f51be3d97c6379d51bf69e6f5d07a9bf3af7bacdf9a80700c9093c299fc8fa5a1f9e78dcc315f281fdefacf9ad3e55fbf660032654698ffe793c6d4ce70f9b44de293c07a9827c1f812780504bf0000259df801040fc00000156083c3d800000a000d334de00195093cde7c6d577a599f9e786a6c18fd98649563e9be11693f0705fb313aa4d66809e02350e7a3d3bbc9ed01193ce7c62002d7c8bc27808f1e48c701f813c27a55fc9e00c9927d5013f493cc9faa45e4f56cb2bfe7c963f17e813c136f41e4f27d93db2a16bbf0dfbfccaf0bd304f013ff26c8efc9e04ffc0bc132789ff90ffa7919f24f1cfe2e08fd536fe98df93dd4f7a297e1cff410fc9cff9887e4f753ce7fd7ff0e7f4bcbf9647e92b7f156fce7f96a9fa823f4d47e79afc9eea7b9b8bf0e7f32e7e5defcb59f9013f1be7e162fc155f80f1f8113f39fe0013c73f8b96687e1e627e89ff8e4f039c07a39c04f39c2ffcf20f327e9cff389e32c6ff9f254fe2a9fe8139c0867c97ce7d07c4f0b55f86f5f91cfcd32a41e49e53164f553cb09ffa3c8b27ad3cde54b37d3e8a1f93a077e4593c2f53196b4f032c4fcc94bf178eff2789ffa9e593c29e58e7f1111111153c4ffd32d4bf269bf1aca9ac8092d47e46f1f924969914f13ff2c27e9126d02fcbcf5e59cc1316e60c7fa7727931f3c9e3bfc5e9617f250fc27e8d4eff326687e197993f44ffca64f29927fec16ff79e4fff0bff3c4f24a3f911f29b1f27969969bf1bb7e4ffc024ff305f4caa69f92794cd033f0043d24efc440fbf00000f5ec003ce0050298393c019324faa04f2423d527a356cb03fe7c933f8f409a99f8ccefc993f41e49ce4f569829f95e8c813c13ec9e97c2d27e7cc460844c02167189e09abe64104c9e1dfcd350cc46042782758662304db583ddd6417c7ff93c76a997f593dcec23ffcd02bf2792409c792befd24afd5881e7e01d806eb0009e3ffc31989fa0f33e393c334e0e0bfcc0649f6b013c73c41e64fdace3c9f58caf3fe7c923f8a97e409fa451fcd4afc9999f87993f7b24e727b6257fd825fef3caffebffe784fd4c58664d4019d673ce66b8c227e628fe985b6537ccb04f00d63e6993c08e7924a3fe60003fabf374bf0283df8b5e062f9e8c32afe9921f2c9cfa6537cb0184755de49a01f865acad2f3f0049e000daef1238a8d62a14befc04f893031683fd1926487cb226537cb0d354bbf2507bf13e6879f8cfc3f279252bafd20afc25de49f0d8fcfe4fdba1f81ce08ad3bf2982fc91673f0c2bf09ac014a83df9c93c0950f3f2a9f87e49e75e5324f0c54c30a6f064abbf32bbc312b8fd208fcb1e658c8870d6fcfe2fdb9df96a47f993323f0c0b4fccb4f2021ad33f2980fc912d6188b35f8611f825ac3001278280f40000413c0001560000093c0ebc0f80017c067c0b7c117c280000f40001100440048807c302a61804f83be18f893e2b5e9954b3f5278d792563264adbf481bf293e1a9f9fc1fb733f098022b4afd52fdfd6130b31f860df80081000000413c0001560000093c9fc7e07c00037c087c0d7c137c1000400002080220084fdbf1c30002421f12626f900800000209e0000ab0000049e3b82e980006067e10781ec81dcb6f92a1d7e680df93c924bbc95a7e9027e52783d487f924d3c0115a47e52f9f924d6165bf0c0bf00291640000049e1078a9e14c000024f1111153c000001360000000081000000413c0001560000093c77077000083c11f02df053a6577c93ca66809f8021e9017e21fbdf800007af6001e1827e0020400000104f0000558000024f1dc174c00020f0381ec877293e4a871f9a017e4f2492ef2565fa401f887ee7e1d805560f000d3bf00ec081000000413c0001560000024f1dc1dc0003d81c083c5060022c4bc7e47bf8258693bc967f5272c9d74e58064cd4efe35fc91b491e4c53ebf1efe5323f0000030b137e93a97aa43005a8a7c32daf01966bff9e4f7e3032f8a7c7e125aa65eebc59bc001b96754de0316d778b510004bb7e21a799f8a65e92d4de0a7c32c980c907f923024c53dbf2c0189600d57781164b3f9572583957d2c0193535bf1a63ff9e4c7e36a683eb3e3cfe61168b57783504f092c1413c24b0020000013c280f50fa9afbbc177cfbe5ad2e3f27be800000000000000001000de012b2961fa9bc07a293c892412b0fc8fc7e017e97fa00aaf41653f05f1f8870e180259fc3870ea006684ef3a00ab3aa577e43794c167c1f88bd0093c0000000003f43f000041e1ec02ac000029ce29954f33f24f220244de549bca9278f3e615f920cc79a98c35cccabbfe7c7dbf8a57e30d2fd83fbf3bf6e47e5a8df93313f0cd3f3534f0d732c1fd7c1f87cf60ffadff9e1ad1bf25b3f3c67e06bcd4d61a8592fc2f6fc8e7960fe0117e400803315018496a0c92d42213787a98217f9e19f3be0d83f94fa0f8c3e400200cc5406495206496a13e4fc20de089fd5fe48c1923c98cbf98698013c24e953d0fc33a9837813d730641bcb1ec3c9e59798c013d73060a4fd07952ebbf34f20504f2b583506f2bd0793cbd93d580148b2e06f24ab45ae60c8378a1a1f9f99f8490025a27e4b57e1259040051c381bf65e75fc546f21f2c61e4dea5dfacde594f1b924deef466f12f08e1e01f95f804bc05685f94b47f8f118590fc2f0fdde015f1917ae06f0188bd20f3037ea19df9f91f843201ef2d03f259bf2c3306f3a49cc2cef379c33b181bf475fc45e378af962fd53f186fda3f8f37963bc37e96520f325117a41e601f8df80f7bbc6ff8de49524bccae8c3783afe40deba7bcc6a6f63eb37aa3c5c96492a6ff78b5f791e4ab3f47c3f2859fcb154f2c94ce8f279608de534f8cb28882cfea796484828de2cfbf2593f092c2c77e1777e05acb2d654040de0432f323aaef2a2196826f058ae478de5d49fde582837857c3df164e9b924de535378021e8f77e21f89f800000f5f80079ec00a45970379255a2d730641bc50ccfcfc2fc24801125bf11c3f092c8378005386753037ec3c9bd4ebc6228de72cbda9f37911100920040092c0002b3264961464b0a378a7c58a1dddc9249acde4924e3c9557e8f67e21f81f80001a57e03bac1eec00d917ae06f0188bdcc1906faf50cafcfbefc21901b358601f85fdf96198378082eb1c381bf5eb0dfaf8f11b1bce5b7a0f03e6f151560b50cc159500b0cc0560b6a8cc92eb52d8fac0b07206f21010040004d0a645f10893e0fc1a000055a84be5be194c9bd3e6fc93c841123a54f4a6f69779cc832c7a27789547e8f57e5b0c8fcfbcfdb8dfab513fcccc0fc35a7e83dc5de9ee003ab3cfca58bf26b20cb5e83dcbdbab058afc2ecfc00420514c04808000008405c84be2df134155ea80018068d7f8c6a68f08b24a6356fca3c0e0961a4ef149cb22eab2f545ebc1c00022101f71f824d7e0d53f1019d78915137823e914bd52180225aa65ea93e6fc05b530700be2a0e0036bbc5a91030000a60d4bf16000706e09600379f1b55de0a6bfafc3edbf2dc2fc59255c961263f298d43f251fc13ab592cd24f0a22f4000104f000015600020f213c000000000000000000000083c8001bc025644a22f49e146f2000017d87fa092df82fefc0aaf5401927b42779d0055a845e8000002a7800009b00000137841e14c54f0000041e07b0092df94c15c45e803be0000000001f5df8000f608ddf91b3f0146df80041e05d5f85d1f82fefc0382b88bd4b07e0019f0000000000003eb3f0002800064f3a993c026bfcf3d6f98c0cb2afe5383e4b028edf94e8d5f92c00e0d730cb9865aca80000e018ea64f0f45bbc5424341fe4c6715065929b9f0cb4eb1512b9f91efe0cb253a347e19699bc9e2520ee4fd280c8ad16aef0640828278496a09e580e728278496a09e580000390040080080080378000002ac00a001e851bc0700334012a6fc8f17e053bc800be8bf2002b7f41253f05c9f8155e82c47e0b7bf02abd20200000082780002ac000012793f8fe7edf85d7a60001206067e041e07b0a003d24002080082780000ab0000141e00000849e0244de3cf9847e48e66549ff3e3c1fc513f18637eb9fdf39fb6fbf24732b9fd7b9f87cf5cffa7ff9e1acebf2553f3c57e0161bf0b73f239e573f8041fe64f3af299520de49526f2a19ce30ce6a19ce9e19cd4339d61ae600da1093c001f3cf1be23e057cae7f7bec3e11c7ca337ecc060975306b9865cc32d654000027a1f818278662a02f87b5fc98c398a925383e51e1ac540c9464fd9a7a2c4293c92ad16b98320de5167f3e6bf0920046eafc952fc24b20de00153e4fc33a98de44fd87937ac7b2f8c451bf69e5883c9bd6bdeeb37965013c0622f483cc004f0865e609e74987f2c6bf82796198279d24e60b279bc07a0f00003797a004f093aa38706f009eb9830211f2a83ebbe013cad60d41bcaf61e55462fc9eac0427ae60c837965e513f93c029e327a5e488c9e6f24f77a337c3c01f31f8004bc5e4f59c7e52a1fe3c4601613f0b5bf77857c6013f483cc09e001bf44f38676313f489fc37804fd20f32778d7f0de49fb2f22f3df59f004f660c3bc837e7a65f31a8c1f93f1e43df984fd20f309e24e95d193ca37827e907981bcc7a44fe549e035fcef522f2af7c9fef13bc6bf89e4d6a37d7193d71e4f077e6004f093a538675306f027ae60c83788e4f2cbc8bc027956c1a8378de83c9e5ec9e6c0a09e032fe182aebbf265fc8053b89e32fe43fc93d3dc9e7513bf5093f37997f53cde56bfcc1bf27e37f4bdbf2ea7932a2fd6bfc76bf8a17e6f2cdbf5037e94efcf11f93cdc1f9ae3f3407e658fdd4f7160bf2007e2d4fc269f9bc076fc085fad7f0027e9079813c00de438713f465fc37813f7306738ffc6bf81bf472b5fce7004f039c837e7a1df25f41f49f13c35fc040ff322c9e141e593d4f2c94ce8f2592792494de5946f278b5f791eb1d3cb1962541fa3b1f949e32fea7964f1153c65fd41bc65fd4f53788a9e32fe4b34fc94cfc24b5acb2d6582c07e1697e05229e32fea13f483cc8b1274ae4793c5164bbd46f39573ef04fd20f3037927e8cbf9527ea8d7f32ff8ffc6bf89e4d6a3788f956be4f2d4cbf803dfe674c9e4de49e535378021e8eb7e21f2df800007af6001e7b0010027849d29c33a9837813d730641bcb1ec3ca9cc6009eb9830527e83c939c81409ecc1906f2f64f53e402108198163cc84f05f3504f660c149e25fcc001d5ad98302ac0143b93eb0780ec9bc93c9acde0f3b1279249c78129efd1d4fd587ca7e1d8006c8027d619813c006fac870e27e83caf86f027ee60c0837d7a39ace71e009fb98306cab24fdec939c9e0d92d61991624e90cc516015ae3f3ac2780dabe65ae92040ac7cd49fa00d8011d2fc900af843e2829f818c3cc888b4c1c440d630cb9865ac944de4f43f15075e001c480d488e87e631cc492e70486a4d612782be0cd278927c9f8a818c3299266530208e17e2032916d0000800c27790c01564a3e00000c8e07e0a77921017240caf9f80aac90049f0c0014e13f4a9e87e19d4c4f24489274a6fd2027abbc1ac7a58c894e7e8df7e50279a85f83527e83ca9cd3c80141291f93c56b06b5e83c9e5ec9eac15ebf0b3bf001000800238df8882e185ac30aac810909e67e40002030000000f86fc000156000013ccfc9f07e00000001530cde5a69f27e38e194de5949e1896a0cf93cafc33bcb19650c5abbc1929afd1bcfcb4f2cb4f248627e7c27e12580556596b2cb596b30fd528dfa513fac24b0af1f8599f80080004011c4fc041816b0c5278412795f9000140f400000413c0001560000093c9fc7f3f6fc000903810781ec100c000001278a9e13791300000214f000004d80003d8041e00a1b01fe36ca63f80ff1bafe318617e9be03f6da7ed2f6bf0bd1a7ab2efc940fcf09f8576fc2caff3118264f059f0001af04f4950f54c61a94d9fdfe6e1a6acc327af70c2084411688386420090e24c39012684ef3a00ab26df020200884094b7e01342982c6fc4225df012684ef3a00ab3a00003df3f000558000070000008006f00959c7c9bd405af298135e5313da6f09e549bf544f064f44f263d527a35223d94a7e35fe371fc641ef1f9b61f84fd079539a793d75a81f9af27a5eb7e17a34c09e6bd0793c9f66b27813d2ba7e1617e130fc4609835e54b2794f4a659526f2a48969bc19331ea98cb5116447b292fddbfc6dbf8cd3f54d3caa251fa181f9eedfbdd3f6d77e581d4ce925a75e83dd4bedeb2a2cb3f24e3f2c0e95cbf4c581f9d24a60b35f6bd30d113293c6f4f9bf24fd149b4931926508da7e6f258f61e6f2cbcde8ca1ee5f847fcd7a6a06fd07952e63f34f3780e9ba3f549b7f58926506f2bd079bcbd9bd580146bc97790d79bc025e8e1e01ee1f804bc05655f949a7f8f098570fc2bafdde23004c96a6f0004a43f0bca4f153c04c29bcb089948c0a9e04cb53780004997e0015c7e00265808d7924de535378021e8d97e21eddf80001c003cf60051af249beb266f24d7193251dfa361fab0f6cfc000380769d60f7615804b4c1896a2d7967c18b58c9928cfd1aefc50befcf68fc248012c9bf24c3f092c2b77e15b7e005006bcb278614de5948c30a4d3cb0a56594006bc34c4f244b4a6fd513c925a4ac7a2258c9928afd1acfca013f41e54e69e4f04c01413cad7a0f2797b27ab04c2b67e15a7e002000104a23f10411041c00614643005590000070018016324200b920600aac3209800000154f02600026c00000a9e293c026000000141387c9e97e49e5af13304fd2f0fcca1bf46abf8c17f140fe269f93c8fd3c0ff9e30bcfcbd7bf6d57e257a9fb6769f99ca7f372fdcf52ffbbff9fab24fc928fcefdf856afc2b0fc9360fd342fc39e54bf8039fe6d786fa4ab8649faa9bf77dc3d53986a4b3f3f2e195661ae61075e107c1bcf96011cc8d47e630cd7fb9ea3fcc6120f32cabf94e751f92c2331366fca7348fc32c4da6f0e0f49e2a45f066fd2d630cb9865ac35d789f2a1eaa61baf70c849fa2324d63d96fe4c7b284fe5bfc69bf8c07e8db3c6fe5bfcefbf8f5cd78985d7e5eb9fb6a3f14d7a5fb6765fa725fcdc3f0bd189154f5645f924df9df3f0ad1f855df89af7e9a07e3dfc460980e1893d5378e693c69f0193aa6f30fb49e01e7aa44693f31e98ff73deff98cdcc3247fcab9c49ff94e74dfa6edf8438e04d93f268dfb30024093422f1f829de484019cf7e49a159bf0155e90c7c356bd307d0247fc3870e408080049c049a01176fc14ef20420339cfc82497e0aabf13405564380046b93792600100103d4bf00401bc0110000558014704f69bc2780c84fda8fe0c99417e35fe2e1fc4c3fd0279a7dfb4b3f32cbf0c93ffebceff46bf9fffdffe35fc09e36f7e0cc99f8ac9f8ffbf1527e12aff4074fc07df8d7f00cbf00d7e7ffc3b93c33a993c3526f24a94f549e76327ae83d427ebd3c4f5d07a89f5ef7589ea7000c6f349e06142ff2335fa27dfacfe8d7fd3ee3e1a79f869d87fa7ffe711fa6d9f81953f135cfd34efe675fa65df870f5af4c023ed28c91ff23b93ae9eb0000c45e907981bf50b8fcf40fc219798de74987f3cf2c83f2443f2c3306f3a49cc16e3837ec3d46f8f65f18deba0f50dfaf4f3796ba0f537975ef7580de53d529971716e54a654912d3780cc7aa632d445ed5ff064ca03f48ff16efe25df9a7e83dd4bd23f7a795216df9e7df8432ce987f3a49661febd07ba97dbd65458f7e4877e10cb3a562fede2a2fce926de0b09d5d7870000c93cd06f031ab1848cc7e89e7e3be523fadf35f123ffaaf46fcd9afc34ebf0d17c987f9c37e4b161df9548a7fb580cca5f89ad7e6df338fc97a09e001e91c37813f483cc0de63d879532f318027eb4e3f26587e1e61bc93f41e54e69e4f573de3fee7fe7813c0837e66bd0793d73ec9f5e6a39e5e3f8031fe6030530000232df8079e7e0000ab0000049e1c2400000008008022e9f88081e75f880378022002ac000e0a0f3780000503d37a6500626045cbf053bc90803384fc90300556480ca6000539c30d2849fc70e37ea837b6169f9e71fb65bf569b7f9995df864053e4a701fa6d5f9bcb5639f94867e4d641941bcaf61e55336fcdeac0438fe7320ca11b4fcde71fcb2f271fcde014e70dbcf8f418ffc606f0c2091b4fe30e1c6fd779bc31c7f1bd1b6165f9e6dfb653f34d3f1959f805e06fd9792ebe9b47e6f17b5635f94857e37fd1906ef0201358fcc699a7e6fc7e60af73e3de7c7aa071fc4894231ce6f0547bcf3b19c7f2a19c7f8d406f098f471fca9bf479a7e002f5e3e6f00be31bfe24d6a3791ae3cde08ce1ba61a5131c38dfa29369179cc9328463bf22f0737965e6f0bcb5631faa423f6c49328378de83cde5ecde6c0a1c047fd3505cc7e48ff9bc029cfbfb9dde91f9c91ffa7afa3f7395be3efe6f23fea79be651fa5fdfa3ff77fe3efe5d4f264fdfa3ff8b47f12cfcdeb8cfd62dfa813f4837e774fce21f9b73f1f7f3257eea7b8ac1f8ff3f14e7e128fcde0397e03cfd1ff9ce18eef46fdf5c9955f87981bc30fbf80e1c39bc311ff06f1e7cbf3fdcc8347fe737dff9e118cfd138fc1ca3ff39c6f6ac53f2413f3b97e1ad3f0ca1f9cf98041f55f4ccbf4cb3f1bc73f34c5c753c93cb2811ff4792c9bca6a6f132ca378bc5900bcb19624f9fa2cdf9488888a9e23fea0de23fea7a9bc454f11ff25897e4817e125ad6596b2c157bf0a6bf02914f11ff2ee76cd7fa2b5e9917fcc9312bae2cde2098931a918afc8bce55cde2f5247fdb25feb4cbfcc9955f8645ff300dfa23fe54dfabcf23ff7dff9eb10fd201f89359097caedf3796a47fc016ff33a6e493794d4de0087a2c9f887997e00007000f3d8014e1ba61a5131c38dfa2936926324ca1188fcde4b1ec3ca9cde8d5b0b0fcf30fdb21f9a61f8ca8fd35037e83c939cde05d5877e77124c41bcbd9be4f9015992995d6fcc4982409187977e02f9974770fc4898a06f20fe600174e244c02ac0053907f73803b24926b3783cec49249c78127afd162fd587967e1d8006eb39c36b948a7f586b2fc7cc6d61841fc01c38dfaac30799f06f6d637ff7320c04230dfa26df839ace71e6fac615dfb6f2afdb1dfeb4bbfccca6fc306c0dfbd92739bc1baf31effb9d7a5012cff3ac9312bae2f3282601184fc2b5c7e61e51f8036af996ba486b2fc193bf202b1f3537e803606697180f10fc8bc146000c5957f4c3417f2c84fa6467cb0184ba017865ac3541fe0c0a80f0efcfbda1de01812f4b3faea87f96437d7477cb003361eba03de635d63ebd28018120922891987911840bcab91784a28f571fa232b1ff0f5af4cd28de447211e91ff5d4fff17909f5d19fac0313daa4fd2465a4ac60d40df1949e37e8a77867531bca3d87a90007857e00004bcdea3bc37fcad60d41bc0af41e6f2f66f560503d137849e14c2c7fc093c63002978030f000a5e01e11f8000002ac010787b0000053a64e49e53570043d2f10f06fc00003d7b000f38028f19392798eb7001a7f4bd587827fd85e8c036ac1e00700ec1b1d794c5a8ff11837c598d0f832c1aff203c03f006330f18c53151232e52e1ea48c0b5024f0258a77f24f46586bfa3d3a8001afe17a34c77f7e405e55c9e5a91a62791ae3c9e0529f9e31afe03e00900052f00efcfc0001560000093c30f0b1ff0a600061e0000281e8de778927453bf49e77867531bca3692b183503792c7b0f2001df5f80012f37a80ef0dff2b583506f2bd079bcbd9bd580050c7372cea9bce951615d080ef6fc01779878c65e80574649e5c3d491816b18b1e2c5243cc93a45815d193c5857477c70f27ac606bf9dea3bd3f27fbcb17957279649ad44f3bcb8c9eb8f27962ebc8d363fe3c649d50e70137c7a4593ca8c2ba0ef460e3f800ef2fc05e5dcb508c6ff87791837fcb512d30006000d7f825e7777e40924924960df919df9024ab1f91487e492530401af2cde192d43379000979254935952c006bc34c4f02a4dfaa278327a00000c7fa5f19009fa0f279366fe4f0025e17a34c09e6bd0793c9f66b27826155bf0a3bf7788c130006754cc2a0324b506496a0e0c753137800e1ea48c3291e4d4363eb00001c18ea624f005985430f0d498c3ef152995728f0d62a14c35c79ac030298204014bc03bb3f0000558000024f0e13791300030f0000141a61a44d749e379de49fa5131bc936926324ca14bcde4b1ec3c8007757e0004bcdea03bc37feb09a83795e83cde5ecdeac00a005f09000029307f1864584fa6457cb0184ba8c32e61a8460c4b518c000c084631b986495722f04ea9dac0064ca9462a519a9367e02f09f057e3006001dc9f8002ac0000298465bf0000240000a3a30c3441190651bc00ee2fc179186a0de2f208ca333f26b20ca0df58011a53a98e953d879bc46d3f0023501e800c62a3fc29800000002013c00107859bf80055800083c3d80024653057bfe22f40000000000000edefc00010787b00ab000004e9b924de535378021e978876e7e00007000f3d8011e37249bcc6a6f001bff4bc43b6bf0000eec846a0f760051be049fc00630a8fc5eed0fdb0dfeb4abf093f8917af33f6ac0bf2313f3b07e01553f0a0bf1efe15f1835ff493f831afe4013bfc663fc127f0cde49526fd36fea0ee49fc5ebb0f524ff19d7ac93fc6ba09dfc3849fc37c094c7e4a1bf18537eb7fdd9dfb613f24732b7fd795f8ac03f230bf3af7e0154bf0a03fcc35bfe00a7f9801260fc0d7f8e7e624fe4c7f8df26f24a937952cfaff370ce6a19ceb0d73035fe1ae64d7f8005f24fe549bca9378109427e7049fc3526149f9d99fb60bf0245ebc8fc3ae353586b186afefc8c0fceb9f80550fc27efc7bf857c600083fc093f90041ff1905f0dc127fd35fee0032a5dcde5dd49bc6145fa57f7657ed80ff5a51f93283f0f36747fa6dfdc95fddddd452bfaf1bf6abf3f22fbf3ad7e19d7b0f752ef5950a9df84f9fe7a95fc012ff300009367e063fc73f303d2be0007607e000ab00004de3b82e49fc026dfc0e061e070000000050197006f337cb6141f9d7dfb5f3f5cc182d57d7e5175f95ac1906f010ebfae60d4de75fc00a38dfa49fc0dfa439bc61e4dea3937d658ef7e75fc1bc927f0a701e8003e10f800075e7e000c3c09dbf00ab0000000000050321bcb849d51c6fd24fe06f6c27bf3aebf6bd7eb9835037e9b7f24e73796abe3f28b8fcad60d41bcaf61e54e6f56020d7f5cc1a928fa7e513f9bc01018249fc00eb8fc001560000e1c26f00000001196fc000053893f8646f3b493f81bdb09cfceb6fdaf1fab49bf093f860b55edf945b7e4d6418837808a7fce6418a300570e37ea837ea8de7178c3c9bd4726facb16cfd4ff8de394e018de3808093f81d69f800002ac00000000000014e70c34a127f1c38dfaa0ded84d7e7597ed76fd5a49fe664f7e1a81bf4dbf92739bcb55e9f945a7e4d641941bcaf61e54e6f56021c7f3990658da7e6f38feaa3fc9c7f3780531f267c025f1924df196fcc6b1b4fcde8783ac3f9785e8c0093737e5161f924d6001fbf09abf0515f000046811927f07537e0000bc84557e0001347e019f0011eb9be3275d48f65e07178381c0e11df29be4a445f9212fe308e97e8dd7e46abf8d47f182fc86bfcc263f3a93f6b87e0048bd77df835797e4547e754fc0461533f099bfcc2bc2733e70d1a8720eff33792549bca967c7f9b867350ce758606f8009f0000072a078cde018234dfa301fa324fe000ea2fc0005e400229bf0000993f0084f9704ee198f9d79f2421f8774720cfc11d0fc0e349f9526f2a4de431fe612df8bdd41fb5bbfd6917e4c98fc3cd9cdfecbdc77770122f5de7ed5787e4527e752fc23af5dd1bbd64230a95f84c5fe615e397011f04bc91fefc8f47f1cefcc6b1a2fe2fdf8ebf80e9afe5e0bd180115777e513dfa273f124d601523f0983f0507711e1f705f9798f47e14dff7c12f0456503d02f804be329c918777f4f2f2246399f92b1a0ff489fc537e94dfa074c7e0000774bc0b5eabb3f289afd131f8ad60d52f22c1fabd77177560a8df84bdf88097b0fac79bf29ff074b7f2f00255d5f944b7f580544fc25cfc14e78e5f1dfe38cf7f17cfcea05e71c1c38230b1dfc2038e57e54119efd17cfd1927f074a7e0bc46180142253f0000096bf01c38018da7e6f8c312dfea002f0e074759413c6f2f8eff198f9bbe0e3f98d6339fc5ebf0e92fe5e017a30255d1f94497e481358542fc258fc0870e11963bf8038702325738e47e54119cfd17afe31c7f58795046d3f8cde0e90fc0001781010890fc000004612b7e0503d0004be0045e3f00e86fc0000558000244fc01378ee0bc600019781c0e070a03273a5c357cdc0d3e0dfa75fcde76129f9d09fb5abf5cc1802d5737e5119f95ac18106f00a70cec61dc1bf48723937a8f580de630a701e80000001be045dbf0000e82fc0000921f81287e01560000140c9ce970d5f30720f837ea27f378a70cec61dc1bdb092fce80fdad1fae60c142ed3f0dfb2f24e73796ab93f288afcad60c08090bf044bf072a737ab029ce739c74483f8487e73f7ed66fc2f4604ab8bf2888fc926b0039c9df8ba7f172fcb7f861e00406000e1cc61174fe2e5f8039f3f00000558001503f0240fc00e1c26f00000014380008d2a08cde0e7afc179186005194437e4d6418141bc070e8f4551ff18e6f005e1c0e01c38040000029f104600e78fc0000015600000500eee739ce3c6e72f07e2fbbbc47bf8477e73b7ed64fcd20fc6497e026f73b8bd711fab83f2213f3a77e1ac3f0c91f8466f73b857c673864eba71e370e37ebb89194e3f8e1c6fd51dc6f46d8467e73a7ed62fd5a3dfe66487e18137a8bcbb2fc1bf65e49ce6f2d56f7e5105f935906050a7df98c23efc110fc0e54e6f56063 stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8:=(stop_d_8_0 ++ stop_d_8_1)
theorem stop_l_8:LV stop_T 8 stop_d_8:=(LevelN_append stop_l_8_0 stop_l_8_1)
def stop_x_8:=toC16 stop_d_8
theorem stop_n_8:756=stop_d_8.length:=by decide +kernel
def stop_d_9:=rdLv WT 1024 47 [] 0x1e47f685f8c8ef011fd523f8445fc48f7151fcb23f9846f8bd8f780fe22b17ffa37c70c7f1858cbeb0ee1edc3f917a5f268be1f583f8846fa48fe16b1ded23f9445e5f07d50293e1fa43f8bfc7f0d98fe1771be3fe3fa347f289bcbe0faae16e1fa83f866c7f6e8f71c71fc5de3ec0411856d0a7
theorem stop_l_9:LV stop_T 9 stop_d_9:=mkL stop_x_8 stop_d_9 256 1024 5073 0 0x67c095abfa69f93c6bca77f24f03103f309bf8d3bf93dde7e72dfb58fd3665f9af1757e589f85e8d327a7efc88bf3bdf80a47e4c3f0cefc437e230277c0e1daf4e1f194e5f1c3d329fe0f077d7929b83f5e4a6fd83851fabf633fad1fd32fe907f3abf9a9fb5f2d3f965fc78fd1abf35fea3fdaf450fe1f7e849fbfafcd7fbe6fddd7e729fb56fcb30fdaf2e8fcb0bf26bfcc17f2afea5bf4f9fa3cfd107e773f37df9a8fdaf2cdf946fc977e3b3f199f884fc2d7e089f82afcd7f80f7e043f2afe6bde6fd1f779bdfbbbca2fdc6bfca3fe5ee35fe312fdddc55fcb9fb707b88f800df1c0eb3f59bfa61fd1efc2587faf97c70f32f4e1e249030f3f308bf8d07fb8d7a60f3e4fddc7e725fb54fc0b9bf2c0fc2f467b20f3da60f294fd3d7e43df9dafc0513f259f8657e20bf1182609f1bee09ddd593fa5df99d1fb5f2bbf9b1f9ddde4e7e263fe347e4f7bfed798ff9793c65ee44efe1d7e841fbf8fcc7f976df93ff721fb52fc9ecbbf659f9827faf27fec3bf2794ff71dddc5c9f95f7e4c7f9a2fe4ffc9e3f475fa1cfcec7e4f34dfb5e593fec9eee5ddfb70793ca17e4abf1d5f8c8fc407e163f042fc147e63fc073f01df93ff3b99bf47eafd2cfcd14fca697e6567e4f2492ef21c7e825f893dda7e70dfb48fccabf302fc0114edf9429f924d6128fc2dbf002e9fa29f93ddddc97d7bbcd8fcf7e967e61e4997987a94ff2e579f9ddc92e0f724bf6e41eaeeeeeef97f4fd0afd39bf4bafcdf1dbf462fcdbff458fc986df9d7f821fbf0fcbe2fdd97e709fb46fcca3f300fc92cfeaa3f379d7f343fcb3fa92fd3a7e8e3f425f9d2fcde7e693f31df976fcb17e24df8e8fc5a7e1d3f378207e09bf3afe035f80cfcb3fbe1fcbeee4ebde517e7a15f9bcb7f9cebf937bcbdde1e459fd6d7e5dc9bdc1eee4defdbb83cde87eefa5f2f37bf3af3bbbbb81f5be73b95f33e77d343f32abf97987997ac3c4924bbc869fa077e39256df9079f07eec3f382fda27e64df97f7e007b23e3f7079185fbf6a0f14e5f9421f924d6124fc2cbf0029dc47ca5f3bbe5f4b8fcdeee5dc93f5ef273f3b9bca27f8c1f93ee3fa2b7e4c32fd13fc0cfdf77e6f9793cb7fb913fbbcbde1e27baefce03f685f9927e5f9f9265fd537e6f5adf93ca7fb8cbfbbbb83c9e89fce97f32fe4e1fa36fd077e743f279a2fcc67e5d3f2c1f8917e39bf161f872fcdfd93ddcbbbf6e0f2781f7e093f44fe031f80afccbf9cb9d5ca7daf498fe4b7e4924bbd133f430fd02bf811fbecfc7bdfbacfcdfbf681f9645fb5e008a6efca0cfc926b0907e15df800eee777277fefc96fdaf30f24cbcc3c92b0fce4907927b20f5382e7271af37931a9ff6bc99185dfa9ff80dfc66f7b9fbaafcdf3f67df9641f9af266f2a4fc2f46521fa6cfc82bf39df96bc2bdfa66f23df8567e1c3f11826e1c07d79bcb7fc3f5f194de5faf8e1e983daf3929b83f5e4a6fd80e1c0d7a675739f00efebc98ccbcc3ccbd61e8c990b3f404fc7b5fba8fcdebf679f971af50784c0114d5f9411fd67b20f3da83c2611cfc2abf0029ddcbb9ca1f4be1cbbb9ddcbbbb5e6f83edbe58ff96bc6257e6157e71fe017f003f7d5fbe8fccbcde5bfdc71fdb3fbcbde1e6f7b1fba6fcde3f675f963dfb1cfcbdbfd79247fd517e5a5f9bca7fb88ffbbbb83cde71fccfff23fea3bf4d1fa34fd037e733f375f9a0fcc57ed795cfcad7e235f8e4fc547e1bbf3d9bddcbbbf6e0f3781e7e08bf38fe02df808fc8ff9e32724f77a3721002dfe01ba7e012f01793d337e4ff7f8f04231f8537eef8d2f0b7f857a1f2f27b67f4be3d7870e12f8ca7f897c73bfd2f1798dc1f2f2637ee5f18879d789796cfe3c6ee25e71ceef46e08002dfe0001b97e012f017f641e7b8c1e2993f27f3fc788c22df8527eef00af8c70e1af43d33bbddc0e1af004016ff00dc3f00009780a62fc9faff1e7b20f3d90784c229f8517eef04263c6e4937b98d5cde005bfc00dbbf9785e8c0114c1f93f1f924d6112fc27bf2803874be36cfe97c7af4be3878e7c04bc95707cbc957ee5e41eaeeeeeeeeeeeef5bf749f9b67ece3f31afcbd3f2e2fca83f2a33f4bdf8fb7e723f19efc5bbf140fc887e139f86cfc9b7f006fc803816ff087bbbb9ce772eeeeeeeeeeee16ffabee8bf36afd9b7e631f9797e05c1f94f7e515fa5cfd197e7d3f38df9b8fcce7e623f2d9f958fdc727df90efc717e26bf0d5f856fc053f009f93c6e3874bd5f5e4bd4d9fe5e4e7731abba1e222222220405bfc0da3f000000978a5afc9f2fc926b3d9079ec83c219f84c7e5225e2dfe0a771dceeee4f43fe49e4925cbcbd0ff94ff1669f9124920fa7897927a58fc9f0fc9249242bf225bf249ec003ddc9d7bb0efceeaf3f3bad6fc9e43fe25f0f27c9f29fecd3fa7b9c8e7ec0f7777777777772492492e5e5eabfca56fc9eefc92492423f2253f249ec1ee0000014ff7777777777777777777772cdfce72c5fce773b9dddd447e953f461f9ecfce27e6dbf335f986fcb57e55bf279f906fc707e24bf0d1f854fc0ebf041f90ff01e5d897e75e777777775b5f95b7f4f77777777774be1f4f112492492e5e5e43fc0f8e00e7c2f0fc2defc29cfc53fc1e43fc53fc1ecdfe5e43fc22225297e4f57e49249209f9121f924f64025f8017e29fe0f739dddddddc7724902e5c5e8dfc53fcbd3d320f6bc83c94e9e05e2943f27a3f204902fc88efca7d85e072e5d37a781e72ac3f2e9edfa7c3c92f4e1e2f6bc83c9d907a63870383bbbb81c0faf26350ff2f8e1e65e9c3c05cbc6a1fc53fcbd3d325af0053fd3535fd3c2f46293bf279bfed373d81f5e0f024807e988cffb11929fe000fc9bbbb92492a6f249265e39ca1c029fe4a63f50780a4cfc9e4fc925b07f7e115f800e5cb9737ba937ebd5cde07a96ff87b997aceff97b987929ffa7cb83dc8fdb9079ddddceee77727d79dce739704924932f30f32f30f1ce50e0700f8e0a7f83c11495f93c5f924d67b20f3d90783f3f088fc00a772724e5c9e49271e39c4380008bbf00037bf7615801e3bbaf5e1c3bbae1eeeb97bbaca7f81c1b7ddd6eeeeeeeeeeeee733dfce773b9773b9ce7398783e83f9ce17e703f739c7c7e7710f0079cb9ce532e00879ca1c1e1305070e17e703f0331f82d1f8275f80cdf8087800bb1c0f5d7870e21e07acbc0001ea70bf355f9c0fdc77777770c2fceeeeeeeeeeeedce72dbfce773b90773b9ce73934fe693ff603f5e073bbbb8271ce7addccbc77596ffee1e249271e39c400380000770af875f0553f0373f014bf00e3f7759a7f01db674c9c93ca65c010f388700001c003c193f02876381ebaf0e1c43c0f59781ea53fc0e0703c74dce723926b8c98e710e0001ddd69ebc00dafc00dbf001c3bbac1e387775c3ddd72f01d907a6013ab83ebc010f38870000383d75e000c5f800e1c0f5ec70e21e07acbc001070e1af03d33d6ee070d7931d72f1da70f464c73ab0e000001c041af0363f761580e5ce72e99770043ce50e0000701e99af0060fc10f0070e07af638710f03d65e07a94ff03800f3bbb92492a6f24925de39ca1c0003800d6fc00070e1ddd7af77581ea5bfe1e76af2f0001ddfbb5777777777777739a6fe73b9dcbb9dce739cc3c1f4bfcee7739ce17bf0b9f90f0079cb9ce532e00879ca1c1e1305070e1c38702f7e173f008780070e1c0f5d781ebd90f03d65e0000f577773bb9cefdbbbbbbbbbb85efc237e173f7397afe72e2773b9773b9ce073937fe68ff9dddc70eed5f5e0eeece73ab81e24925deb2f1d9878e710e000000e1c38701dc2be137dda9bff01d93a6e493794d4de00879c4380001c007001c38703d75e07af60f52dff0f01eaf2f000703c72e7394d5c8010f4bc4380001c7001e72cbc001c381ead9fc0f5d7870e07af60001e39739cc6ae4444444445d80043d2f281e0e00010020408780825e0ec4e5ce729970043ce50e000088022080022222222222222ec003c74dce72392555e4c73948888888888888880e070000880220bb0001e stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9:=toC16 stop_d_9
theorem stop_n_9:47=stop_d_9.length:=by decide +kernel
def stop_d_10:=rdLv WT 1024 1 [] 0x41190a6
theorem stop_l_10:LV stop_T 10 stop_d_10:=mkL stop_x_9 stop_d_10 256 64 68 0 0x3bbbbbbbbbbbb9cb67f39dcee5dcee739ce4b7f94ff9dfe77777777777777773b96ff3b94ff stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
theorem stop_L:LowN true R6 stop_T 11:=lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 18378908668748575547
def wit : Circuit := ⟨[⟨.or, [2,3]⟩, ⟨.and, [4,0]⟩, ⟨.and, [4,3]⟩, ⟨.or, [5,0]⟩, ⟨.not, [9]⟩, ⟨.or, [6,10]⟩, ⟨.or, [1,7]⟩, ⟨.or, [12,5]⟩, ⟨.and, [11,13]⟩, ⟨.or, [14,8]⟩, ⟨.not, [15]⟩, ⟨.and, [8,5]⟩, ⟨.or, [17,16]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 2) (p2 := 3) (p3 := 7) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true R6 stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127222__k13_aux

theorem PEqualNP.Outside.V_meta_127222__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18378908668748575547 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18378908668748575547 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127222__k13_aux.upper, PEqualNP.Outside.V_meta_127222__k13_aux.lower⟩
