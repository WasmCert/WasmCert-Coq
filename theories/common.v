(** Common useful definitions **)
(* (C) M. Bodin - see LICENSE.txt *)

From Stdlib Require Import Lia Wf_nat ZArith.
From mathcomp Require Import ssreflect ssrnat ssrbool seq eqtype.
From compcert Require Integers.
From HB Require Import structures.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(* Support induction schemes for types nested inside lists. *)
Module ListScheme.
Scheme All for list.
End ListScheme.

(** * Structures **)
Lemma Z_eqP : Equality.axiom Coqlib.zeq.
Proof.
  move=> x y. case: Coqlib.zeq; by [ left | right ].
Qed.

HB.instance Definition Z_eqMixin := hasDecEq.Build Z Z_eqP.

Lemma Pos_eqP : Equality.axiom Pos.eqb.
Proof.
  move=> x y. apply: Bool.iff_reflect. by rewrite Pos.eqb_eq.
Qed.

HB.instance Definition positive_eqMixin := hasDecEq.Build positive Pos_eqP.

(** * Equalities **)

(** Similar to [set (name := term)], but introduce an equality instead of a local definition. **)
Ltac set_eq name term :=
  set (name := term);
  have: name = term; [
      reflexivity
    | clearbody name ].

(** Try to rewrite the goal such that [lia] has more chance to deal with it. **)
Ltac lias_simpl :=
  intros;
  repeat lazymatch goal with
  | |- ~ _ => intro
  | |- is_true (~~ _) => apply/negP
  | |- context C [subn] => rewrite /subn
  | |- context C [addn] => rewrite /addn
  | |- is_true (leq _ _) => apply/leP
  | |- is_true (N.leb _ _) => apply/N.leb_spec0
  | |- is_true (N.ltb _ _) => apply/N.ltb_spec0
  (* Find a way to make this less ugly after migrating to mathcomp 2.x? *)                                        
  | |- is_true (@eq_op Datatypes_nat__canonical__eqtype_Equality _ _) => rewrite -eqnE; apply/eqnP
  | |- is_true (@eq_op BinNums_Z__canonical__eqtype_Equality _ _) => apply/Z_eqP
  | |- is_true (@eq_op BinNums_positive__canonical__eqtype_Equality _ _) => apply/Pos_eqP
  | |- is_true (@eq_op _ _ _) => apply/eqP
  | |- context C [Zpos (Pos.of_succ_nat ?n)] =>
    rewrite -> (Znat.Zpos_P_of_succ_nat n);
    rewrite <- (Znat.Nat2Z.inj_succ n)
  | |- _ /\ _ => split
  | |- is_true (_ && _) => apply/andP; split
  | |- _ <-> _ => split; intros
  | H: context C [subn] |- _ => unfold subn in H
  | H: context C [addn] |- _ => unfold addn in H
  | H: is_true (~~ _) |- _ => move/negP: H => H
  | H: _ /\ _ |- _ => move: H; intros [? ?]
  | H: _ <-> _ |- _ => move: H; intros [? ?]
  | H: is_true (_ && _) |- _ => move/andP: H; intros [? ?]
  | H: ~ (is_true (leq ?a ?b)) |- _ =>
    let L := fresh H in
    have L: (~ a <= b)%coq_nat;
    [ move=> ?; apply: H; apply/leP; by lia | clear H ]
  | H: context C [is_true (leq _ _)] |- _ => move: H => /leP H
  | H: context C [is_true (N.leb _ _)] |- _ => move: H => /N.leb_spec0 H
  | H: context C [is_true (N.ltb _ _)] |- _ => move: H => /N.ltb_spec0 H
  | H: context C [is_true (@eq_op Datatypes_nat__canonical__eqtype_Equality _ _)] |- _ => move: H; rewrite -eqnE => /eqnP H
  | H: context C [is_true (@eq_op BinNums_Z__canonical__eqtype_Equality _ _)] |- _ => move: H => /Z_eqP H
  | H: context C [is_true (@eq_op BinNums_positive__canonical__eqtype_Equality _ _)] |- _ => move: H => /Pos_eqP H 
  | H: context C [is_true (@eq_op _ _ _)] |- _ => move: H => /eqP H
  | H: context C [Zpos (Pos.of_succ_nat ?n)] |- _ =>
    rewrite -> (Znat.Zpos_P_of_succ_nat n) in H;
    rewrite <- (Znat.Nat2Z.inj_succ n) in H
  (* The following cases have a higher chance of failing, and should be kept after this comment. *)
  | |- ?x = false => apply/negP; intro
  | H: context C [?x = false] |- _ => move: H => /negP H
  | |- ?x = true => fold (is_true x)
  | H: context C [?x = true] |- _ => fold (is_true x) in H
  end;
  repeat rewrite <- PeanoNat.Nat.add_1_l in *;
  try unfold Logic.not in *;
  try by [].

(** An extension of [lia] that just tries to rewrite things in the way [lia] that expects. **)
Ltac lias :=
  lias_simpl;
  let unfold_head _ :=
    let rec aux f :=
      lazymatch f with
      | ?g _ => aux g
      | _ => unfold f
      end in
    lazymatch goal with
    | |- ?f => aux f
    end in
  let rec aux _ :=
    solve [ lia
          | nia
          | unfold_head tt; aux tt
          | apply: Bool.eq_true_iff_eq; lias_simpl; aux tt ] in
  aux tt || (simpl; lias_simpl; aux tt).

(** Rewrite an arithmetic equality. **)
Ltac rewrite_by E :=
  let R := fresh "R" in
  have R: E;
    [ by [ auto | lias ]
    | rewrite {} R ].

Ltac remove_bools_options :=
  repeat lazymatch goal with
  | H: is_true (_ && _ ) |- _ =>
    move/andP in H; destruct H
  | H: (_ && _) = true |- _ =>
    move/andP in H; destruct H                                    
  | H: is_true (_ == _) |- _ =>
    move/eqP in H
  | H: is_true (_ || _) |- _=>
    move/orP in H; destruct H
  | H: Some _ = Some _ |- _ =>
    inversion H; subst; clear H
  | H: option_map _ _ = _ |- _ =>
    unfold option_map in H
  | H: match ?exp with
       | Some _ => _
       | None => _
       end = _
    |- _ =>
    let Hoption := fresh "Hoption" in
    destruct exp eqn:Hoption; try by []
  | H: match ?exp with
       | Some _ => _
       | None => False
       end
    |- _ =>
    let Hoption := fresh "Hoption" in
    destruct exp eqn:Hoption; try by []
  | H: (if ?exp then _ else _ ) = _
    |- _ =>
    let Hif := fresh "Hif" in
    destruct exp eqn:Hif; try by []
  | H: is_true match ?exp with
       | Some _ => _
       | None => _
       end
    |- _ =>
    let Hoption := fresh "Hoption" in
    destruct exp eqn:Hoption; try by []
  | H: is_true match ?l with
       | nil => false
       | _ :: _ => _
       end
    |- _ =>
      let Hcons := fresh "Hcons" in
      let cons_l := fresh "cons_l" in
      destruct l as [| ? cons_l] eqn:Hcons; first by []
  | H: is_true match ?l with
       | nil => _
       | _ :: _ => false
       end
    |- _ => 
      let Hcons := fresh "Hcons" in
      let cons_l := fresh "cons_l" in
      destruct l as [| ? cons_l] eqn:Hcons; last by []
  end.

(** Apply, but turning unification errors into equality obligations **)
Ltac uapply_aux T G :=
  lazymatch T with
  | ?F ?x =>
    lazymatch G with
    | ?G' ?y =>
      replace y with x; try by [];
      uapply_aux F G'
    end
  | _ => idtac
  end.

Ltac uapply H :=
  let T := type of H in
  match goal with
  | |- ?G => uapply_aux T G
  end;
  try exact H.

(** A useful lemma to link the results of [Scheme Equality] to [Equality.axiom]. **)
Lemma eq_dec_Equality_axiom : forall t (eq_dec : forall x y : t, {x = y} + {x <> y}),
  let eqb v1 v2 := is_left (eq_dec v1 v2) in
  Equality.axiom eqb.
Proof.
  move=> t eq_dec eqb x y. rewrite /eqb. case: (eq_dec x y).
  - move=> E. by apply/ReflectT.
  - move=> E. by apply/ReflectF.
Qed.

(** A useful lemma for the converse: getting a [_ep_dec] from an [Equality.axiom]. **)
Definition Equality_axiom_eq_dec t (eqb : t -> t -> bool) (A : Equality.axiom eqb) :
    forall x y : t, {x = y} + {x <> y}.
Proof.
  move=> x y. move: (A x y). case E: (eqb x y); inversion 1; by [ left | right ].
Defined.

Ltac decidable_equality_step :=
  first [
      by apply: eq_comparable
    | apply: List.list_eq_dec
    | apply: Coqlib.option_eq
    | apply: PeanoNat.Nat.eq_dec
    | by eauto
    | intros; apply: decP; by (exact _ || eauto)
    | decide equality ].

(** Solve a goal of the form [forall a1 a2, {a1 = a2} + {a1 <> a2}]. **)
Ltac decidable_equality :=
  repeat decidable_equality_step.

(** A lemma to move from [BoolSpec] to [reflect] predicates. **)
Lemma BoolSpec_reflect : forall P b,
  BoolSpec P (~P) b ->
  reflect P b.
Proof.
  move=> P b. case: b => S.
  - apply: ReflectT. by inversion S.
  - apply: ReflectF. by inversion S.
Qed.

(** And conversely. **)
Lemma reflect_BoolSpec : forall P b,
  reflect P b ->
  BoolSpec P (~P) b.
Proof.
  move=> P b. by case; [ apply: BoolSpecT | apply: BoolSpecF ].
Qed.

Lemma gtb_spec0 : forall x y, reflect (x > y)%Z (x >? y)%Z.
Proof.
  move=> x y. apply: Bool.iff_reflect. rewrite Z.gtb_lt. by lias.
Qed.

Lemma geb_spec0 : forall x y, reflect (x >= y)%Z (x >=? y)%Z.
Proof.
  move=> x y. apply: Bool.iff_reflect. rewrite Z.geb_le. by lias.
Qed.

(** * Lemmas about lists. **)

Lemma List_In_in_mem : forall (A : eqType) e (l : seq A),
  e \in l <-> List.In e l.
Proof.
  induction l.
  - by [].
  - rewrite in_cons /= -IHl. split.
    + move/orP => [E|I]; [ left | right => // ]. symmetry. by apply/eqP.
    + move=> [E|I]; apply/orP; [ left | right => // ]. by apply/eqP.
Qed.

Lemma inP: forall {X:eqType} (x:X) l,
  reflect (List.In x l) (x \in l).
Proof.
  move => X x l. eapply equivP.
  - by apply idP.
  - by apply List_In_in_mem.
Defined.

Lemma is_true_bool : forall b1 b2 : bool,
  (b1 = b2) <-> (b1 <-> b2).
Proof.
  by do 2 case => /=; split=> //> [H1 H2]; exfalso; eauto.
Qed.

Lemma filter_notin : forall (A : eqType) a (l : seq A) p,
  a \notin l ->
  filter p l = filter (fun b => (b != a) && p b) l.
Proof.
  move=> A a l p N. apply: eq_in_filter => x I.
  rewrite is_true_bool. split.
  - move=> P. apply/andP. split => //. apply/eqP => ?. subst. by move/negP: N.
  - by move/andP => [? ?].
Qed.

Lemma filter_out_zlt : forall (a : nat) l,
  (Z.of_nat a) \notin l ->
  [seq x <- l | Coqlib.zlt x (Z.of_nat a)]
  = [seq x <- l | Coqlib.zlt x (Z.pos (Pos.of_succ_nat a))].
Proof.
  move=> a l N. rewrite (filter_notin _ N). apply: eq_in_filter.
  move=> x I. rewrite Znat.Zpos_P_of_succ_nat -Znat.Nat2Z.inj_succ.
  case_eq (x == Z.of_nat a) => /eqP.
  - move=> E. subst. exfalso. by move/negP: N.
  - move=> D. by destruct Coqlib.zlt as [L|L], Coqlib.zlt as [L'|L'] => //; exfalso; lias.
Qed.

Lemma filter_for_all : forall A p (l : seq A),
  all p l ->
  filter p l = l.
Proof. move=> A p l F. by apply/all_filterP. Qed.

Lemma list_all_forall : forall A p (l : seq A),
  all p l <-> forall a, List.In a l -> p a.
Proof.
  move=> A p. elim => /=.
  - by split.
  - move=> a l IH. split.
    + move/andP => [P F] e [?|I].
      * by subst.
      * move: F. rewrite {} IH => AP. by apply: AP.
    + move=> F. apply/andP. rewrite IH. split.
      * apply: F. by left.
      * move=> e I. apply: F. by right.
Qed.

Lemma filter_none : forall A p (l : seq A),
  all (fun b => ~~ p b) l ->
  filter p l = [::].
Proof.
  move=> A p. elim.
  - by [].
  - move=> a l IH /= /andP [N F]. destruct p => //. by rewrite IH.
Qed.

Lemma filter_and : forall A p1 p2 (l : seq A),
  filter (fun a => p1 a && p2 a) l
  = filter p1 (filter p2 l).
Proof.
  move=> A p1 p2. elim.
  - by [].
  - move=> a l E /=. destruct p2 => /=; destruct p1 => //=. by rewrite E.
Qed.

Lemma firstn_is_take_n: forall {X:Type} (l:seq X) n,
    List.firstn n l = take n l.
Proof.
  move => + + n. induction n.
  - symmetry. by apply take0.
  - move => X l. destruct l => //=. by f_equal.
Qed.

(** If [List.nth_error] succeeds, then the list can be split into three parts. **)
Lemma split3: forall {X:Type} (l:seq X) n v,
    List.nth_error l n = Some v ->
    l = take n l ++ [::v] ++ drop (n+1) l.
Proof.
  move => X.
  elim; first by case.
  move => a l IH; case => //.
  - move => v /=; case => <-.
    f_equal.
    by rewrite drop0.
  - move => n v /= Hnth.
    apply (IH n v) in Hnth; simpl in Hnth.
    by rewrite - Hnth.
Qed.

Lemma rev_move: forall {X:Type} (l1 l2:seq X),
  rev l1 = l2 -> l1 = rev l2.
Proof.
  move => X l1 l2 HRev. rewrite -HRev. symmetry. by apply: revK.
Qed.

Lemma rev0 : forall A, rev [::] = ([::] : seq A).
Proof. reflexivity. Qed.

Lemma seq_nth_eq : forall A (d : A) l1 l2,
  seq.size l1 = seq.size l2 ->
  (forall n, n < seq.size l1 -> seq.nth d l1 n = seq.nth d l2 n) ->
  l1 = l2.
Proof.
  move=> A d. elim.
  - by case.
  - move=> e1 l1 IH. case => //= e2 l2 E F. f_equal.
    + fold (nth d (e1 :: l1) 0). by rewrite F.
    + apply: IH.
      * by lias.
      * move=> n I. have I': n.+1 < (size l1).+1; first by lias.
        by apply F in I'.
Qed.

Lemma nil_rcons : forall A l (a : A),
  [::] <> rcons l a.
Proof. move=> A. by case. Qed.

Fixpoint last_error {A} (l : list A) : option A :=
  match l with
  | [::] => None
  | [::x] => Some x
  | _ :: l' => last_error l'
  end.

Lemma last_error_rcons : forall A l (a : A),
  last_error (rcons l a) = Some a.
Proof.
  move=> A. elim; first by [].
  move=> e l IH a /=. rewrite IH.
  move: (@nil_rcons _ l a). by destruct rcons.
Qed.

Lemma rcons_last_error : forall A l (a : A),
  last_error l = Some a ->
  exists l', l = rcons l' a.
Proof.
  move=> A l. induction l using last_ind; first by [].
  move=> a. rewrite last_error_rcons. case=> ?. subst. by eexists.
Qed.

Lemma last_error_nil : forall A (l : list A),
  last_error l = None <-> l = [::].
Proof.
  move=> A. case => //= a l.
  induction l using last_ind; first by [].
  split=> //. rewrite last_error_rcons. by destruct rcons.
Qed.

Lemma last_error_last : forall A l (a : A),
  last_error l = Some a ->
  exists e l', l = e :: l' /\ a = last e l'.
Proof.
  move=> A. case=> // e l' a E.
  exists e. exists l'. split => //.
  move: (rcons_last_error E) => [l'' E'].
  by rewrite -(last_cons e) E' last_rcons.
Qed.

Lemma all2_swap : forall A B (f : A -> B -> bool) l1 l2,
  all2 f l1 l2 = all2 (fun x y => f y x) l2 l1.
Proof.
  move=> A B f. elim.
  - by case.
  - move=> a1 l1 IH. case=> //= a2 l2. by rewrite IH.
Qed.

Lemma all2_eq : forall A B (f1 f2 : A -> B -> bool) l1 l2,
  (forall a b, f1 a b = f2 a b) ->
  all2 f1 l1 l2 = all2 f2 l1 l2.
Proof.
  move=> A B f1 f2. elim.
  - by case.
  - move=> a1 l1 IH. case=> //= a2 l2 E. by rewrite E IH.
Qed.

Lemma all2_size: forall {X Y:Type} (f:X -> Y -> bool) l1 l2,
    all2 f l1 l2 ->
    size l1 = size l2.
Proof.
  move => X Y f. induction l1; destruct l2 => //=.
  move => H. remove_bools_options.
  f_equal.
  by apply IHl1.
Qed.

Lemma map_all2 : forall A (B : eqType) (f : A -> B) l,
  all2 (fun a1 a2 => f a1 == a2) l (map f l).
Proof.
  move=> A B f. elim => //=.
  move=> a1 l1 IH. by apply/andP.
Qed.

Lemma all2_map_left : forall A (B : eqType) (f : A -> B) l1 l2,
  all2 (fun a1 a2 => f a1 == a2) l1 l2 ->
  map f l1 = l2.
Proof.
  move=> A B f. elim.
  - by case.
  - move=> a1 l1 IH. case=> //= a2 l2 /andP [E F]. f_equal.
    + by move/eqP: E.
    + by apply: IH.
Qed.

Lemma all2_map_right : forall A (B : eqType) (f : A -> B) l1 l2,
  all2 (fun a1 a2 => a1 == f a2) l1 l2 ->
  l1 = map f l2.
Proof.
  move=> > F. symmetry. apply: all2_map_left. rewrite all2_swap.
  by erewrite all2_eq; first apply: F.
Qed.

Lemma all2_mapP : forall A (B : eqType) (f : A -> B) l1 l2,
  reflect (map f l1 = l2) (all2 (fun a1 a2 => f a1 == a2) l1 l2).
Proof.
  move=> >. apply: Bool.iff_reflect. split.
  - move=> ?. subst. by rewrite map_all2.
  - by apply: all2_map_left.
Qed.

Lemma cat0_inv : forall T (s1 s2 : seq T),
  s1 ++ s2 = [::] ->
  s1 = [::] /\ s2 = [::].
Proof.
  move=> T s1 s2 E.
  move: (size_cat s1 s2). rewrite {} E => /=. case s1.
  - case s2 => E.
    + done.
    + move => ? A. inversion A.
  - move => ? ? A. inversion A.
Qed.

Lemma maxn_nat_max : forall n m,
  maxn n m = Nat.max n m.
Proof.
  move=> n m. rewrite /maxn. case E: (n < m).
  - rewrite PeanoNat.Nat.max_r => //. by lias.
  - rewrite -> PeanoNat.Nat.max_l => //. have: (~ n < m)%coq_nat; last by lias.
    move: E => /negP E I. apply: E. by lias.
Qed.

Lemma maxn_congruence_l : forall a b c,
  a <= b ->
  maxn a c <= maxn b c.
Proof.
  move=> a b c I. rewrite /maxn. case I': (b < c).
  - have E: a < c; first by lias. by rewrite E.
  - case: (a < c) => //. by lias.
Qed.

Lemma maxn_congruence_r : forall a b c,
  a <= b ->
  maxn c a <= maxn c b.
Proof.
  move=> a b c I. rewrite (maxnC c a) (maxnC c b). by apply: maxn_congruence_l.
Qed.


(** Decide list equality using Rocq's generated nested-list hypotheses. **)
Lemma list_all_eq_dec : forall A l1 l2,
  ListScheme.list_all (fun x : A => forall y, {x = y} + {x <> y}) l1 ->
  {l1 = l2} + {l1 <> l2}.
Proof.
  move=> A l1 + F. elim F.
  - by elim; [ left | right ].
  - clear. move=> e1 C l1 F IH. case; first by right.
    move=> e2 l2. destruct (C e2); last by right; inversion 1.
    destruct (IH l2); last by right; inversion 1.
    left. by subst.
Defined.

(** Given a goal of the form [{C a1 … an = C a1' … an'} + {C a1 … an <> C a1' … an'}],
  replaces it with the goals [{a1 = a1'} + {a1 <> a1'}], …, [{an = an'} + {an <> an'}]. **)
Ltac decide_equality_injection :=
  lazymatch goal with
  | |- {?c1 = ?c2} + {_} =>
    let rec aux c1 c2 next :=
      lazymatch constr:((c1, c2)) with
      | (?c, ?c) => next tt
      | (?c1 ?a1, ?c2 ?a2) =>
        let H := fresh "decide" in
        assert (H : {a1 = a2} + {a1 <> a2});
          [| aux c1 c2 ltac:(fun _ =>
               destruct H as [H|H];
                 [ rewrite H; next tt
                 | right; by inversion 1 ]) ]
      end in
    aux c1 c2 ltac:(fun _ => by left)
  end.

(** Like [decidable_equality], using nested-list induction hypotheses. **)
Ltac decidable_equality_using rect :=
  let x := fresh "x" in
  let y := fresh "y" in
  move=> x; induction x using rect => y; destruct y;
    first [ by right; discriminate
          | decide_equality_injection;
             first [ by apply: list_all_eq_dec
                  | decidable_equality ] ].

(** * Miscellaneous **)

(** Check if `l` is of the form `heads ++ tail` where `heads`
    is a cons chain. *)
Ltac get_cons_chain_before l tail :=
  match l with
  | tail => exact [::]
  | cons ?x ?l' => refine (cons x _); ltac:(get_cons_chain_before l' tail)
  | _ => fail "input is not a cons chain before " tail
  end.

(** A specialised version that checks if `l` is a cons chain. *)
Ltac is_cons_chain l :=
  match l with
  | [::] => idtac
  | ?x :: ?l' =>
      let T := type of x in
      let _ := constr:(ltac:(get_cons_chain_before l (@nil T))) in
      idtac
  end.

(** Convert a cons chain to singleton concatenations. *)
Ltac cons_chain_to_cat l :=
  match l with
  | nil => exact l
  | [::?x] => exact [::x]
  | cons ?x ?l' => refine (cat x _); ltac:(cons_chain_to_cat l')
  | _ => fail "input is not a cons chain"
  end.

(** Calls [cont1] or [cont2] depending on whether [x] is a variable or not.
  This tactic assumes that neither [cont1] nor [cont2] fail. **)
Ltac is_variable x cont1 cont2 :=
  match tt with
  | _ =>
    (* Sorry for the hack.
      Only a variable be cleared.
      Local definitions are not considered variables by this tactic. *)
    (exfalso; clear - x; assert_fails clearbody x; fail 1) || cont2
  | _ => cont1
  end.

(** Tactic for dealing with dependent type simplifications *)
Ltac simplify_dependent_case :=
  match goal with
  | |- context [(match ?match_expr as b in bool return (?match_expr = b -> _) with
     | true => _
     | false => _
                end) Logic.eq_refl] =>
      generalize (Logic.eq_refl match_expr);
      generalize match_expr at 2 3;
      let Hdep_case := fresh "Hdep_case" in
      case => Hdep_case => //=
  end.

Ltac simplify_dependent_case_hyp H :=
  match type of H with
  | context [(match ?match_expr as b in bool return (?match_expr = b -> _) with
     | true => _
     | false => _
              end) Logic.eq_refl] =>
      move: H;
      generalize (Logic.eq_refl match_expr);
      generalize match_expr at 2 3;
      let Hdep_case := fresh "Hdep_case" in
      case => Hdep_case => //=
  end.
