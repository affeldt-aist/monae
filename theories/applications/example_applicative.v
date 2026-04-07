From HB Require Import structures.
From mathcomp Require Import all_ssreflect.
From mathcomp Require Import finmap.
From mathcomp Require boolp.
Require Import preamble hierarchy.

(**md**************************************************************************)
(* # Applicative functor example                                              *)
(*                                                                            *)
(* This file provides several corner examples of applicative functors.        *)
(* 1. Functions and n.-tuples can be equipped with an applicative structure.  *)
(*    And then use diagonal map to be a monad.                                *)
(* 2. Const and Validation applicative functors cannot be monads in general.  *)
(*    More specifically, we proved,                                           *)
(*    - Const T is a monad only if T has exact one element.                   *)
(*    - Validation T op is a monad only if op x y = x.                        *)
(*      in this case Validation T op is just Either T.                        *)
(*                                                                            *)
(******************************************************************************)

Import Monoid.Theory.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope monae_scope.

Module Function.
Section function.
Variable I : UU0.
Implicit Types A B C : UU0.

Definition Func A := I -> A.
Definition pure A (a : A) : Func A := fun i => a.
Definition zipMap {A B C}
  (f : Func (A -> B -> C)) (a : Func A) (b : Func B) :
  Func C := fun i => f i (a i) (b i).
Definition afapply A B (f : Func (A -> B)) (a : Func A) :
  Func B := fun i => f i (a i).
Let afidentity : ApplicativeLaws.identity pure afapply.
Proof. by []. Qed.
Let afcomposition : ApplicativeLaws.composition pure afapply.
Proof. by []. Qed.
Let afhomomorphism : ApplicativeLaws.homomorphism pure afapply.
Proof. by []. Qed.
Let afinterchange : ApplicativeLaws.interchange pure afapply.
Proof. by []. Qed.

HB.instance Definition _ :=
  isApplicative.Build Func
    afidentity afcomposition afhomomorphism afinterchange.

Section func_diag.

Definition F := Func.

Let join' : F \o F ~~> F :=
  fun A t i => t i i.

Let join_naturality : naturality (F \o F) F join'.
Proof. by move=> a b h; apply: funext => t; exact: funext. Qed.

Let ret_naturality : naturality FId F pure.
Proof. by move=> a b h; apply: funext => t; exact: funext. Qed.

HB.instance Definition _ := isNatural.Build _ _ _ join_naturality.
HB.instance Definition _ := isNatural.Build _ _ _ ret_naturality.

Let join : F \o F ~> F := join'.

Let joinretM : JoinLaws.left_unit ret join.
Proof. by move=> A; apply: funext => t; exact: funext. Qed.

Let joinMret : JoinLaws.right_unit ret join.
Proof. by move=> A; apply: funext => t; exact: funext. Qed.

Let joinA : JoinLaws.associativity join.
Proof. by move=> A; apply: funext => t; exact: funext. Qed.
HB.instance Definition _ :=
  isMonad_ret_join.Build Func joinretM joinMret joinA.
End func_diag.
End function.
End Function.

Module Tuple.

Section def.
Implicit Types (n : nat) (A B : UU0).

Definition pure n A  (a : A) : n.-tuple A :=
  [tuple of (nseq n a)].

Definition afapply n A B (fs : n.-tuple (A -> B)) (xs : n.-tuple A) : n.-tuple B :=
  [ tuple (tnth fs i) (tnth xs i) | i < n ].
End def.

Section theory.
Variable n : nat.

Lemma afidentity : ApplicativeLaws.identity (pure n) (@afapply n).
Proof.
move=> A.
apply: funext => xs.
apply: eq_from_tnth => i.
by rewrite /afapply /pure tnth_mktuple tnth_nseq.
Qed.

Lemma apply_nil A B (u : 0.-tuple A): @afapply 0 A B (nil_tuple _) u = (nil_tuple _) .
Proof. by apply: eq_from_tnth => -[]. Qed.

Lemma apply_nil' (A B : UU0) (u : 0.-tuple (A -> B)): @afapply 0 A B u (nil_tuple _) = (nil_tuple _) .
Proof. by apply: eq_from_tnth => -[]. Qed.

Lemma afcomposition : ApplicativeLaws.composition (pure n) (@afapply n).
Proof.
move=> A B C u v.
apply: funext => xs.
apply: eq_from_tnth => i.
by rewrite /afapply /pure !tnth_mktuple tnth_nseq.
Qed.

Lemma afhomomorphism : ApplicativeLaws.homomorphism (pure n) (@afapply n).
Proof.
move=> A B f x.
apply: eq_from_tnth => i.
by rewrite /afapply /pure !tnth_mktuple !tnth_nseq.
Qed.

Let afinterchange : ApplicativeLaws.interchange (pure n) (@afapply n).
Proof.
move=> A B fs x.
apply: eq_from_tnth => i.
by rewrite /afapply /pure !tnth_mktuple !tnth_nseq.
Qed.

HB.instance Definition _ :=
  isApplicative.Build (n.-tuple)
    afidentity afcomposition afhomomorphism afinterchange.

Let F := n.-tuple.

Section join_first.
Let join A :=
  match n as m return m.-tuple (m.-tuple A) -> m.-tuple A with
  | 0 => fun=> [tuple of [::]]
  | m.+1 => fun t => tnth t ord0
  end.

Let join_naturality : naturality (F \o F) F join.
Proof.
move=> a b h.
subst F join.
rewrite /actm /= /afapply /pure /=.
rewrite /actm /=.
apply: funext.
case: n => [|m] x /=.
- by rewrite tuple0.
- apply: eq_from_tnth => j.
  rewrite tnth_mktuple.
  by rewrite /afapply /pure !up_compE !tnth_mktuple.
Qed.

Let ret_naturality : naturality FId F ret.
Proof.
move=> a b h.
rewrite /actm /= /pure /afapply.
apply: funext => t /=.
apply: eq_from_tnth => j.
by rewrite tnth_mktuple !tnth_nseq.
Qed.

Let joinretM : JoinLaws.left_unit ret join.
Proof.
move=> A; apply: funext.
subst join => /=.
rewrite /pure.
case: n => [|m] t /=.
  by rewrite (tuple0 t).
by rewrite up_compE tnth_nseq.
Qed.

Let joinMret : JoinLaws.right_unit ret join.
Proof.
move=> A; apply: funext.
subst join => /=.
rewrite /actm /= /afapply /pure.
case: n => [|m] t /=.
  by rewrite (tuple0 t).
rewrite up_compE tnth_mktuple tnth_nseq.
(* Goal:  [tuple of tnth t ord0 :: nseq m (tnth t ord0)] = t *)
Abort.
(* Cannot be a monad *)

Lemma joinA : JoinLaws.associativity join.
Proof.
move=> A; apply: funext.
subst join => /=.
rewrite /actm /= /afapply /pure.
case: n => [|m] t //=.
by rewrite up_compE tnth_mktuple tnth_nseq.
Qed.

End join_first.

Section join_diag.
Let join' : F \o F ~~> F :=
  fun A (t : F (F A)) => [tuple tnth (tnth t i) i | i < n].

Let join_naturality : naturality (F \o F) F join'.
Proof.
move=> a b h; apply: funext => t /=.
subst F join'.
apply: eq_from_tnth => j.
rewrite /actm /= /afapply.
by rewrite !tnth_mktuple /= /actm /= /afapply /pure !(tnth_nseq,tnth_mktuple).
Qed.

Let ret_naturality : naturality FId F (pure n).
Proof.
move=> a b h.
rewrite /actm /= /pure /afapply.
apply: funext => t /=.
apply: eq_from_tnth => j.
by rewrite tnth_mktuple !tnth_nseq.
Qed.

HB.instance Definition _ := isNatural.Build _ _ _ join_naturality.
HB.instance Definition _ := isNatural.Build _ _ _ ret_naturality.

Let join : F \o F ~> F := join'.

Let joinretM : JoinLaws.left_unit ret join.
Proof.
move=> A; apply: funext => t.
subst join => /=.
rewrite /pure.
apply: eq_from_tnth => j.
by rewrite tnth_mktuple !tnth_nseq.
Qed.

Let joinMret : JoinLaws.right_unit ret join.
Proof.
move=> A; apply: funext => t.
subst join => /=.
rewrite /pure.
apply: eq_from_tnth => j.
by rewrite tnth_mktuple /actm /= /afapply /pure tnth_mktuple !tnth_nseq.
Qed.

Let joinA : JoinLaws.associativity join.
Proof.
move=> A; apply: funext.
subst join => /= t.
rewrite /actm /= /afapply /pure.
apply: eq_from_tnth => j.
by rewrite !(tnth_mktuple,tnth_nseq).
Qed.

HB.instance Definition _ :=
  isMonad_ret_join.Build n.-tuple joinretM joinMret joinA.
End join_diag.

End theory.
End Tuple.

Module Const.

Section def.
Definition Const (T : UU0) (e : T) (op : Monoid.law e) (A : UU0) : UU0 := T.
End def.

Section theory.
Variable (T : UU0) (e : T) (op : Monoid.law e).
Implicit Types A B : UU0.

Definition pure A (a : A) : Const op A := e.
Definition afapply A B (f : Const op (A -> B)) (a : Const op A) : Const op B := op f a.

Let afidentity : ApplicativeLaws.identity pure afapply.
Proof. by move=> A; apply: funext => x; exact: mul1m. Qed.

Let afcomposition : ApplicativeLaws.composition pure afapply.
Proof.
move=> A B C u v.
apply: funext => x.
by rewrite /afapply /pure !up_compE mul1m mulmA.
Qed.

Let afhomomorphism : ApplicativeLaws.homomorphism pure afapply.
Proof. by move=> A B f x; exact: mul1m. Qed.

Let afinterchange : ApplicativeLaws.interchange pure afapply.
Proof. by move=> A B f x; rewrite /afapply /pure mul1m mulm1. Qed.

HB.instance Definition _ :=
  isApplicative.Build
    (Const op) afidentity afcomposition afhomomorphism afinterchange.

Section join.
Let F := Const op.

Let join' : F \o F ~~> F := fun A t => t.

Let join_naturality : naturality (F \o F) F join'.
Proof. by []. Qed.

Let ret_naturality : naturality FId F ret.
Proof.
move=> a b h.
apply: funext => t /=.
by rewrite /actm /= /pure /afapply !up_compE mul1m.
Qed.

HB.instance Definition _ := isNatural.Build _ _ _ join_naturality.
HB.instance Definition _ := isNatural.Build _ _ _ ret_naturality.

Section non_monad.

(* For any join, with law,*)
Variable join : F \o F ~> F.
Variable lu : JoinLaws.left_unit ret join.

Let lu_expand A (x : F A) : join A (Ret x) = x.
Proof. by have /(congr1 (fun f => f x)) := @lu A. Qed.

Lemma necessity (e' : T): e = e'.
Proof. by rewrite -(@lu_expand T e') (lu_expand e). Qed.

End non_monad.
End join.
End theory.

Theorem constNonmonadic (T : UU0) (e : T) (op : Monoid.law e):
  ApplicativeFunctor_isMonad (Const op) -> forall (e' : T), e = e'.
Proof.
move => H e'.
apply: (necessity _ e').
exact: (ApplicativeFunctor_isMonad.joinretM H).
Qed.
End Const.

Module Validation.

Section validation.
Inductive Validation (E : UU0) (op : SemiGroup.law E) (T : UU0) : UU0 :=
  | Fail of E
  | Succ of T.

Variable (E : UU0) (op : SemiGroup.law E).
Definition pure (A : UU0) (a : A) : Validation op A := Succ _ a.
Definition afapply (A B : UU0) (f : Validation op (A -> B)) (a : Validation op A) :
  Validation op B :=
  match f, a with
  | Fail fe, Fail ae => Fail _ _ (op fe ae)
  | Fail fe, Succ a' => Fail _ _ fe
  | Succ f', Fail ae => Fail _ _ ae
  | Succ f', Succ a' => Succ _ (f' a')
  end.

Let afidentity : ApplicativeLaws.identity pure afapply.
Proof. by move=> A; apply: funext => -[]. Qed.

Let afcomposition : ApplicativeLaws.composition pure afapply.
Proof.
move=> A B C u v.
apply: funext => x.
rewrite /afapply /pure.
case: u; move => ?; case: v; move => ?; case: x; move => ? // /=.
by rewrite up_compE/= mulmA.
Qed.

Let afhomomorphism : ApplicativeLaws.homomorphism pure afapply.
Proof. by []. Qed.

Let afinterchange : ApplicativeLaws.interchange pure afapply.
Proof. by []. Qed.

HB.instance Definition _ :=
  isApplicative.Build
    (Validation op) afidentity afcomposition afhomomorphism afinterchange.

Section non_monad.
Let F := Validation op.
Let FF := F \o F.
Variable join : FF ~> F.
Variable ru : JoinLaws.right_unit pure join.
Variable afapplyE : forall (A B : UU0) (f : F (A -> B)) (x : F A),
  afapply f x = join B ((_ # fun f' => join _ ((_ # fun x' => pure (f' x')) x)) f).

Let ru_expand A (x : F A) : join A ((F # @pure _) x) = x.
Proof. by have /(congr1 (fun f => f x)) := @ru A. Qed.

Let isFail {A : UU0} (v : F A): UU0 := { e & v = Fail op _ e }.

Let all_fail_is_fmapped A e : (Fail op (F A) e) = (F # @pure _) (Fail op A e).
Proof. by []. Qed.

(* join (Fail e) == join (F # pure (Fail e)) =[right unit]= Fail e *)
Let join_fail (A : UU0) (e : E) : isFail (join A (Fail op _ e)).
Proof. by exists e; rewrite all_fail_is_fmapped ru_expand. Defined.

Let j1 (A : UU0) (e : E) : E :=
  projT1 (join_fail A e).

Let j2 (A : UU0) (e : E) : join A (Fail op _ e) = Fail op _ (j1 A e) :=
  projT2 (join_fail A e).

Let j1E A e : j1 A e = e.
Proof. by []. Qed.

Let fmap_fail (A B : UU0) (f : A -> B) (e : E) : (F # f) (Fail op _ e) = Fail op _ e.
Proof. by []. Qed.

(*
afapply (Fail a : F (unit -> unit)) (Fail b : F unit) == Fail (op a b)
=[afapplyE]=    jo ([\f'. jo ([\x'. pure (f' x')] x)] f) [f := Fa, x := Fb]
==            jo ([\f'. jo ([\x'. pure (f' x')] Fb)] Fa)
=[fmap_fail]= jo ([\f'. jo Fb] Fa)
=[fmap_fail]= jo {unit} Fa
=[j2]=        Fail $ f a
*)
Let afapply_fail x y : afapply (Fail op (unit -> unit) x) (Fail op unit y) = Fail op _ (op x y).
Proof. by []. Qed.

Lemma necessity x y : op x y = x.
Proof.
have H : Fail op unit x = Fail op unit (op x y).
- by rewrite -[in RHS]afapply_fail afapplyE fmap_fail j2.
by case: H.
Qed.

End non_monad.

Let F := Validation op.

Theorem validationNonmonad : ApplicativeFunctor_isMonad F -> forall x y, op x y = x.
Proof.
move => H.
apply/necessity.
- exact: (ApplicativeFunctor_isMonad.joinMret H).
move=> A B f x.
have := ApplicativeFunctor_isMonad.afapplyE H.
rewrite /hierarchy.afapply /= => ->.
rewrite (ApplicativeFunctor_isMonad.bindE H).
congr (fun x => ApplicativeFunctor_isMonad.join H B ((F # x) f)).
apply: funext => a.
by rewrite (ApplicativeFunctor_isMonad.bindE H).
Qed.

End validation.

End Validation.
