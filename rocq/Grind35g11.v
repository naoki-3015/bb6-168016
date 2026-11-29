(* ================================================================= *)
(* Phase 67: CASCADE67 segments CASCADE67q. *)
(* ================================================================= *)

Require Import List Bool Arith Lia ZArith.
Import ListNotations.
Require Import TM Sections Mirror TokenPass Recoord Era Esc Dev
               Grind Grind2 Grind3 Grind4 Grind5 Grind6 Grind7 Grind8
               Grind9 Grind10 Grind11 Grind12 Grind13 Grind14 Grind15
               Grind16 Grind17 Grind18 Grind19 Grind20 Grind21 Grind22
               Grind23 Grind24 Grind25 Grind26 Grind26a Grind26b
               Grind26c Grind26d Grind26e Grind26f Grind26g Grind27a
               Grind27b Grind27c Grind27d Grind27e Grind27f Grind27g
               Grind35e1 Grind35e12 Grind35e18 Grind35e19 Grind35e20 Grind35e23 Grind35e34 Grind35e45 Grind35e56 Grind35m1 Grind35m5 Grind35g10.

(* Section equality: componentwise, arithmetic leaves by lia.      *)
Ltac sec_eq :=
  repeat (first [ solve [reflexivity] | solve [lia] | f_equal ]).

(* Closed-numeral arithmetic: literals >= 7426 are parsed as       *)
(* Nat.of_num_uint atoms, which lia cannot relate to variables;    *)
(* for purely closed <= goals the boolean check decides them.      *)
Ltac closearith :=
  first [ lia
        | cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc];
          try (rewrite !Nat.tail_mul_spec); nia ].

Lemma CASCADE67q : forall w,
  hsteps (HB [4107979; 2383631; 395839; 280709; 73311; 36862; 522; 33; 19; 0] 13501596 1 23614057 ((39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)
         (HB [13501596; 4107979; 2383631; 395839; 280709; 73311; 36862; 522; 33; 19; 0] 23614056 1 39411326 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
Proof.
  intro w.
  (* step 417: sTUP *)
  apply (hsteps_trans _ (HC [4107979; 2383631; 395839; 280709; 73311; 36862; 522; 33; 19; 0] 13501596 23614056 2 ((39411325, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X84.
    rewrite NUM67X85.
    apply (sTUP [4107979; 2383631; 395839; 280709; 73311; 36862; 522; 33; 19; 0] 13501596 23614057 39411327 2 ((1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 418: hGRIND_even 11807026 *)
  apply (hsteps_trans _ (HB [4107979; 2383631; 395839; 280709; 73311; 36862; 522; 33; 19; 0] 13501595 1 23614056 ((2, 2) :: (39411325, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X86.
    rewrite NUM67X87.
    apply (hGRIND_even 11807026 [4107979; 2383631; 395839; 280709; 73311; 36862; 522; 33; 19; 0] 13501595 ((39411325, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); [exact P67u418 | exact P67s418].
  }
  (* step 419: P TUP2_1 *)
  apply (hsteps_trans _ (HC [13501596; 4107979; 2383631; 395839; 280709; 73311; 36862; 522; 33; 19; 0] 23614056 1 2 ((39411323, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X88.
    rewrite NUM67X89.
    rewrite NUM67X90.
    apply (sTUP2_1 [4107979; 2383631; 395839; 280709; 73311; 36862; 522; 33; 19; 0] 13501595 23614055 39411325 ((1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 420: P TDN *)
  apply (hsteps_trans _ (HB [13501596; 4107979; 2383631; 395839; 280709; 73311; 36862; 522; 33; 19; 0] 23614056 1 4 ((39411323, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    apply (sTDN [13501596; 4107979; 2383631; 395839; 280709; 73311; 36862; 522; 33; 19; 0] 23614056 ((39411323, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
  }
  (* step 421: sTUP *)
  apply (hsteps_trans _ (HC [13501596; 4107979; 2383631; 395839; 280709; 73311; 36862; 522; 33; 19; 0] 23614056 3 2 ((39411321, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X91.
    apply (sTUP [13501596; 4107979; 2383631; 395839; 280709; 73311; 36862; 522; 33; 19; 0] 23614056 4 39411323 2 ((1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 422: CLEANG_odd 19705659 *)
  rewrite NUM67X92.
  rewrite NUM67X93.
  replace (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) with ((1, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) by sec_eq.
  apply (CLEANG_odd 19705659 [13501596; 4107979; 2383631; 395839; 280709; 73311; 36862; 522; 33; 19; 0] 23614056 ((1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); exact P67s422.
Qed.

(* CASCADE67r: steps 423-423 of the CASCADE67 chain. *)
