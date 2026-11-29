(* ================================================================= *)
(* Phase 67: CASCADE67 segments CASCADE67m. *)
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
               Grind35e24 Grind35e26 Grind35e27 Grind35g6.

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

Lemma CASCADE67m : forall w,
  hsteps (HB [73311; 36862; 522; 33; 19; 0] 280709 1 395839 ((329644, 2) :: (1, 1) :: repeat (1, 2) 2053988 ++ (1694570, 2) :: (1, 1) :: repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)
         (HB [395839; 280709; 73311; 36862; 522; 33; 19; 0] 329643 1 3 (repeat (1, 2) 2053988 ++ (1694570, 2) :: (1, 1) :: repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
Proof.
  intro w.
  (* step 401: sTUP *)
  apply (hsteps_trans _ (HC [73311; 36862; 522; 33; 19; 0] 280709 395838 2 ((329642, 2) :: (1, 1) :: repeat (1, 2) 2053988 ++ (1694570, 2) :: (1, 1) :: repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X58.
    rewrite NUM67X59.
    apply (sTUP [73311; 36862; 522; 33; 19; 0] 280709 395839 329644 2 ((1, 1) :: repeat (1, 2) 2053988 ++ (1694570, 2) :: (1, 1) :: repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 402: hGRIND_even 197917 *)
  apply (hsteps_trans _ (HB [73311; 36862; 522; 33; 19; 0] 280708 1 395838 ((2, 2) :: (329642, 2) :: (1, 1) :: repeat (1, 2) 2053988 ++ (1694570, 2) :: (1, 1) :: repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X60.
    rewrite NUM67X61.
    apply (hGRIND_even 197917 [73311; 36862; 522; 33; 19; 0] 280708 ((329642, 2) :: (1, 1) :: repeat (1, 2) 2053988 ++ (1694570, 2) :: (1, 1) :: repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 403: P TUP2_1 *)
  apply (hsteps_trans _ (HC [280709; 73311; 36862; 522; 33; 19; 0] 395838 1 2 ((329640, 2) :: (1, 1) :: repeat (1, 2) 2053988 ++ (1694570, 2) :: (1, 1) :: repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X62.
    rewrite NUM67X63.
    rewrite NUM67X64.
    apply (sTUP2_1 [73311; 36862; 522; 33; 19; 0] 280708 395837 329642 ((1, 1) :: repeat (1, 2) 2053988 ++ (1694570, 2) :: (1, 1) :: repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 404: P TDN *)
  apply (hsteps_trans _ (HB [280709; 73311; 36862; 522; 33; 19; 0] 395838 1 4 ((329640, 2) :: (1, 1) :: repeat (1, 2) 2053988 ++ (1694570, 2) :: (1, 1) :: repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    apply (sTDN [280709; 73311; 36862; 522; 33; 19; 0] 395838 ((329640, 2) :: (1, 1) :: repeat (1, 2) 2053988 ++ (1694570, 2) :: (1, 1) :: repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
  }
  (* step 405: sTUP *)
  apply (hsteps_trans _ (HC [280709; 73311; 36862; 522; 33; 19; 0] 395838 3 2 ((329638, 2) :: (1, 1) :: repeat (1, 2) 2053988 ++ (1694570, 2) :: (1, 1) :: repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X65.
    apply (sTUP [280709; 73311; 36862; 522; 33; 19; 0] 395838 4 329640 2 ((1, 1) :: repeat (1, 2) 2053988 ++ (1694570, 2) :: (1, 1) :: repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 406: CLEANG_even 164818 *)
  apply (hsteps_trans _ (HB [280709; 73311; 36862; 522; 33; 19; 0] 395838 1 329642 ((2, 2) :: (1, 1) :: repeat (1, 2) 2053988 ++ (1694570, 2) :: (1, 1) :: repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X66.
    rewrite NUM67X67.
    apply (CLEANG_even 164818 [280709; 73311; 36862; 522; 33; 19; 0] 395838 ((1, 1) :: repeat (1, 2) 2053988 ++ (1694570, 2) :: (1, 1) :: repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 407: P TRANS2_1 *)
  rewrite NUM67X68.
  rewrite NUM67X69.
  rewrite NUM67X70.
  apply (sTRANS2_1 [280709; 73311; 36862; 522; 33; 19; 0] 395838 329641 1 (repeat (1, 2) 2053988 ++ (1694570, 2) :: (1, 1) :: repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
Qed.

(* CASCADE67n: steps 408-408 of the CASCADE67 chain. *)
