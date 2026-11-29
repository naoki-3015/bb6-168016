(* ================================================================= *)
(* Phase 67: CASCADE67 segments CASCADE67o. *)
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
               Grind35e10 Grind35e3 Grind35e4 Grind35e74 Grind35e75 Grind35e9 Grind35m2 Grind35m3 Grind35g8.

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

Lemma CASCADE67o : forall w,
  hsteps (HB [395839; 280709; 73311; 36862; 522; 33; 19; 0] 2383631 1 4107979 ((1694570, 2) :: (1, 1) :: repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)
         (HB [4107979; 2383631; 395839; 280709; 73311; 36862; 522; 33; 19; 0] 1694569 1 3 (repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
Proof.
  intro w.
  (* step 409: sTUP *)
  apply (hsteps_trans _ (HC [395839; 280709; 73311; 36862; 522; 33; 19; 0] 2383631 4107978 2 ((1694568, 2) :: (1, 1) :: repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X71.
    rewrite NUM67X72.
    apply (sTUP [395839; 280709; 73311; 36862; 522; 33; 19; 0] 2383631 4107979 1694570 2 ((1, 1) :: repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 410: hGRIND_even 2053987 *)
  apply (hsteps_trans _ (HB [395839; 280709; 73311; 36862; 522; 33; 19; 0] 2383630 1 4107978 ((2, 2) :: (1694568, 2) :: (1, 1) :: repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X73.
    rewrite NUM67X74.
    apply (hGRIND_even 2053987 [395839; 280709; 73311; 36862; 522; 33; 19; 0] 2383630 ((1694568, 2) :: (1, 1) :: repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); [exact P67u410 | exact P67s410].
  }
  (* step 411: P TUP2_1 *)
  apply (hsteps_trans _ (HC [2383631; 395839; 280709; 73311; 36862; 522; 33; 19; 0] 4107978 1 2 ((1694566, 2) :: (1, 1) :: repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X75.
    rewrite NUM67X76.
    rewrite NUM67X77.
    apply (sTUP2_1 [395839; 280709; 73311; 36862; 522; 33; 19; 0] 2383630 4107977 1694568 ((1, 1) :: repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 412: P TDN *)
  apply (hsteps_trans _ (HB [2383631; 395839; 280709; 73311; 36862; 522; 33; 19; 0] 4107978 1 4 ((1694566, 2) :: (1, 1) :: repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    apply (sTDN [2383631; 395839; 280709; 73311; 36862; 522; 33; 19; 0] 4107978 ((1694566, 2) :: (1, 1) :: repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
  }
  (* step 413: sTUP *)
  apply (hsteps_trans _ (HC [2383631; 395839; 280709; 73311; 36862; 522; 33; 19; 0] 4107978 3 2 ((1694564, 2) :: (1, 1) :: repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X78.
    apply (sTUP [2383631; 395839; 280709; 73311; 36862; 522; 33; 19; 0] 4107978 4 1694566 2 ((1, 1) :: repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 414: CLEANG_even 847281 *)
  apply (hsteps_trans _ (HB [2383631; 395839; 280709; 73311; 36862; 522; 33; 19; 0] 4107978 1 1694568 ((2, 2) :: (1, 1) :: repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)).
  {
    rewrite NUM67X79.
    rewrite NUM67X80.
    apply (CLEANG_even 847281 [2383631; 395839; 280709; 73311; 36862; 522; 33; 19; 0] 4107978 ((1, 1) :: repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
  }
  (* step 415: P TRANS2_1 *)
  rewrite NUM67X81.
  rewrite NUM67X82.
  rewrite NUM67X83.
  apply (sTRANS2_1 [2383631; 395839; 280709; 73311; 36862; 522; 33; 19; 0] 4107978 1694567 1 (repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
Qed.

(* CASCADE67p: steps 416-416 of the CASCADE67 chain. *)
