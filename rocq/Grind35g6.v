(* ================================================================= *)
(* Phase 67: CASCADE67 segments CASCADE67l. *)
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
               Grind35g5.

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

Lemma CASCADE67l : forall w,
  hsteps (HB [73311; 36862; 522; 33; 19; 0] 82791 1 3 (repeat (1, 2) 197918 ++ (329644, 2) :: (1, 1) :: repeat (1, 2) 2053988 ++ (1694570, 2) :: (1, 1) :: repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)
         (HB [73311; 36862; 522; 33; 19; 0] 280709 1 395839 ((329644, 2) :: (1, 1) :: repeat (1, 2) 2053988 ++ (1694570, 2) :: (1, 1) :: repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
Proof.
  intro w.
  replace 280709 with (82791 + 197918)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 395839 with (3 + 2 * 197918)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 400: M pop12 (197918,) *)
  apply (pop12 197918 [73311; 36862; 522; 33; 19; 0] 82791 3 ((329644, 2) :: (1, 1) :: repeat (1, 2) 2053988 ++ (1694570, 2) :: (1, 1) :: repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
Qed.

(* CASCADE67m: steps 401-407 of the CASCADE67 chain. *)
