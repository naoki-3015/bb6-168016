(* ================================================================= *)
(* Phase 67: CASCADE67 segments CASCADE67j. *)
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
               Grind35g3.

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

Lemma CASCADE67j : forall w,
  hsteps (HB [32379; 8551; 4483; 522; 33; 19; 0] 48720 1 253 (repeat (1, 2) 98832 ++ (725482, 2) :: (1, 1) :: repeat (1, 2) 2053988 ++ (1694570, 2) :: (1, 1) :: repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1)
         (HB [32379; 8551; 4483; 522; 33; 19; 0] 147552 1 197917 ((725482, 2) :: (1, 1) :: repeat (1, 2) 2053988 ++ (1694570, 2) :: (1, 1) :: repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1).
Proof.
  intro w.
  replace 147552 with (48720 + 98832)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 197917 with (253 + 2 * 98832)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 377: M pop12 (98832,) *)
  apply (pop12 98832 [32379; 8551; 4483; 522; 33; 19; 0] 48720 253 ((725482, 2) :: (1, 1) :: repeat (1, 2) 2053988 ++ (1694570, 2) :: (1, 1) :: repeat (1, 2) 11807027 ++ (39411327, 2) :: (1, 1) :: repeat (1, 2) 842830717 ++ (4876852208, 2) :: (1, 1) :: repeat (1, 2) 11761035288 ++ w) 1); closearith.
Qed.

(* CASCADE67k: steps 378-399 of the CASCADE67 chain. *)
