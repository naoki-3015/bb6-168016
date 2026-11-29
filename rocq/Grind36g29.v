(* ================================================================= *)
(* Phase 68: CASCADE68 segments CASCADE68bc. *)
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
               Grind36g28.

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

Lemma CASCADE68bc : forall w,
  hsteps (HB [26611; 13882; 1376; 223; 73; 40; 14; 5] 20529 1 3 (repeat (1, 2) 104792 ++ (1422409, 2) :: (1, 1) :: repeat (1, 2) 3492006 ++ (5195205, 2) :: (1, 1) :: repeat (1, 2) 26753484 ++ (138786233, 2) :: (1, 1) :: repeat (1, 2) 389207052 ++ (857216150, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1)
         (HB [26611; 13882; 1376; 223; 73; 40; 14; 5] 125321 1 209587 ((1422409, 2) :: (1, 1) :: repeat (1, 2) 3492006 ++ (5195205, 2) :: (1, 1) :: repeat (1, 2) 26753484 ++ (138786233, 2) :: (1, 1) :: repeat (1, 2) 389207052 ++ (857216150, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1).
Proof.
  intro w.
  replace 125321 with (20529 + 104792)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 209587 with (3 + 2 * 104792)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 1926: M pop12 (104792,) *)
  apply (pop12 104792 [26611; 13882; 1376; 223; 73; 40; 14; 5] 20529 3 ((1422409, 2) :: (1, 1) :: repeat (1, 2) 3492006 ++ (5195205, 2) :: (1, 1) :: repeat (1, 2) 26753484 ++ (138786233, 2) :: (1, 1) :: repeat (1, 2) 389207052 ++ (857216150, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1); closearith.
Qed.

(* CASCADE68bd: steps 1927-1982 of the CASCADE68 chain. *)
