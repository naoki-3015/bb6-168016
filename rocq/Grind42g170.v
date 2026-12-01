(* ================================================================= *)
(* Phase 74: CASCADE74 segments CASCADE74jc. *)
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
               Grind42s Grind42g169.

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

Lemma CASCADE74jc : forall w,
  hsteps (HB [33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 51206528488 1 75130235148 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1)
         (HB [33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 51206528489 1 75130235150 ((1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1).
Proof.
  intro w.
  rewrite S74rjc1.
  rewrite S74rjc2.
  (* step 7057: M pop12 (1,) *)
  apply (pop12 1 [33216218060; 5775072811; 970205085; 143429394; 17561407; 3241267; 1809749; 382963; 217353; 55727; 29546; 2788; 481; 91; 57; 5] 51206528488 75130235148 ((1, 1) :: repeat (1, 2) 314176153701 ++ (642147448725, 2) :: (1, 1) :: repeat (1, 2) 1808013721808 ++ w) 1); exact S74rjc3.
Qed.

(* CASCADE74jd: steps 7058-7058 of the CASCADE74 chain. *)
