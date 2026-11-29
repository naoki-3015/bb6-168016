(* ================================================================= *)
(* Phase 68: CASCADE68 segments CASCADE68b. *)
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
               Grind36s Grind36.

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

Lemma CASCADE68b : forall w,
  hsteps (HB [65401; 9011; 1391; 225; 48; 5] 450144 1 766485 (repeat (1, 2) 5914039 ++ (22878808, 2) :: (1, 1) :: repeat (1, 2) 194603524 ++ (1635630256, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1)
         (HB [65401; 9011; 1391; 225; 48; 5] 6364183 1 12594563 ((22878808, 2) :: (1, 1) :: repeat (1, 2) 194603524 ++ (1635630256, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1).
Proof.
  intro w.
  rewrite S68rb1.
  rewrite S68rb2.
  (* step 19: M pop12 (5914039,) *)
  apply (pop12 5914039 [65401; 9011; 1391; 225; 48; 5] 450144 766485 ((22878808, 2) :: (1, 1) :: repeat (1, 2) 194603524 ++ (1635630256, 2) :: (1, 1) :: repeat (1, 2) 3801089625 ++ (5585562713, 2) :: (1, 1) :: repeat (1, 2) 23522070580 ++ w) 1); exact S68rb3.
Qed.

(* CASCADE68c: steps 20-26 of the CASCADE68 chain. *)
