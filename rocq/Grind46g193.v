(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78kt. *)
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
               Grind46e268 Grind46e270 Grind46g192.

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

Lemma CASCADE78kt : forall w,
  hsteps (HB [203799; 59139; 30835; 3253; 490; 75; 41; 14; 5] 324791 1 329650 ((1, 1) :: repeat (1, 2) 1625704 ++ (6976298, 2) :: (1, 1) :: repeat (1, 2) 23618087 ++ (13997897, 2) :: (1, 1) :: repeat (1, 2) 115201668 ++ (331964360, 2) :: (1, 1) :: repeat (1, 2) 1500824411 ++ (6069751667, 2) :: (1, 1) :: repeat (1, 2) 12484915004 ++ (11619363897, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [203799; 59139; 30835; 3253; 490; 75; 41; 14; 5] 324792 1 329651 (repeat (1, 2) 1625704 ++ (6976298, 2) :: (1, 1) :: repeat (1, 2) 23618087 ++ (13997897, 2) :: (1, 1) :: repeat (1, 2) 115201668 ++ (331964360, 2) :: (1, 1) :: repeat (1, 2) 1500824411 ++ (6069751667, 2) :: (1, 1) :: repeat (1, 2) 12484915004 ++ (11619363897, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  (* step 8294: P POP *)
  rewrite NUM78X1131.
  rewrite NUM78X1132.
  apply (sPOP1 [203799; 59139; 30835; 3253; 490; 75; 41; 14; 5] 324791 329650 (repeat (1, 2) 1625704 ++ (6976298, 2) :: (1, 1) :: repeat (1, 2) 23618087 ++ (13997897, 2) :: (1, 1) :: repeat (1, 2) 115201668 ++ (331964360, 2) :: (1, 1) :: repeat (1, 2) 1500824411 ++ (6069751667, 2) :: (1, 1) :: repeat (1, 2) 12484915004 ++ (11619363897, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); closearith.
Qed.

(* CASCADE78ku: steps 8295-8295 of the CASCADE78 chain. *)
