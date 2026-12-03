(* ================================================================= *)
(* Phase 78: CASCADE78 segments CASCADE78gg. *)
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
               Grind46s Grind46g120.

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

Lemma CASCADE78gg : forall w,
  hsteps (HB [1598856; 182172; 4029; 2316; 266; 48; 5] 3020887 1 5348985 (repeat (1, 2) 10674751 ++ (34734975, 2) :: (1, 1) :: repeat (1, 2) 95536287 ++ (95402476, 2) :: (1, 1) :: repeat (1, 2) 542105954 ++ (202961617, 2) :: (1, 1) :: repeat (1, 2) 3019747940 ++ (49074108909, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1)
         (HB [1598856; 182172; 4029; 2316; 266; 48; 5] 13695638 1 26698487 ((34734975, 2) :: (1, 1) :: repeat (1, 2) 95536287 ++ (95402476, 2) :: (1, 1) :: repeat (1, 2) 542105954 ++ (202961617, 2) :: (1, 1) :: repeat (1, 2) 3019747940 ++ (49074108909, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1).
Proof.
  intro w.
  rewrite S78rgg1.
  rewrite S78rgg2.
  (* step 5033: M pop12 (10674751,) *)
  apply (pop12 10674751 [1598856; 182172; 4029; 2316; 266; 48; 5] 3020887 5348985 ((34734975, 2) :: (1, 1) :: repeat (1, 2) 95536287 ++ (95402476, 2) :: (1, 1) :: repeat (1, 2) 542105954 ++ (202961617, 2) :: (1, 1) :: repeat (1, 2) 3019747940 ++ (49074108909, 2) :: (1, 1) :: repeat (1, 2) 116586680769 ++ (1942322597420, 2) :: (1, 1) :: repeat (1, 2) 3919400028609 ++ (18613527138631, 2) :: (1, 1) :: repeat (1, 2) 37374026350768 ++ w) 1); exact S78rgg3.
Qed.

(* CASCADE78gh: steps 5034-5039 of the CASCADE78 chain. *)
